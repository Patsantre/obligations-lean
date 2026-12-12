import Audit.CollectionTransfers
import Audit.CollectionOrder

namespace Obligations.Audit.CollectionWires
open CollectionDocuments MultipleSureties Consistency WireConsistency

/-- Подтверждённое поступление по операции, включая реквизиты его
сопоставления с шагом расчёта. Комиссия уплачена отдельно. -/
structure Operation (I P : Type) where
  target : Discharge.Target String P
  step : Nat
  payer : I
  debtor : Bool
  amount : Nat
  fee : Nat
  wire : BankPayment.Wire String String

/-- Ссылки документов на операции устанавливаются из доказательств.
Ключ операции уникален во всей выписке, включая разные банки. -/
structure Register (I P : Type) where
  operation : String → Option String
  entry : String → Option (Operation I P)

inductive Problem where
  | unknownOperation (document : String)
  | mismatch (document : String)
  | sourceGap (operation : String)
  | earlierCredit (operation : String)
  | conflictingOrder
  | collection (why : CollectionDocuments.Problem)

variable {I P : Type} [DecidableEq I] [DecidableEq P]

def ticket (op : Operation I P) (id : String) : Receipt I :=
  ⟨id,op.step,op.payer,op.debtor,op.amount⟩

def inspect (reg : Register I P) (b : Batch I P) (reading : Reading) (x : Receipt I) :
    Except Problem (Option (Receipt I)) :=
  match reg.operation x.ref with
  | none => .error (.unknownOperation x.ref)
  | some id =>
    match reg.entry id with
    | none => .error (.unknownOperation x.ref)
    | some op =>
      if op.target = b.target ∧ x = ticket op x.ref ∧ 0 < op.amount then
        match legalDay op.wire reading with
        | none => .error (.sourceGap id)
        | some none => .ok none
        | some (some day) =>
          if day < b.date.day then .error (.earlierCredit id)
          else if day = b.date.day then .ok (some (ticket op id)) else .ok none
      else .error (.mismatch x.ref)

def Posted (reg : Register I P) (b : Batch I P) (reading : Reading) (x z : Receipt I) :=
  ∃ id op, reg.operation x.ref = some id ∧ reg.entry id = some op ∧
    op.target = b.target ∧ x = ticket op x.ref ∧ 0 < op.amount ∧
    legalDay op.wire reading = some (some b.date.day) ∧ z = ticket op id

theorem inspect_iff (reg : Register I P) (b : Batch I P) (reading : Reading) (x z : Receipt I) :
    inspect reg b reading x = .ok (some z) ↔ Posted reg b reading x z := by
  constructor
  · intro h
    unfold inspect at h
    split at h
    · contradiction
    · rename_i id hit
      split at h
      · contradiction
      · rename_i op lookup
        split at h
        · rename_i facts
          split at h
          · contradiction
          · simp at h
          · rename_i day date
            split at h
            · contradiction
            · split at h
              · rename_i eq
                subst day
                exact ⟨id,op,hit,lookup,facts.1,facts.2.1,facts.2.2,date,(Option.some.inj (Except.ok.inj h)).symm⟩
              · simp at h
        · contradiction
  · rintro ⟨id,op,hit,lookup,key,doc,amount,date,rfl⟩
    unfold inspect
    rw [hit]
    simp only [lookup,if_pos (show op.target = b.target ∧ x = ticket op x.ref ∧ 0 < op.amount from
      ⟨key,doc,amount⟩),date]
    simp

private def collect (f : α → Except Problem (Option β)) : List α → Except Problem (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .error e => .error e
    | .ok q => (collect f xs).map (fun ys => q.toList ++ ys)

private theorem collected (f : α → Except Problem (Option β)) (xs : List α) (ys)
    (run : collect f xs = .ok ys) :
    (∀ x ∈ xs, ∃ q, f x = .ok q) ∧ (∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = .ok (some y)) := by
  induction xs generalizing ys with
  | nil => cases run; simp
  | cons x xs ih =>
    cases h : f x with
    | error e => simp [collect,h] at run
    | ok q =>
      cases c : collect f xs with
      | error e => simp [collect,h,c,Except.map] at run
      | ok zs =>
        simp [collect,h,c,Except.map] at run
        subst ys
        obtain ⟨ok,mem⟩ := ih _ c
        refine ⟨?_,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | rest
          · exact ⟨_,h⟩
          · exact ok z rest
        · intro y
          cases q <;> simp [Option.toList,mem,List.mem_cons,or_and_right,exists_or,h,eq_comm]

def clear (reg : Register I P) (b : Batch I P) (reading : Reading) :
    Except Problem (List (Receipt I)) :=
  match collect (inspect reg b reading) b.receipts with
  | .error e => .error e
  | .ok xs =>
    match canonical xs with
    | none => .error .conflictingOrder
    | some ys => .ok ys

theorem cleared (reg : Register I P) (b : Batch I P) (reading : Reading) (ys)
    (run : clear reg b reading = .ok ys) :
    (∀ x ∈ b.receipts, ∃ q, inspect reg b reading x = .ok q) ∧
    Ordered ys ∧ (∀ z, z ∈ ys ↔ ∃ x ∈ b.receipts, Posted reg b reading x z) ∧
    (∀ id, (ys.filter (fun r => r.ref == id)).length ≤ 1) ∧ canonical ys = some ys := by
  unfold clear at run
  split at run
  · contradiction
  · rename_i xs collectedAll
    split at run
    · contradiction
    · rename_i list valid
      cases Except.ok.inj run
      obtain ⟨ok,mem⟩ := collected _ _ _ collectedAll
      obtain ⟨_,ord,exactly⟩ := (canonical_iff ..).mp valid
      refine ⟨ok,ord,?_,no_duplicate _ _ valid,?_⟩
      · intro z
        rw [exactly,mem]
        simp only [inspect_iff]
      · exact (invariant ys xs exactly).trans valid

/-- Отсутствие отдельного указания о внутрибанковской записи блокирует
только данный расчёт по основной трактовке. Пробел нельзя принять за ноль. -/
theorem no_silent_gap (reg : Register I P) (b : Batch I P) (ys)
    (run : clear reg b .sarbash = .ok ys) (x) (mem : x ∈ b.receipts)
    (id op) (link : reg.operation x.ref = some id) (entry : reg.entry id = some op) :
    op.wire.payerBank ≠ op.wire.creditorBank := by
  intro same
  obtain ⟨q,h⟩ := (cleared _ _ _ _ run).1 x mem
  simp [inspect,link,entry,(withinBank_readings _ same).1] at h
  split at h <;> contradiction

private theorem collect_ok (f : α → Except Problem (Option β)) (xs : List α)
    (ok : ∀ x ∈ xs, ∃ q, f x = .ok q) : ∃ ys, collect f xs = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨q,h⟩ := ok x (.head _)
    obtain ⟨ys,e⟩ := ih (fun z hz => ok z (.tail _ hz))
    rw [collect,h,e]
    exact ⟨_,rfl⟩

/-- Дополнительная квитанция может иметь другой номер. Она должна
указывать на ту же операцию и совпадать по расчётным данным. -/
theorem insert_copy (reg : Register I P) (b : Batch I P) (reading : Reading) (ys)
    (run : clear reg b reading = .ok ys) (before after : List (Receipt I))
    (parts : b.receipts = before ++ after) (old : Receipt I) (mem : old ∈ b.receipts)
    (alias : String) (key : reg.operation alias = reg.operation old.ref) :
    clear reg {b with receipts := before ++ {old with ref := alias} :: after} reading = .ok ys := by
  let copy := {old with ref := alias}
  let more := before ++ copy :: after
  let test := inspect reg b reading
  have membership (x) : x ∈ more ↔ x ∈ b.receipts ∨ x = copy := by
    have app (l r : List (Receipt I)) : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
      induction l <;> simp_all only [List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,false_or,or_assoc]
    simp [parts,more,app,or_assoc,or_left_comm,or_comm]
  have ok := (cleared _ _ _ _ run).1
  obtain ⟨q,out⟩ := ok old mem
  have copied : test copy = .ok q := by
    dsimp only [test,copy]
    unfold inspect at out ⊢
    rw [key]
    split at out
    · contradiction
    · rename_i id _hit
      split at out
      · contradiction
      · rename_i op _found
        split at out
        · rename_i facts
          have e : {old with ref := alias} = ticket op alias :=
            congrArg (fun r : Receipt I => {r with ref := alias}) facts.2.1
          rw [if_pos (And.intro facts.1 (And.intro e facts.2.2))]
          exact out
        · contradiction
  obtain ⟨xs,h⟩ := collect_ok test b.receipts ok
  have bigger : ∀ x ∈ more, ∃ q, test x = .ok q := by
    intro x hx
    rcases (membership _).mp hx with m | rfl
    · exact ok _ m
    · exact ⟨q,copied⟩
  obtain ⟨zs,h'⟩ := collect_ok test more bigger
  have same (z) : z ∈ zs ↔ z ∈ xs := by
    rw [(collected _ _ _ h').2,(collected _ _ _ h).2]
    constructor
    · rintro ⟨x,hx,e⟩
      rcases (membership _).mp hx with m | rfl
      · exact ⟨x,m,e⟩
      · exact ⟨old,mem,out.trans (copied.symm.trans e)⟩
    · rintro ⟨x,hx,e⟩
      exact ⟨x,(membership _).mpr (.inl hx),e⟩
  unfold clear at run ⊢
  change collect (inspect reg b reading) b.receipts = _ at h
  rw [h] at run
  let c := {b with receipts := more}
  change collect (inspect reg c reading) c.receipts = _ at h'
  change (match collect (inspect reg c reading) c.receipts with
    | .error e => .error e
    | .ok xs => match canonical xs with
      | none => .error .conflictingOrder
      | some zs => .ok zs) = Except.ok (ε := Problem) ys
  rw [h']
  simp only [invariant zs xs same]
  exact run

theorem same_postings (reg : Register I P) (a b : Batch I P) (reading : Reading) (xs ys)
    (l : clear reg a reading = .ok xs) (r : clear reg b reading = .ok ys)
    (same : ∀ id, (∃ x ∈ a.receipts, reg.operation x.ref = some id) ↔
      (∃ y ∈ b.receipts, reg.operation y.ref = some id))
    (stamp : a.date = b.date) : xs = ys := by
  obtain ⟨lx,lo,lm,_⟩ := cleared _ _ _ _ l
  obtain ⟨rx,ro,rm,_⟩ := cleared _ _ _ _ r
  have represents (p : Batch I P) (zs : List (Receipt I))
      (ok : ∀ x ∈ p.receipts, ∃ q, inspect reg p reading x = .ok q)
      (mem : ∀ z, z ∈ zs ↔ ∃ x ∈ p.receipts, Posted reg p reading x z) (z) :
      z ∈ zs ↔ ∃ id op, (∃ x ∈ p.receipts, reg.operation x.ref = some id) ∧ reg.entry id = some op ∧
        legalDay op.wire reading = some (some p.date.day) ∧ z = ticket op id := by
    rw [mem]
    constructor
    · rintro ⟨x,h,id,op,alias,entry,_,_,_,date,eq⟩
      exact ⟨id,op,⟨x,h,alias⟩,entry,date,eq⟩
    · rintro ⟨id,op,⟨x,h,alias⟩,entry,date,rfl⟩
      obtain ⟨q,ins⟩ := ok x h
      have info : op.target = p.target ∧ x = ticket op x.ref ∧ 0 < op.amount := by
        by_cases fields : op.target = p.target ∧ x = ticket op x.ref ∧ 0 < op.amount
        · exact fields
        · simp [inspect,alias,entry,fields] at ins
      exact ⟨x,h,id,op,alias,entry,info.1,info.2.1,info.2.2,date,rfl⟩
  apply unique xs ys lo ro
  intro z
  rw [represents a xs lx lm,represents b ys rx rm]
  simp only [same,stamp]

/-- Номер шага не обязан совпадать с индексом строки после отбора.
Функция сохраняет ключ банковской операции для каждой стороны шага. -/
abbrev Slot (I : Type) := Bool → Option (Receipt I)

def single (x : Receipt I) : Slot I := fun d => if d = x.debtor then some x else none

def slots : List (Receipt I) → List (Slot I)
  | [] => []
  | [x] => [single x]
  | x :: y :: xs =>
    if x.step = y.step then (fun d => if d then some x else some y) :: slots xs
    else single x :: slots (y :: xs)

def fee (reg : Register I P) (r : Receipt I) :=
  ((reg.entry r.ref).map Operation.fee).getD 0

def charge (reg : Register I P) (slot : Slot I) (d : Bool) :=
  ((slot d).map (fee reg)).getD 0

def fees (reg : Register I P) (ys : List (Receipt I)) (n : Nat) (d : Bool) :=
  (((slots ys).get? n).map (fun slot => charge reg slot d)).getD 0

theorem fee_total (reg : Register I P) (ys : List (Receipt I)) :
    total (fun slot => charge reg slot true + charge reg slot false) (slots ys) = total (fee reg) ys := by
  have one (x : Receipt I) : charge reg (single x) true + charge reg (single x) false = fee reg x := by
    cases hx : x.debtor <;> simp [single,hx,charge]
  match ys with
  | [] => rfl
  | [x] => simp [slots,total,one]
  | x :: y :: xs =>
    rw [slots]
    split
    · simp only [total,fee_total reg xs]
      change fee reg x + fee reg y + _ = _
      rw [Nat.add_assoc]
    · simp only [total,one,fee_total reg (y :: xs)]
termination_by ys.length

private theorem slot_rows {ys : List (Receipt I)} {ps} (g : Grouped ys ps) (n : Nat) (d : Bool) :
    ((((slots ys).get? n).bind (fun s => s d)).map Receipt.amount |>.getD 0) =
      ((ps.get? n).map (fun p => if d then p.debtor else p.cash)).getD 0 := by
  induction g generalizing n with
  | empty => cases n <;> rfl
  | @single x xs ps alone rest ih =>
    have step : slots (x :: xs) = single x :: slots xs := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have ne := Nat.ne_of_lt (alone y (.head _))
        simp [slots,ne]
    rw [step]
    cases n with
    | zero => cases d <;> cases e : x.debtor <;> simp [solo,single,e]
    | succ n => exact ih n
  | pair x y same _ _ _ _ ih =>
    rw [slots,if_pos same]
    cases n with
    | zero => cases d <;> rfl
    | succ n => exact ih n

def load (reg : Register I P) (f : NovationSurety.File I P) (t : Surety.Moment)
    (b : Batch I P) (sale : Option (NovationCollections.Sale P)) (reading : Reading)
    (other : Nat → Bool → Nat) : Except Problem (CollectionTransfers.History I P) :=
  match clear reg b reading with
  | .error e => .error e
  | .ok ys =>
    match prepare f t {b with receipts := ys} sale with
    | .error e => .error (.collection e)
    | .ok h => .ok ⟨h,fees reg ys,other⟩

theorem load_copy (reg : Register I P) (f : NovationSurety.File I P) (t : Surety.Moment)
    (b : Batch I P) (sale reading other h) (run : load reg f t b sale reading other = .ok h)
    (before after : List (Receipt I)) (parts : b.receipts = before ++ after)
    (old : Receipt I) (mem : old ∈ b.receipts) (alias : String)
    (key : reg.operation alias = reg.operation old.ref) :
    load reg f t {b with receipts := before ++ {old with ref := alias} :: after} sale reading other =
      .ok h := by
  cases e : clear reg b reading with
  | error bad => simp [load,e] at run
  | ok ys =>
    have eq := insert_copy reg b reading ys e before after parts old mem alias key
    simp only [load,e,eq] at run ⊢
    exact run

theorem loaded (reg : Register I P) (f : NovationSurety.File I P) (ids : Identified f)
    (t : Surety.Moment) (b : Batch I P) (sale reading other h) (priority : Surety.Priority)
    (run : load reg f t b sale reading other = .ok h) :
    CollectionTransfers.domain ⟨h,t,t,priority⟩ ∧
    ∃ ys, clear reg b reading = .ok ys ∧ Grouped ys h.caseFile.payments ∧ h.fee = fees reg ys := by
  unfold load at run
  split at run
  · contradiction
  · rename_i ys passed
    split at run
    · contradiction
    · rename_i k prep
      cases Except.ok.inj run
      obtain ⟨_,_,docs,_,_,valid⟩ := (prepared_iff f ids t _ sale k priority).mp prep
      obtain ⟨zs,_,ord,mem,g⟩ := payments_exact _ _ docs
      have eq : zs = ys := unique _ _ ord (cleared _ _ _ _ passed).2.1 mem
      subst zs
      exact ⟨valid,ys,passed,g,rfl⟩

def source (ys : List (Receipt I)) (n : Nat) (d : Bool) :=
  ((slots ys).get? n).bind (fun s => s d)

private theorem located (ys : List (Receipt I)) (z) (mem : z ∈ ys) :
    ∃ n d, source ys n d = some z := by
  match ys with
  | [] => cases mem
  | [x] =>
    have eq : z = x := by simpa using mem
    subst z
    exact ⟨0,x.debtor,by simp [source,slots,single]⟩
  | x :: y :: xs =>
    by_cases same : x.step = y.step
    · rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨0,true,by simp [source,slots,same]⟩
      rcases List.mem_cons.mp rest with rfl | tail
      · exact ⟨0,false,by simp [source,slots,same]⟩
      obtain ⟨n,d,h⟩ := located xs z tail
      exact ⟨n+1,d,by simpa [source,slots,same] using h⟩
    · rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨0,z.debtor,by simp [source,slots,same,single]⟩
      obtain ⟨n,d,h⟩ := located (y :: xs) z rest
      exact ⟨n+1,d,by simpa [source,slots,same] using h⟩
termination_by ys.length

private theorem slot_fee (reg : Register I P) (ys : List (Receipt I)) (n d z)
    (hit : source ys n d = some z) : fees reg ys n d = fee reg z := by
  cases h : (slots ys).get? n with
  | none => simp [source,h] at hit
  | some s =>
    have eq : s d = some z := by simpa [source,h] using hit
    simp [fees,h,charge,eq]

theorem from_bank (reg : Register I P) (f : NovationSurety.File I P) (ids : Identified f)
    (t : Surety.Moment) (b : Batch I P) (sale reading other h) (priority : Surety.Priority)
    (run : load reg f t b sale reading other = .ok h) :
    let a : Assessment (CollectionTransfers.History I P) Surety.Priority := ⟨h,t,t,priority⟩
    let apps := CollectionTransfers.applications I P
    ∃ ys o, clear reg b reading = .ok ys ∧
      Composition.Witness (Family.model apps.atParagraph CollectionTransfers.domain
        CollectionTransfers.possible) a o ∧
      (∀ id, (ys.filter (fun r => r.ref == id)).length ≤ 1) ∧
      ∀ z ∈ ys, ∃ n d r op, source ys n d = some z ∧ reg.entry z.ref = some op ∧
        legalDay op.wire reading = some (some b.date.day) ∧
        o.caseResult.rows.get? n = some r ∧ CollectionTransfers.cash r d = op.amount ∧
        (o.entries n d).transfer.debit = op.amount + op.fee ∧
        (o.entries n d).shares.first + (o.entries n d).accounts .unapplied = op.amount := by
  intro a apps
  obtain ⟨valid,ys,passed,g,feeEq⟩ := loaded reg f ids t b sale reading other h priority run
  obtain ⟨_,_,mem,once,_⟩ := cleared _ _ _ _ passed
  obtain ⟨o,w⟩ := CollectionTransfers.joint a valid
  refine ⟨ys,o,passed,(apps.witness_iff _ _ a o).mpr w,once,?_⟩
  intro z hz
  obtain ⟨n,d,hit⟩ := located ys z hz
  obtain ⟨x,_,id,op,_,entry,_,_,pos,date,eq⟩ := (mem z).mp hz
  subst z
  have post := CollectionTransfers.prior _ _ w
  have mapping : o.caseResult.rows.map Row.payment = h.caseFile.payments :=
    (NovationCollections.no_double_collection _ _ post).1
  have amount := slot_rows g n d
  change ((source ys n d).map Receipt.amount).getD 0 = _ at amount
  rw [hit,← mapping,List.get?_map] at amount
  cases row : o.caseResult.rows.get? n with
  | none =>
    rw [row] at amount
    change op.amount = 0 at amount
    omega
  | some r =>
    rw [row] at amount
    have cash : CollectionTransfers.cash r d = op.amount := amount.symm
    have actual := NovationCollections.exact_rows _ valid _ post
    change o.caseResult.rows = NovationCollections.rows a.history.caseFile at actual
    have active : CollectionTransfers.active a.history n d :=
      ⟨r,by rw [← actual]; exact row,by rw [cash]; exact pos⟩
    have link := (((Family.witness_iff ..).mp w).1.2 n d active).2 r row
    have chargeEq : a.history.fee n d = op.fee := by
      change h.fee n d = op.fee
      rw [feeEq,slot_fee _ _ _ _ _ hit]
      simp [fee,ticket,entry]
    refine ⟨n,d,r,op,hit,entry,date,row,cash,?_,?_⟩
    · rw [link.2.2.2.2.2.1,cash,chargeEq]
    · rw [link.1,Nat.add_comm,link.2.2.2.2.1,cash]

end Obligations.Audit.CollectionWires

namespace Obligations.Audit.CollectionWires.Example
open Consistency MultipleSureties CollectionDocuments WireConsistency
open NovationCollections.Example
open NovationSetoff.Example (day)

private def op (step : Nat) : Operation Bool String :=
  ⟨documents.deed.replacement.target,step,false,false,20,2,
   ⟨"отправитель","получатель","Пермь",some 20,some 21⟩⟩

private def register : Register Bool String where
  operation
    | "копия" | "квитанция" => some "банк-1"
    | "другой перевод" => some "банк-2"
    | "внутри" => some "банк-3"
    | "ожидание" => some "банк-4"
    | _ => none
  entry
    | "банк-1" => some (op 1)
    | "банк-2" => some (op 2)
    | "банк-3" => some {op 3 with wire := ⟨"Б","Б","Пермь",none,some 20⟩}
    | "банк-4" => some {op 4 with wire := ⟨"А","Б","Пермь",some 21,some 22⟩}
    | _ => none

private def first := ticket (op 1) "квитанция"
private def copy := ticket (op 1) "копия"
private def second := ticket (op 2) "другой перевод"
private def withinOne := ticket (op 3) "внутри"
private def future := ticket (op 4) "ожидание"
private def packet (rs : List (Receipt Bool)) : Batch Bool String :=
  ⟨documents.deed.replacement.target,day 20,rs⟩

private def checkBank (xs : List (Receipt Bool)) (reading := Reading.sarbash) :=
  clear register (packet xs) reading

example : checkBank [first,copy,future] = .ok [ticket (op 1) "банк-1"] := by rfl
example : checkBank [second,copy,first] =
    .ok [ticket (op 1) "банк-1",ticket (op 2) "банк-2"] := by rfl
example : checkBank [withinOne] = .error (.sourceGap "банк-3") := by rfl
example : checkBank [withinOne] .plenum54 = .ok [ticket (op 3) "банк-3"] := by rfl
example : checkBank [future] = .ok [] := by rfl
example : checkBank [first,{copy with amount := 21}] = .error (.mismatch "копия") := by rfl
example : checkBank [{copy with ref := "?"}] = .error (.unknownOperation "?") := by rfl

private def sale := some (NovationCollections.Sale.mk pledge 35)
private def raw := packet [second,copy,first,future]
private def ready := load register documents (day 20) raw sale .sarbash (fun _ _ => 0)
private def h := ready.toOption.get (by rfl)
private def a : Assessment (CollectionTransfers.History Bool String) Surety.Priority :=
  ⟨h,day 20,day 20,.originalFirst⟩

private theorem ids : Identified documents := by
  intro i j
  cases i <;> cases j
  · exact fun _ => rfl
  · exact fun e => False.elim ((by decide : "П" ≠ "П2") e)
  · exact fun e => False.elim ((by decide : "П2" ≠ "П") e)
  · exact fun _ => rfl

theorem actual : ∃ o, Composition.Witness (CollectionTransfers.model Bool String) a o := by
  have ran : ready = .ok h := by rfl
  exact CollectionTransfers.joint a (loaded _ _ ids _ _ _ _ _ _ .originalFirst ran).1

-- Два платежа по 20 при остатке лимита 30. Комиссии 2 и 2 уплачены сверху.
theorem amounts (o) (w : Composition.Witness (CollectionTransfers.model Bool String) a o) :
    o.caseResult.rows.length = 2 ∧
    (o.entries 0 false).transfer.debit + (o.entries 1 false).transfer.debit = 44 ∧
    (o.entries 0 false).shares.first = 20 ∧ (o.entries 1 false).shares.first = 10 ∧
    (o.entries 1 false).accounts .unapplied = 10 ∧
    left o.caseResult.before.balance o.caseResult.rows = 20 := by
  have ran : ready = .ok h := by rfl
  have ok : CollectionTransfers.domain a := (loaded _ _ ids _ _ _ _ _ _ .originalFirst ran).1
  have prior := CollectionTransfers.prior _ _ w
  have rows := NovationCollections.exact_rows _ ok _ prior
  have balance := ((Family.witness_iff ..).mp prior).1.1.2.2.2.1
  have act (n : Nat) (r) (hit : (NovationCollections.rows a.history.caseFile).get? n = some r)
      (positive : 0 < CollectionTransfers.cash r false) :
      o.entries n false = DesignatedTransferParagraphs.statement (CollectionTransfers.transfer a.history n false) :=
    CollectionTransfers.exact_entry a ok o w n false ⟨r,hit,positive⟩
  let rs := NovationCollections.rows a.history.caseFile
  have one := act 0 (rs.get ⟨0,by change 0 < 2; decide⟩) rfl (show 0 < 20 by decide)
  have two := act 1 (rs.get ⟨1,by change 1 < 2; decide⟩) rfl (show 0 < 20 by decide)
  rw [rows,balance,one,two]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.CollectionWires.Example
