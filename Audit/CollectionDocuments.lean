import Audit.NovationCollections

namespace Obligations.Audit.CollectionDocuments
open MultipleSureties Consistency Surety

/-- Отдельная запись о поступлении по новому долгу. Номер шага задаёт
установленную последовательность после зачёта, а не порядок загрузки.
У записи должника payer определяет, с чьей выплатой сравнивают платёж. -/
structure Receipt (I : Type) where
  ref : String
  step : Nat
  payer : I
  debtor : Bool
  amount : Nat
  deriving DecidableEq

variable {I P : Type}

def rank (x : Receipt I) := 2*x.step + if x.debtor then 0 else 1

def Compatible (x y : Receipt I) :=
  (x.ref = y.ref → x = y) ∧ (rank x = rank y → x = y) ∧ (x.step = y.step → x.payer = y.payer)

def Consistent (xs : List (Receipt I)) :=
  ∀ x ∈ xs, ∀ y ∈ xs, Compatible x y

def Ordered : List (Receipt I) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, rank x < rank y) ∧ Ordered xs

private def put (x : Receipt I) : List (Receipt I) → List (Receipt I)
  | [] => [x]
  | y :: ys =>
    if rank x < rank y then x :: y :: ys
    else if rank x = rank y then y :: ys
    else y :: put x ys

private def sort : List (Receipt I) → List (Receipt I)
  | [] => []
  | x :: xs => put x (sort xs)

private theorem subset_put (x : Receipt I) (xs : List (Receipt I)) (z)
    (mem : z ∈ put x xs) : z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simpa [put] using mem
  | cons y ys ih =>
    rw [put] at mem
    split at mem
    · exact List.mem_cons.mp mem
    · split at mem
      · exact .inr mem
      · rcases List.mem_cons.mp mem with rfl | rest
        · exact .inr (.head _)
        · exact (ih rest).imp_right (fun m => .tail _ m)

private theorem ordered_put (x : Receipt I) (xs : List (Receipt I)) (ok : Ordered xs) :
    Ordered (put x xs) := by
  induction xs with
  | nil => simp [put,Ordered]
  | cons y ys ih =>
    rw [put]
    split
    · rename_i lt
      refine ⟨?_,ok⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact lt
      · exact Nat.lt_trans lt (ok.1 z rest)
    · split
      · exact ok
      · refine ⟨?_,ih ok.2⟩
        intro z mem
        rcases subset_put x ys z mem with rfl | rest
        · omega
        · exact ok.1 _ rest

private theorem mem_put (x : Receipt I) (xs : List (Receipt I))
    (ok : ∀ y ∈ xs, rank x = rank y → x = y) (z) :
    z ∈ put x xs ↔ z = x ∨ z ∈ xs := by
  refine ⟨subset_put x xs z,?_⟩
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    rw [put]
    split
    · exact List.mem_cons.mpr
    · split
      · rename_i eq
        rw [ok y (.head _) eq]
        exact fun h => h.elim (fun e => List.mem_cons.mpr (.inl e)) id
      · intro h
        apply List.mem_cons.mpr
        have sub := ih (fun q m => ok q (.tail _ m))
        rcases h with same | mem
        · exact .inr (sub (.inl same))
        · exact (List.mem_cons.mp mem).imp_right (fun m => sub (.inr m))

private theorem sorted (xs : List (Receipt I)) (ok : Consistent xs) :
    Ordered (sort xs) ∧ ∀ z, z ∈ sort xs ↔ z ∈ xs := by
  induction xs with
  | nil => exact ⟨trivial,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ord,mem⟩ := ih (fun y hy z hz => ok y (.tail _ hy) z (.tail _ hz))
    refine ⟨ordered_put _ _ ord,fun z => ?_⟩
    rw [sort,mem_put x _ (fun y hy => (ok x (.head _) y (.tail _ ((mem y).mp hy))).2.1),mem,List.mem_cons]

theorem unique (xs ys : List (Receipt I)) (l : Ordered xs) (r : Ordered ys)
    (same : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases (same y).mpr (.head _)
  | cons x xs ih =>
    cases ys with
    | nil => cases (same x).mp (.head _)
    | cons y ys =>
      have eq : x = y := by
        rcases List.mem_cons.mp ((same x).mp (.head _)) with e | a
        · exact e
        rcases List.mem_cons.mp ((same y).mpr (.head _)) with e | b
        · exact e.symm
        exact False.elim (Nat.lt_asymm (r.1 _ a) (l.1 _ b))
      subst y
      apply congrArg (List.cons x)
      apply ih _ l.2 r.2
      intro z
      by_cases e : z = x
      · subst z
        exact ⟨fun h => False.elim (Nat.lt_irrefl _ (l.1 _ h)),fun h => False.elim (Nat.lt_irrefl _ (r.1 _ h))⟩
      · simpa [e] using same z

variable [DecidableEq I]

private instance (x y : Receipt I) : Decidable (Compatible x y) := by
  unfold Compatible
  infer_instance

def check (xs : List (Receipt I)) :=
  xs.all fun x => xs.all fun y => decide (Compatible x y)

def canonical (xs : List (Receipt I)) : Option (List (Receipt I)) :=
  if check xs then some (sort xs) else none

theorem checked (xs : List (Receipt I)) : check xs = true ↔ Consistent xs := by
  simp [check,List.all_eq_true,Consistent]

theorem canonical_iff (xs ys : List (Receipt I)) :
    canonical xs = some ys ↔ Consistent xs ∧ Ordered ys ∧ ∀ z, z ∈ ys ↔ z ∈ xs := by
  unfold canonical
  split
  · rename_i h
    have ok := (checked xs).mp h
    obtain ⟨ord,mem⟩ := sorted xs ok
    constructor
    · intro eq
      cases Option.some.inj eq
      exact ⟨ok,ord,mem⟩
    · rintro ⟨_,r,same⟩
      exact congrArg some (unique _ _ ord r (fun z => (mem z).trans (same z).symm))
  · rename_i fail
    have no : ¬ Consistent xs := fun ok => fail ((checked xs).mpr ok)
    simp [no]

theorem invariant (xs ys : List (Receipt I)) (same : ∀ z, z ∈ xs ↔ z ∈ ys) :
    canonical xs = canonical ys := by
  have eq (rs) : canonical xs = some rs ↔ canonical ys = some rs := by
    rw [canonical_iff,canonical_iff]
    simp only [Consistent,same]
  cases a : canonical xs with
  | some rs => exact ((eq rs).mp a).symm
  | none =>
    cases b : canonical ys with
    | none => rfl
    | some rs => rw [(eq rs).mpr b] at a; contradiction

theorem rejected (xs : List (Receipt I)) :
    canonical xs = none ↔ ∃ x ∈ xs, ∃ y ∈ xs, ¬ Compatible x y := by
  have neg : canonical xs = none ↔ ¬ Consistent xs := by
    simp [canonical,← checked]
  rw [neg]
  constructor
  · intro no
    apply Classical.byContradiction
    exact fun h => no fun x hx y hy => Classical.byContradiction fun bad => h ⟨x,hx,y,hy,bad⟩
  · rintro ⟨x,hx,y,hy,bad⟩ ok
    exact bad (ok x hx y hy)

def solo (x : Receipt I) : Payment I :=
  if x.debtor then ⟨x.payer,x.amount,0⟩ else ⟨x.payer,0,x.amount⟩

def group : List (Receipt I) → List (Payment I)
  | [] => []
  | [x] => [solo x]
  | x :: y :: xs =>
    if x.step = y.step then ⟨x.payer,x.amount,y.amount⟩ :: group xs
    else solo x :: group (y :: xs)

/-- Отдельное основание для каждой строки расчёта. Пара возникает только
при едином номере шага, одинаковом поручителе и разных плательщиках. -/
inductive Grouped : List (Receipt I) → List (Payment I) → Prop
  | empty : Grouped [] []
  | single (x : Receipt I) {xs ps} (alone : ∀ y ∈ xs, x.step < y.step)
      (rest : Grouped xs ps) : Grouped (x :: xs) (solo x :: ps)
  | pair (x y : Receipt I) {xs ps} (same : x.step = y.step) (who : x.payer = y.payer)
      (first : x.debtor = true) (second : y.debtor = false)
      (rest : Grouped xs ps) : Grouped (x :: y :: xs) (⟨x.payer,x.amount,y.amount⟩ :: ps)

private theorem before (x y : Receipt I) (lt : rank x < rank y) :
    x.step < y.step ∨ (x.step = y.step ∧ x.debtor = true ∧ y.debtor = false) := by
  unfold rank at lt
  cases a : x.debtor <;> cases b : y.debtor <;> simp [a,b] at lt ⊢ <;> omega

private theorem grouped : ∀ xs : List (Receipt I), Ordered xs → Consistent xs → Grouped xs (group xs)
  | [],_,_ => .empty
  | [x],_,_ => .single x (by simp) .empty
  | x :: y :: xs,ord,ok => by
    rw [group]
    have lt := before x y (ord.1 y (.head _))
    split
    · rename_i same
      have sides := (lt.resolve_left (by omega)).2
      exact .pair x y same ((ok x (.head _) y (.tail _ (.head _))).2.2 same) sides.1 sides.2
        (grouped xs ord.2.2 (fun u hu v hv => ok u (.tail _ (.tail _ hu)) v (.tail _ (.tail _ hv))))
    · rename_i diff
      refine .single x ?_ (grouped (y :: xs) ord.2
        (fun u hu v hv => ok u (.tail _ hu) v (.tail _ hv)))
      intro z mem
      rcases List.mem_cons.mp mem with rfl | rest
      · omega
      · have rel := before y z (ord.2.1 z rest)
        omega

def debtorCash (x : Receipt I) := if x.debtor then x.amount else 0
def suretyCash (x : Receipt I) := if x.debtor then 0 else x.amount

theorem amounts {xs : List (Receipt I)} {ps} (g : Grouped xs ps) :
    total Payment.debtor ps = total debtorCash xs ∧
    total Payment.cash ps = total suretyCash xs ∧
    ∀ i, offered ps i = byPayer Receipt.payer suretyCash xs i := by
  unfold offered byPayer
  induction g with
  | empty => exact ⟨rfl,rfl,fun _ => rfl⟩
  | single x _ _ ih =>
    obtain ⟨a,b,c⟩ := ih
    cases e : x.debtor <;> simp only [total,solo,e,if_true,Bool.false_eq_true,if_false,a,b,c] <;>
      simp [debtorCash,suretyCash,e]
  | pair x y _ who first second _ ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [total,a,b,c]
    simp [debtorCash,suretyCash,first,second,who]

def payments (xs : List (Receipt I)) := (canonical xs).map group

theorem payments_exact (xs : List (Receipt I)) (ps) (run : payments xs = some ps) :
    ∃ ys, Consistent xs ∧ Ordered ys ∧ (∀ z, z ∈ ys ↔ z ∈ xs) ∧ Grouped ys ps := by
  cases h : canonical xs with
  | none => simp [payments,h] at run
  | some ys =>
    simp [payments,h] at run
    subst ps
    obtain ⟨ok,ord,mem⟩ := (canonical_iff ..).mp h
    exact ⟨ys,ok,ord,mem,grouped ys ord (fun x hx y hy => ok x ((mem x).mp hx) y ((mem y).mp hy))⟩

/-- Пакет привязан к ключу нового долга и дате среза. -/
structure Batch (I P : Type) where
  target : Discharge.Target String P
  date : Moment
  receipts : List (Receipt I)

inductive Problem where
  | wrongFile
  | incompatibleReceipts
  | calculation (issue : Damages.Issue String)
  | unresolvedSurety
  | missingPledge

variable [DecidableEq P]

def resolved (h : NovationSurety.History I P) (p : Payment I) :=
  match NovationSurety.decision h p.payer with
  | some (.ok _) => true
  | _ => false

def secured (h : NovationSurety.History I P) : Option (NovationCollections.Sale P) → Bool
  | none => true
  | some s => decide (s.pledge ∈ h.changed.carried ∧ s.pledge.method = .pledge)

def prepare (f : NovationSurety.File I P) (t : Moment) (b : Batch I P)
    (sale : Option (NovationCollections.Sale P)) :
    Except Problem (NovationCollections.History I P) :=
  if b.target = f.deed.replacement.target ∧ b.date = t then
    match payments b.receipts with
    | none => .error .incompatibleReceipts
    | some ps =>
      match NovationSurety.calculate f t with
      | .error e => .error (.calculation e)
      | .ok h =>
        if ps.all (resolved h) then
          if secured h sale then .ok ⟨h,ps,sale⟩ else .error .missingPledge
        else .error .unresolvedSurety
  else .error .wrongFile

theorem same_file (f : NovationSurety.File I P) (t : Moment) (b : Batch I P)
    (sale : Option (NovationCollections.Sale P)) (ys)
    (same : ∀ z, z ∈ b.receipts ↔ z ∈ ys) :
    prepare f t b sale = prepare f t {b with receipts := ys} sale := by
  simp only [prepare,payments,invariant b.receipts ys same]

def Identified (f : NovationSurety.File I P) :=
  ∀ i j, (f.prior i).id = (f.prior j).id → i = j

private theorem resolved_iff (h : NovationSurety.History I P) (p : Payment I) :
    resolved h p = true ↔ ∃ n, NovationSurety.decision h p.payer = some (.ok n) := by
  unfold resolved
  cases NovationSurety.decision h p.payer with
  | none => simp
  | some r => cases r <;> simp

private theorem secured_iff (h : NovationSurety.History I P) (sale) :
    secured h sale = true ↔
      ∀ s, sale = some s → s.pledge ∈ h.changed.carried ∧ s.pledge.method = .pledge := by
  cases sale <;> simp [secured]

theorem prepared_iff (f : NovationSurety.File I P) (ids : Identified f) (t : Moment)
    (b : Batch I P) (sale) (h : NovationCollections.History I P) (reading : Priority) :
    prepare f t b sale = .ok h ↔
      b.target = f.deed.replacement.target ∧ b.date = t ∧
      payments b.receipts = some h.payments ∧ h.file.toFile = f ∧ h.sale = sale ∧
      NovationCollections.domain ⟨h,t,t,reading⟩ := by
  constructor
  · intro run
    unfold prepare at run
    split at run
    · rename_i file
      split at run
      · contradiction
      · rename_i ps docs
        split at run
        · contradiction
        · rename_i x computed
          split at run
          · rename_i claims
            split at run
            · rename_i pledge
              cases Except.ok.inj run
              obtain ⟨orig,valid⟩ := (NovationSurety.calculated _ _ _).mp computed
              have identity : Identified x.toFile := orig.symm ▸ ids
              exact ⟨file.1,file.2,docs,orig,rfl,valid,identity,
                fun p mem => (resolved_iff x p).mp (List.all_eq_true.mp claims p mem),
                (secured_iff ..).mp pledge⟩
            · contradiction
          · contradiction
    · contradiction
  · rintro ⟨key,date,docs,base,rfl,valid,_,ok,pledge⟩
    have computed := (NovationSurety.calculated f t h.file).mpr ⟨base,valid⟩
    have yes : h.payments.all (resolved h.file) = true :=
      List.all_eq_true.mpr (fun p mem => (resolved_iff ..).mpr (ok p mem))
    have cover := (secured_iff h.file h.sale).mpr pledge
    simp [prepare,key,date,docs,computed,yes,cover]

theorem from_documents (f : NovationSurety.File I P) (ids : Identified f) (t : Moment)
    (b : Batch I P) (sale) (h : NovationCollections.History I P) (reading : Priority)
    (run : prepare f t b sale = .ok h) :
    let a : Assessment (NovationCollections.History I P) Priority := ⟨h,t,t,reading⟩
    let apps := NovationCollections.applications I P
    ∃ ys o, Ordered ys ∧ (∀ z, z ∈ ys ↔ z ∈ b.receipts) ∧ Grouped ys h.payments ∧
      Composition.Witness (Family.model apps.atParagraph NovationCollections.domain
        NovationCollections.possible) a o ∧
      o.rows.map Row.payment = h.payments ∧
      total Row.fromDebtor o.rows + total Row.credit o.rows + total Row.extra o.rows =
        total debtorCash ys + total suretyCash ys ∧
      total Row.fromDebtor o.rows + total Row.credit o.rows + left o.before.balance o.rows =
        o.before.balance ∧
      ∀ i, paid o.rows i ≤ min (NovationCollections.allowance o.before i)
        (byPayer Receipt.payer suretyCash ys i) := by
  intro a apps
  obtain ⟨_,_,docs,_,_,valid⟩ := (prepared_iff f ids t b sale h reading).mp run
  obtain ⟨ys,_,ord,mem,g⟩ := payments_exact _ _ docs
  obtain ⟨o,w⟩ := NovationCollections.joint a valid
  obtain ⟨mapping,bal,totalCash,cap⟩ := NovationCollections.no_double_collection _ _ w
  obtain ⟨d,c,byId⟩ := amounts g
  refine ⟨ys,o,ord,mem,g,(apps.witness_iff _ _ a o).mpr w,mapping,
    totalCash.trans (by rw [← d,← c]),bal,?_⟩
  intro i
  rw [← byId i]
  exact cap i

theorem no_duplicate (xs ys : List (Receipt I)) (run : canonical xs = some ys)
    (id : String) : (ys.filter (fun x => x.ref == id)).length ≤ 1 := by
  obtain ⟨ok,ord,mem⟩ := (canonical_iff ..).mp run
  have sub : ∀ x ∈ ys, x ∈ xs := fun x => (mem x).mp
  clear run mem
  induction ys with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    rw [List.filter]
    split
    · rename_i hit
      have empty : ys.filter (fun x => x.ref == id) = [] := by
        cases eq : ys.filter (fun x => x.ref == id) with
        | nil => rfl
        | cons z zs =>
          have here : z ∈ ys.filter (fun x => x.ref == id) := by rw [eq]; exact .head _
          obtain ⟨member,same⟩ := List.mem_filter.mp here
          have equal := (ok y (sub _ (.head _)) z (sub _ (.tail _ member))).1
            ((eq_of_beq hit).trans (eq_of_beq same).symm)
          have lt := ord.1 z member
          rw [equal] at lt
          exact False.elim (Nat.lt_irrefl _ lt)
      rw [empty]
      exact Nat.le_refl _
    · exact ih ord.2 (fun z hz => sub z (.tail _ hz))

namespace Example
open NovationCollections.Example
open NovationSetoff.Example (day)
private def first : Receipt Bool := ⟨"П-1",1,false,false,20⟩
private def another : Receipt Bool := ⟨"П-2",2,false,false,20⟩
private def debtor : Receipt Bool := ⟨"Д",2,true,true,15⟩
private def last : Receipt Bool := ⟨"Г",2,true,false,40⟩
private def batch (xs : List (Receipt Bool)) : Batch Bool String :=
  ⟨documents.deed.replacement.target,day 20,xs⟩
private def review (xs : List (Receipt Bool)) :=
  prepare documents (day 20) (batch xs) (some ⟨pledge,35⟩)

private def report (xs : List (Receipt Bool)) :=
  (review xs).map fun h =>
    let rs := NovationCollections.rows h
    (paid rs false,paid rs true,total Row.fromDebtor rs,total Row.extra rs,
      left h.file.balance rs,rs.map (fun r => r.split.repeated))

example : report [first,first] = .ok (20,0,0,0,30,[0]) := by rfl
example : report [another,first] = .ok (30,0,0,10,20,[0,0]) := by rfl
example : report [last,first,debtor,first,debtor,last] = .ok (20,15,15,25,0,[0,15]) := by rfl
example : review [first,{first with amount := 21}] = .error .incompatibleReceipts := by rfl
example : review [first,{first with step := 2}] = .error .incompatibleReceipts := by rfl
example : review [first,{first with ref := "другой номер"}] = .error .incompatibleReceipts := by rfl
example : review [debtor,another] = .error .incompatibleReceipts := by rfl
example : review [debtor,{debtor with step := 3,payer := false}] = .error .incompatibleReceipts := by rfl
example : prepare documents (day 19) (batch [first]) none = .error .wrongFile := by rfl
example : prepare documents (day 20)
    {batch [first] with target := {documents.deed.replacement.target with duty := "иной долг"}} none =
    .error .wrongFile := by rfl
end Example
end Obligations.Audit.CollectionDocuments
