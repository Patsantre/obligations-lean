import Audit.MultipleSureties

namespace Obligations.Audit.NovationCollections
open Consistency Surety MultipleSureties

/-- Установлена общность залога по новому долгу. Выручка чистая. Права
раздельных поручителей при разделе с кредитором учитываются в сумме. -/
structure Sale (P : Type) where
  pledge : Novation.Security P
  available : Nat

structure History (I P : Type) where
  file : NovationSurety.History I P
  payments : List (Payment I)
  sale : Option (Sale P)

structure Outcome (I P : Type) where
  before : NovationSurety.Outcome I P
  rows : List (Row I)
  distribution : Option Distribution

variable {I P : Type} [DecidableEq I] [DecidableEq P]

def initial (a : Assessment (History I P) Priority) : Assessment (NovationSurety.History I P) Unit :=
  ⟨a.history.file,a.cut,a.knownThrough,()⟩

def limit : Option (Except Issue Nat) → Nat
  | some (.ok n) => n
  | _ => 0

def room (h : History I P) (i : I) := limit (NovationSurety.decision h.file i)
def allowance (o : NovationSurety.Outcome I P) (i : I) := limit ((o.awards i).map (·.result))
def rows (h : History I P) := journal h.file.balance (room h) h.payments

def claims (b : Nat) (rs : List (Row I)) : Balances := ⟨left b rs,total Row.credit rs⟩

def proceeds (h : History I P) : SuretyConsistency.ProceedsHistory :=
  ⟨claims h.file.balance (rows h),(h.sale.map (·.available)).getD 0,h.file.ledger.asOf.day⟩

def domain (a : Assessment (History I P) Priority) :=
  let h := a.history
  NovationSurety.domain (initial a) ∧
  (∀ i j, (h.file.prior i).id = (h.file.prior j).id → i = j) ∧
  (∀ p ∈ h.payments, ∃ n, NovationSurety.decision h.file p.payer = some (.ok n)) ∧
  ∀ s, h.sale = some s → s.pledge ∈ h.file.changed.carried ∧ s.pledge.method = .pledge

def possible (a : Assessment (History I P) Priority) (o : Outcome I P) :=
  let h := a.history
  NovationSurety.possible (initial a) o.before ∧
  o.rows = journal o.before.balance (allowance o.before) h.payments ∧
  claims o.before.balance o.rows = (proceeds h).balances ∧
  (h.sale = none → o.distribution = none)

inductive View (I P : Type) where
  | prior (v : NovationSurety.View I P)
  | receipt (index : Nat)
  | sale

def paragraph : View I P → Paragraphs.Paragraph
  | .prior v => NovationSurety.paragraph v
  | .receipt _ => ⟨.security,10⟩
  | .sale => ⟨.security,9⟩

def question (h : History I P) (n : Nat) :=
  (((rows h).get? n).map Row.question).getD ⟨0,0,0⟩

def answer (o : Outcome I P) (n : Nat) :=
  ((o.rows.get? n).map Row.split).getD ⟨0,0,0⟩

def parts (I P : Type) [DecidableEq I] [DecidableEq P] :
    View I P → Family.Part (History I P) Priority (Outcome I P)
  | .prior v =>
    let part := NovationSurety.parts I P v
    {Family.part part.localModel ⟨fun h => part.inputs.facts h.file,fun _ => part.inputs.reading ()⟩
      (fun o => part.outcome o.before) with applies := fun a => part.applies (initial a)}
  | .receipt n =>
    {Family.part SuretyConsistency.repeatModel ⟨fun h => question h n,fun _ => ()⟩
      (fun o => answer o n) with
      applies := fun a => ((rows a.history).get? n).isSome = true}
  | .sale =>
    {Family.part SuretyConsistency.proceedsModel ⟨proceeds,id⟩ (·.distribution) with
      applies := fun a => a.history.sale.isSome = true}

def applications (I P : Type) [DecidableEq I] [DecidableEq P] :
    ParagraphSources.Applications (View I P) (History I P) Priority (Outcome I P) :=
  ⟨paragraph,parts I P,by
    intro v
    cases v with
    | prior v => exact NovationSurety.registered v
    | receipt _ | sale => exact .direct⟩

def model (I P : Type) [DecidableEq I] [DecidableEq P] := Family.model (parts I P) domain possible

private theorem agrees (a : Assessment (History I P) Priority) (valid : domain a)
    (o : NovationSurety.Outcome I P) (w : Composition.Witness (NovationSurety.model I P) (initial a) o) :
    journal o.balance (allowance o) a.history.payments = rows a.history := by
  have bal : o.balance = a.history.file.balance := ((Family.witness_iff ..).mp w).1.2.2.2.1
  have eq : allowance o = room a.history :=
    funext fun i => congrArg limit (NovationSurety.decision_exact _ valid.1 _ w i)
  rw [bal,eq]
  rfl

theorem joint : JointlyRealizable (model I P) := by
  intro a valid
  let h := a.history
  obtain ⟨o,w⟩ := NovationSurety.joint (initial a) valid.1
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have date : a.cut = a.knownThrough := valid.1.1
  have stamp : h.file.ledger.asOf = a.knownThrough := Setoff.evaluate_dated _ _ _ _ valid.1.2.2.2.2.1
  have saleOK : SuretyConsistency.proceedsModel.admissible ((parts I P .sale).inputs a) := by
    change a.knownThrough.before a.cut = false ∧ h.file.ledger.asOf.day ≤ a.cut.day
    simp [stamp,date,Moment.before]
  obtain ⟨d,v⟩ := SuretyConsistency.proceeds_realizable _ saleOK
  let out : Outcome I P := ⟨o,rows h,if h.sale.isSome then d else none⟩
  refine ⟨out,(Family.witness_iff ..).mpr ⟨⟨ok,(agrees a valid o w).symm,?_,?_⟩,?_⟩⟩
  · change claims o.balance (rows h) = claims h.file.balance (rows h)
    rw [ok.2.2.2.1]; rfl
  · intro no
    change h.sale = none at no
    simp [out,no]
  intro view active
  cases view with
  | prior i => exact all i active
  | sale =>
    change h.sale.isSome = true at active
    change Composition.Witness SuretyConsistency.proceedsModel _ (if h.sale.isSome then d else none)
    rw [if_pos active]
    exact v
  | receipt n =>
    change ((rows h).get? n).isSome = true at active
    cases hit : (rows h).get? n with
    | none => rw [hit] at active; contradiction
    | some r =>
      obtain ⟨len,eq⟩ := List.get?_eq_some.mp hit
      have mem : r ∈ rows h := eq ▸ List.get_mem _ _ len
      have ord := ordered _ _ _ r mem
      let q : Assessment SuretyConsistency.RepeatHistory Unit := ⟨r.question,a.cut,a.knownThrough,()⟩
      obtain ⟨s,u⟩ := SuretyConsistency.repeat_realizable q ord
      have e : s = r.split := (SuretyConsistency.repeat_iff _ ord _).mp u.1
      subst s
      change Composition.Witness SuretyConsistency.repeatModel
        ⟨question h n,a.cut,a.knownThrough,()⟩ (answer out n)
      simp only [question,answer,out,hit,Option.map,Option.getD]
      exact u

theorem registry_joint : JointlyRealizable
    (Family.model (applications I P).atParagraph domain possible) :=
  ((applications I P).joint_iff domain possible).mpr joint

theorem initial_witness (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) :
    Composition.Witness (NovationSurety.model I P) (initial a) o.before := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  exact (Family.witness_iff ..).mpr ⟨ok.1,fun v => all (.prior v)⟩

theorem exact_rows (a : Assessment (History I P) Priority) (valid : domain a) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) : o.rows = rows a.history :=
  (((Family.witness_iff ..).mp w).1.2.1).trans (agrees a valid _ (initial_witness _ _ w))

theorem no_double_collection (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) :
    let rs := o.rows
    rs.map Row.payment = a.history.payments ∧
    total Row.fromDebtor rs + total Row.credit rs + left o.before.balance rs = o.before.balance ∧
    total Row.fromDebtor rs + total Row.credit rs + total Row.extra rs =
      total Payment.debtor a.history.payments + total Payment.cash a.history.payments ∧
    ∀ i, paid rs i ≤ min (allowance o.before i) (offered a.history.payments i) := by
  have eq := ((Family.witness_iff ..).mp w).1.2.1
  rw [eq]
  obtain ⟨b,c,k,_⟩ := balanced o.before.balance (allowance o.before) a.history.payments
  exact ⟨documents ..,b,c,k⟩

theorem old_limit (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (i : I) (cap : Nat)
    (limited : (a.history.file.prior i).totalPaymentLimit = some cap) :
    paid o.rows i ≤ cap - received a.history.file.receipts a.cut.day
      (fun e => e.under = some (a.history.file.prior i).id) := by
  apply Nat.le_trans ((no_double_collection _ _ w).2.2.2 i)
  apply Nat.le_trans (Nat.min_le_left ..)
  unfold allowance
  cases hit : o.before.awards i with
  | none => exact Nat.zero_le _
  | some x =>
    simp only [Option.map]
    cases run : x.result with
    | error e => exact Nat.zero_le _
    | ok n => exact (NovationSurety.bounds _ _ (initial_witness _ _ w) i x hit n run).2.2 cap limited

theorem proceeds_balance (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (s : Sale P) (sale : a.history.sale = some s)
    (d) (done : o.distribution = some d) :
    d.toCreditor + d.toSurety + d.surplus = s.available ∧
    d.toSurety + d.remaining.surety = total Row.credit o.rows ∧
    total Row.fromDebtor o.rows + total Row.credit o.rows + d.toCreditor +
      d.remaining.originalCreditor = o.before.balance ∧
    total Row.fromDebtor o.rows + d.toCreditor + d.toSurety +
      d.remaining.originalCreditor + d.remaining.surety = o.before.balance := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have active : a.history.sale.isSome = true := by rw [sale]; rfl
  have legal := (all .sale active).1
  change SuretyConsistency.proceedsModel.possible ((parts I P .sale).inputs a) o.distribution at legal
  rw [done] at legal
  have cash : d.toCreditor + d.toSurety + d.surplus = (proceeds a.history).available := legal.1
  have senior : d.toCreditor + d.remaining.originalCreditor =
      (proceeds a.history).balances.originalCreditor := legal.2.1
  have junior : d.toSurety + d.remaining.surety = (proceeds a.history).balances.surety := legal.2.2.1
  rw [← ok.2.2.1] at senior junior
  change d.toCreditor + d.remaining.originalCreditor = left o.before.balance o.rows at senior
  change d.toSurety + d.remaining.surety = total Row.credit o.rows at junior
  have bal := (no_double_collection _ _ w).2.1
  exact ⟨by simpa [proceeds,sale] using cash,junior,by omega,by omega⟩

theorem primary (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (sale : a.history.sale.isSome = true)
    (reading : a.reading = .originalFirst) :
    ∃ d, o.distribution = some d ∧ (0 < d.toSurety → d.remaining.originalCreditor = 0) := by
  obtain ⟨d,run,first⟩ := SuretyConsistency.original_first_pays (proceeds a.history)
  rw [← reading] at run
  exact ⟨d,(((Family.witness_iff ..).mp w).2 .sale sale).2 () () (.posted d) run,first⟩

theorem same_residual (a b : Assessment (History I P) Priority) (ha : domain a) (hb : domain b)
    (x y : Outcome I P) (wx : Composition.Witness (model I P) a x)
    (wy : Composition.Witness (model I P) b y)
    (file : a.history.file = b.history.file)
    (debtor : total Payment.debtor a.history.payments = total Payment.debtor b.history.payments)
    (same : ∀ i, offered a.history.payments i = offered b.history.payments i) :
    left x.before.balance x.rows = left y.before.balance y.rows := by
  have bx : x.before.balance = a.history.file.balance := ((Family.witness_iff ..).mp wx).1.1.2.2.2.1
  have by' : y.before.balance = b.history.file.balance := ((Family.witness_iff ..).mp wy).1.1.2.2.2.1
  rw [bx,by',exact_rows _ ha _ wx,exact_rows _ hb _ wy]
  unfold rows room
  rw [file]
  exact order_independent _ _ _ _ debtor same

/-- При общей очередности первоначального кредитора его часть выручки
определяется чистой выручкой и непогашенным остатком. -/
theorem creditor_share (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (s : Sale P) (sale : a.history.sale = some s)
    (reading : a.reading = .originalFirst) :
    ∃ d, o.distribution = some d ∧ d.toCreditor = min s.available (left o.before.balance o.rows) ∧
      d.toSurety = min (s.available - d.toCreditor) (total Row.credit o.rows) := by
  have active : a.history.sale.isSome = true := by rw [sale]; rfl
  obtain ⟨d,done,first⟩ := primary _ _ w active reading
  obtain ⟨cash,sub,senior,_⟩ := proceeds_balance _ _ w s sale d done
  have bal := (no_double_collection _ _ w).2.1
  have law := (((Family.witness_iff ..).mp w).2 .sale active).1
  change SuretyConsistency.proceedsModel.possible ((parts I P .sale).inputs a) o.distribution at law
  rw [done] at law
  have surplus : d.surplus = (proceeds a.history).available -
      ((proceeds a.history).balances.originalCreditor + (proceeds a.history).balances.surety) :=
    law.2.2.2.1
  rw [← ((Family.witness_iff ..).mp w).1.2.2.1] at surplus
  have cashEq : (proceeds a.history).available = s.available := by simp [proceeds,sale]
  rw [cashEq] at surplus
  change d.surplus = s.available - (left o.before.balance o.rows + total Row.credit o.rows) at surplus
  by_cases pos : 0 < d.toSurety
  · have zero := first pos
    exact ⟨d,done,by omega,by omega⟩
  · exact ⟨d,done,by omega,by omega⟩


end Obligations.Audit.NovationCollections

namespace Obligations.Audit.NovationCollections.Example
open Consistency Surety MultipleSureties NovationSetoff.Example

private def old := {notice.passive.target with duty := "плата"}
def pledge : Novation.Security String := ⟨"З",.pledge,old,"А",true,.whole⟩
private def second : Novation.Security String := ⟨"П2",.surety,old,"Г",true,.whole⟩
private def yes := ClaimTransfer.Statutory.Evidence.decided true (day 9)
def documents : NovationSurety.File Bool String :=
  let f := NovationSurety.Example.file 40
  {base := f.base,notices := f.notices,receipts := f.receipts,
   deed := {deed with
     securities := pledge :: second :: deed.securities,
     consents := ⟨"П2",old,notice.passive.target,"Г",day 9,yes⟩ :: deed.consents},
   prior := fun i => if i then {f.prior () with id := "П2",surety := "Г",totalPaymentLimit := some 50}
                     else f.prior (),
   hearing := fun _ => f.hearing (),demand := fun _ => {},impairment := fun _ => none}

private def result := NovationSurety.calculate documents (day 20)
private def file : NovationSurety.History Bool String := result.toOption.get (by rfl)
def sample (ps : List (Payment Bool)) (p : Priority) : Assessment (History Bool String) Priority :=
  ⟨⟨file,ps,some ⟨pledge,35⟩⟩,day 20,day 20,p⟩

theorem admissible (ps : List (Payment Bool)) (p : Priority) : domain (sample ps p) := by
  have computed : NovationSurety.calculate documents (day 20) = .ok file := by rfl
  refine ⟨((NovationSurety.calculated _ _ _).mp computed).2,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j
    · exact fun _ => rfl
    · exact fun eq => False.elim ((by decide : "П" ≠ "П2") eq)
    · exact fun eq => False.elim ((by decide : "П2" ≠ "П") eq)
    · exact fun _ => rfl
  · intro x _
    change ∃ n, NovationSurety.decision file x.payer = some (.ok n)
    cases x.payer
    · exact ⟨30,rfl⟩
    · exact ⟨50,rfl⟩
  · intro s eq
    change some (Sale.mk pledge 35) = some s at eq
    cases Option.some.inj eq
    exact ⟨.head _,rfl⟩

theorem actual (ps : List (Payment Bool)) (p : Priority) :
    ∃ o, Composition.Witness (model Bool String) (sample ps p) o :=
  joint _ (admissible ps p)

private def report (ps : List (Payment Bool)) :=
  let rs := rows (sample ps .originalFirst).history
  (paid rs false,paid rs true,total Row.fromDebtor rs,total Row.extra rs,
   left file.balance rs,rs.map (fun r => r.split.repeated))

-- Остаток 50. Оба платежа в пределах своих лимитов, по отдельности они допустимы.
example : report [⟨false,0,30⟩,⟨true,0,40⟩] = (30,20,0,20,0,[0,0]) := by rfl
example : report [⟨true,0,40⟩,⟨false,0,30⟩] = (10,40,0,20,0,[0,0]) := by rfl
-- Дробление не открывает лимит заново.
example : report [⟨false,0,20⟩,⟨false,0,20⟩] = (30,0,0,10,20,[0,0]) := by rfl
-- Из 25 излишка только 15 вызваны платежом должника.
example : report [⟨false,0,20⟩,⟨true,15,40⟩] = (20,15,15,25,0,[0,15]) := by rfl

example (o) (w : Composition.Witness (model Bool String)
    (sample [⟨false,0,10⟩,⟨true,0,20⟩] .originalFirst) o) :
    o.distribution = some ⟨20,15,0,⟨0,15⟩⟩ :=
  (((Family.witness_iff ..).mp w).2 .sale rfl).2 () () (.posted _) rfl

example (o) (w : Composition.Witness (model Bool String)
    (sample [⟨false,0,10⟩,⟨true,0,20⟩] (.agreed 25)) o) :
    o.distribution = some ⟨10,25,0,⟨10,5⟩⟩ :=
  (((Family.witness_iff ..).mp w).2 .sale rfl).2 () () (.posted _) rfl

-- Те же суммы от каждого участника. Перестановка меняет долю погашения
-- самим должником, а с ней и общий объём перешедших прав.
private def early : List (Payment Bool) := [⟨false,30,30⟩,⟨true,0,30⟩]
private def late : List (Payment Bool) := [⟨true,0,30⟩,⟨false,30,30⟩]

theorem different_surplus :
    ∃ x y, Composition.Witness (model Bool String) (sample early .originalFirst) x ∧
      Composition.Witness (model Bool String) (sample late .originalFirst) y ∧
      left x.before.balance x.rows = left y.before.balance y.rows ∧
      x.distribution = some ⟨0,20,15,⟨0,0⟩⟩ ∧ y.distribution = some ⟨0,30,5,⟨0,0⟩⟩ := by
  obtain ⟨x,wx⟩ := actual early .originalFirst
  obtain ⟨y,wy⟩ := actual late .originalFirst
  exact ⟨x,y,wx,wy,same_residual _ _ (admissible _ _) (admissible _ _) x y wx wy rfl rfl
    (by intro i; cases i <;> rfl),
    (((Family.witness_iff ..).mp wx).2 .sale rfl).2 () () (.posted _) rfl,
    (((Family.witness_iff ..).mp wy).2 .sale rfl).2 () () (.posted _) rfl⟩

end Obligations.Audit.NovationCollections.Example
