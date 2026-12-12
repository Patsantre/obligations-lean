import Audit.LossRanges

namespace Obligations.Audit.LossReconciliation
open Consistency Composition LossRanges LossBalances LossPayments BalanceHistory
open IndependentGuarantee.BeneficiaryLiability SettlementPaths LossRegistry
open Surety (Moment)

structure Entry where
  payee : Payee
  date : Moment
  field : Field
  amount : Nat

def inside (d : Range) (n : Nat) := d.lower ≤ n ∧ n ≤ d.upper

def narrow (d : Range) (p : Nat) (f : Field) (n : Nat) : Range :=
  let pin := fun m => Range.mk (max d.lower m) (min d.upper m)
  let empty := Range.mk 1 0
  match f with
  | .opening => pin n
  | .credited =>
    if n > p then empty else if n = p then ⟨max d.lower p,d.upper⟩ else pin n
  | .closing => if n = 0 then ⟨d.lower,min d.upper p⟩ else pin (n+p)
  | .excess =>
    if n > p then empty else if n = 0 then ⟨max d.lower p,d.upper⟩ else pin (p-n)

theorem narrow_iff (d : Range) (p : Nat) (f : Field) (n m : Nat) :
    inside (narrow d p f n) m ↔ inside d m ∧ result m p f = some n := by
  cases f <;> simp only [inside,narrow,result,Option.some.injEq] <;>
    (repeat' split) <;> (try dsimp only) <;> omega

variable (old : List SettlementSeries.Receipt) (xs : File Payee)
  (a : Assessment Facts Unit) (rs : List Entry)

def limits (r : Payee) : List Entry → Range
  | [] => bounds a.history r
  | e :: tail =>
    let d := limits r tail
    if e.payee = r then narrow d (cash xs r e.date) e.field e.amount else d

theorem limits_iff (r : Payee) (n : Nat) :
    inside (limits xs a r rs) n ↔ inside (bounds a.history r) n ∧
      ∀ e ∈ rs, e.payee = r → result n (cash xs r e.date) e.field = some e.amount := by
  induction rs with
  | nil => simp [limits]
  | cons e tail ih =>
    by_cases h : e.payee = r
    · simp [limits,h,narrow_iff,ih,List.forall_mem_cons,and_assoc,and_comm,and_left_comm]
    · simp [limits,h,ih,List.forall_mem_cons]

def fits (x : Shares) :=
  x.total = a.history.loss ∧ ∀ r, inside (limits xs a r rs) (part r x)

def accepts (x : Shares) :=
  GuaranteeLossConsistency.model.possible a x ∧
    ∀ e ∈ rs, result (part e.payee x) (cash xs e.payee e.date) e.field = some e.amount

theorem fits_iff (ok : GuaranteeLossConsistency.model.admissible a) (x : Shares) :
    fits xs a rs x ↔ accepts xs a rs x := by
  constructor
  · rintro ⟨total,h⟩
    have facts (r) := (limits_iff xs a rs r (part r x)).mp (h r)
    have each (r) := (attainable a r ok _).mpr (facts r).1
    obtain ⟨b,hb,eb⟩ := each .bank
    obtain ⟨d,hd,ed⟩ := each .principal
    obtain ⟨s,hs,es⟩ := each .surety
    change b.bank = x.bank at eb
    change d.principal = x.principal at ed
    change s.surety = x.surety at es
    refine ⟨⟨⟨total,eb ▸ hb.1.2.1,ed ▸ hd.1.2.2.1,es ▸ hs.1.2.2.2⟩,?_⟩,
      fun e m => (facts e.payee).2 e m rfl⟩
    intro v known
    have e1 := (congrArg Shares.bank (hb.2 v known)).trans eb
    have e2 := (congrArg Shares.principal (hd.2 v known)).trans ed
    have e3 := (congrArg Shares.surety (hs.2 v known)).trans es
    cases v; cases x
    simp_all only [Shares.mk.injEq,and_self]
  · rintro ⟨h,all⟩
    refine ⟨h.1.1,fun r => (limits_iff ..).mpr ⟨(attainable a r ok _).mp ⟨x,h,rfl⟩,?_⟩⟩
    rintro e m rfl
    exact all e m

abbrev feasible (b d s : Range) (loss : Nat) :=
  b.lower ≤ b.upper ∧ d.lower ≤ d.upper ∧ s.lower ≤ s.upper ∧
  b.lower+d.lower+s.lower ≤ loss ∧ loss ≤ b.upper+d.upper+s.upper

def choose (b d s : Range) (loss : Nat) : Shares :=
  let u := min b.upper (loss-d.lower-s.lower)
  let v := min d.upper (loss-u-s.lower)
  ⟨u,v,loss-u-v⟩

theorem choose_iff (b d s : Range) (loss : Nat) :
    feasible b d s loss ↔
      let x := choose b d s loss
      x.total = loss ∧ inside b x.bank ∧ inside d x.principal ∧ inside s x.surety := by
  simp only [feasible,choose,inside,Shares.total]
  omega

def test :=
  let d := fun r => limits xs a r rs
  decide (feasible (d .bank) (d .principal) (d .surety) a.history.loss)

def candidate := choose (limits xs a .bank rs) (limits xs a .principal rs)
  (limits xs a .surety rs) a.history.loss

theorem candidate_iff : test xs a rs = true ↔ fits xs a rs (candidate xs a rs) := by
  simp only [test,decide_eq_true_eq,choose_iff,candidate,fits]
  constructor
  · rintro ⟨h,b,d,s⟩
    exact ⟨h,by intro r; cases r; exact b; exact d; exact s⟩
  · rintro ⟨h,g⟩
    exact ⟨h,g .bank,g .principal,g .surety⟩

theorem complete (x : Shares) (h : fits xs a rs x) : test xs a rs = true := by
  have b := h.2 .bank
  have d := h.2 .principal
  have s := h.2 .surety
  have total := h.1
  simp only [inside,part,portion,Option.getD,Shares.total] at b d s total
  simp only [test,decide_eq_true_eq,feasible]
  omega

def check :=
  SettlementReview.eligible (.loss a.history) (SharedBalances.clock a) &&
  DocumentArchive.check old xs a.cut &&
  rs.all (fun e => !(a.cut.before e.date)) && test xs a rs

def realizes (x : Shares) :=
  ∃ ys right, Witness (LossPayments.linked old xs) a ((x,ys),right) ∧
    ∀ e ∈ rs, ys e.payee e.date e.field = some e.amount

theorem inputs :
    (SettlementReview.eligible (.loss a.history) (SharedBalances.clock a) &&
      DocumentArchive.check old xs a.cut) = true ↔ (LossPayments.linked old xs).admissible a := by
  rw [Bool.and_eq_true,SettlementReview.eligible_iff,DocumentArchive.check_iff,sameDomain]
  exact ⟨fun ⟨⟨c,h⟩,v⟩ => ⟨h,c,v⟩,fun ⟨h,c,v⟩ => ⟨⟨c,h⟩,v⟩⟩

theorem realizes_iff (x : Shares) :
    (LossPayments.linked old xs).admissible a ∧ realizes old xs a rs x ↔
      ((LossPayments.linked old xs).admissible a ∧
        ∀ e ∈ rs, (!a.cut.before e.date) = true) ∧ fits xs a rs x := by
  apply Iff.symm
  constructor
  · rintro ⟨⟨ok,past⟩,f⟩
    obtain ⟨g,h⟩ := (fits_iff xs a rs ok.1.1 _).mp f
    obtain ⟨ys,l⟩ := (LossBalances.exact old xs a ok.1 _).mpr g
    obtain ⟨right,w⟩ := preserve old xs a ok.1 _ ys l
    refine ⟨ok,ys,right,w,?_⟩
    intro e m
    have le : a.cut.before e.date = false := by simpa using past e m
    exact (read a _ old xs _ _ _ w le).trans (h e m)
  · rintro ⟨ok,ys,right,w,h⟩
    have past (e) (m : e ∈ rs) : a.cut.before e.date = false := by
      cases eq : a.cut.before e.date with
      | false => rfl
      | true =>
        have row : ys = SharedBalances.rows xs portion x a := w.1.1.2.1
        have impossible := h e m
        simp [row,SharedBalances.rows,eq,SettlementReview.openLedger] at impossible
    exact ⟨⟨ok,fun e m => by simp [past e m]⟩,(fits_iff xs a rs ok.1.1 _).mpr
      ⟨w.1.1.1,fun e m => (read a _ old xs _ _ _ w (past e m)).symm.trans (h e m)⟩⟩

theorem solve :
    check old xs a rs = true ↔ (LossPayments.linked old xs).admissible a ∧
      realizes old xs a rs (candidate xs a rs) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,inputs,List.all_eq_true,candidate_iff]
  exact (realizes_iff ..).symm

theorem check_iff :
    check old xs a rs = true ↔ (LossPayments.linked old xs).admissible a ∧
      ∃ x, realizes old xs a rs x := by
  constructor
  · intro h
    obtain ⟨ok,w⟩ := (solve ..).mp h
    exact ⟨ok,_,w⟩
  · rintro ⟨ok,x,w⟩
    obtain ⟨h,f⟩ := (realizes_iff ..).mp ⟨ok,w⟩
    rw [check,Bool.and_eq_true,Bool.and_eq_true,inputs,List.all_eq_true]
    exact ⟨h,complete xs a rs x f⟩

open LossBalanceTests (book caseAt)

def credit : Entry := ⟨.bank,⟨8,0⟩,.credited,4⟩
def excess : Entry := ⟨.bank,⟨7,0⟩,.excess,5⟩
def left (r : Payee) (n : Nat) : Entry := ⟨r,⟨6,0⟩,.closing,n⟩

theorem examples :
    check [] book (caseAt none) [credit] = true ∧
    check [] book (caseAt none) [excess] = true ∧
    check [] book (caseAt none) [credit,excess] = false ∧
    check [] book (caseAt none) [credit,{excess with amount := 1},left .principal 2] = true ∧
    candidate book (caseAt none) [credit,{excess with amount := 1},left .principal 2] = ⟨4,2,0⟩ ∧
    check [] book (caseAt none) [left .bank 3,left .principal 3,left .surety 3] = false ∧
    check [] book (caseAt none) [{credit with date := ⟨9,0⟩}] = false ∧
    check [] book (caseAt (some ⟨3,3,0⟩)) [credit] = false ∧
    check [] book (caseAt (some ⟨3,3,3⟩)) [] = false ∧
    check [] (⟨⟨⟨8,0⟩,.bank⟩,1,7⟩ :: book) (caseAt none) [] = false := by decide

end Obligations.Audit.LossReconciliation
