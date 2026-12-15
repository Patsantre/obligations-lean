import Audit.BookSyncFill
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
local notation "rows₀" => fun i => BookPositive.summarize (zs i) (held i)

open IndependentGuarantee.BeneficiaryLiability (Shares)

def effects (q : BookSanctions.Case String String) (v : Option Nat) (r : BookSanctions.Result) :=
  BookFill.accepted q v r ∧ (∀ t, BookSanctions.law q t r) ∧
    ∀ other, BookFill.accepted q v other → other = r

theorem recompute (q : BookSanctions.Case String String) (v : Option Nat)
    (ok : BookSanctions.valid q) :
    (∃ r, effects q v r) ↔ BookSanctions.allowed q v := by
  rw [← BookSanctions.extend q ok v]
  constructor
  · rintro ⟨r,h,_⟩
    exact ⟨r,h⟩
  rintro ⟨r,w,eq⟩
  exact ⟨r,⟨w,eq⟩,((BookSanctions.witness_iff ..).mp w).2,
    fun _ h => BookSanctions.unique q h.1 w (h.2.trans eq.symm)⟩

theorem original_effects (o : SheetFor a) (ok : BookLedger.result a d o) :
    effects (BookSanctionTests.ctx BookSanctionTests.policy) (awards o true) (resultAt o) := by
  have h := BookLedger.firstRows _ _ _ _ _ _ _ _ _ ((posted_iff ..).mp (ok.2.1 []))
  have agreed := h.2.2.2.2.2.1
  rw [h.2.2.2.1]
  exact ⟨agreed,((BookSanctions.witness_iff ..).mp agreed.1).2,
    fun _ v => BookSanctions.unique _ v.1 agreed.1 (v.2.trans agreed.2.symm)⟩

def full :=
  ∃ (o : SheetFor a) (k : Desk.Register) (index : K → Option (AssignedSetoff.Result String)) (ps : I → Packet String B)
      (xs : I → FinalAnswers String) (c : Option I → Option Nat) (b : Option I → Shares),
    let rows := extend (readSheet a o) (fun i => row (ps i) (held i))
    BookLedger.result a d o ∧ faithful zs keys index ∧ exactRegister rows k ∧
    resolved rows c b ∧ c none = awards o true ∧ bankAt o = BookBankGap.sheet (b none) (0,0) ∧
    effects (BookSanctionTests.ctx BookSanctionTests.policy) (c none) (resultAt o) ∧
    ∀ i, validForm (ps i) (zs i) ∧ (∃ y, solves (ps i).fin (docs i) (ps i).terms y) ∧
      BookPositive.fits zs docs a o i (xs i) ∧
      (∃ r, effects (ps i).q (c (some i)) r) ∧
      BookBankGap.possible (Origin.bankData (ps i).bank) (ps i).difference sarbash
        (report (ps i) (b (some i)))

theorem complete105 : solution zs held keys docs a d ↔ full zs held keys docs a d := by
  constructor
  · rintro ⟨o,k,index,res,faith,ps,xs,reg,all⟩
    obtain ⟨c,b,r⟩ := complete_rows _ _ reg (by
      intro j
      cases j with
      | none => exact sheet_legal _ _ _ res
      | some i => exact packet_legal _ _ (all i).1.2.2)
    have base := r.1 none
    refine ⟨o,k,index,ps,xs,c,b,res,faith,reg,r,base.2.2.1 _ rfl,
      fill_sheet _ _ _ res _ base.2.1 base.2.2.2,?_,?_⟩
    · have e : c none = awards o true := base.2.2.1 _ rfl
      rw [e]
      exact original_effects _ _ _ res
    intro i
    have h := r.1 (some i)
    have valid := ((usable_exact _).mp (all i).1.2.2).2.1.1
    have out := fill_packet _ (held i) (all i).1.2.2 _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨(all i).1,(all i).2.1,(all i).2.2,(recompute _ _ valid).mpr out.1,out.2⟩
  rintro ⟨o,k,index,ps,xs,_,_,res,faith,reg,_,_,_,_,all⟩
  exact ⟨o,k,index,res,faith,ps,xs,reg,fun i => ⟨(all i).1,(all i).2.1,(all i).2.2.1⟩⟩

theorem check105 [DecidableEq K] (ha : BookSemantic.model.admissible a)
    (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held keys docs a d ids = true ↔ full zs held keys docs a d :=
  (check_exact _ _ _ _ _ _ ha ids cover).trans (complete105 ..)

theorem full_infinite (d : Int) :
    full (form actual) (Examples.locked false) version attached history d ↔ d = 17 :=
  (complete105 ..).symm.trans (selection d)

def offsetBalance (h : OffsetDamagesConsistency.History String String) : Nat × Nat :=
  let p := Damages.sumCredits h.penalties .paidPenalty
  let d := Damages.sumCredits h.damages .paidDamages
  let extra := h.loss.net - h.sanction
  (h.sanction-p-(d-extra),extra-d-(p-h.sanction))

theorem amounts (q : BookSanctions.Case String String) (n : Nat) (r : BookSanctions.Result)
    (h : effects q (some n) r) : r.offsetOnly =
      some (offsetBalance (BookSanctions.offset q n).history) ∧
      r.combined = some (BookSanctions.settled q n) := by
  have x := h.2.1 .offset
  have y := h.2.1 .combined
  simp only [BookSanctions.law,h.1.2] at x y
  obtain ⟨pair,e,w⟩ := x
  exact ⟨e.trans (congrArg some w.1.1),y.1⟩

open BookSanctionTests (ctx pending)
theorem changed :
    ∃ x y, effects (ctx pending) (some 15) x ∧ effects (ctx pending) (some 16) y ∧
      x.offsetOnly = some (15,5) ∧ y.offsetOnly = some (16,4) ∧
      x.combined = some ⟨4,15,1⟩ ∧ y.combined = some ⟨4,16,0⟩ := by
  have make (n : Nat) (ok : 12 ≤ n ∧ n ≤ 39) :=
    (recompute (ctx pending) (some n) BookSanctionTests.before).mpr
      ((BookSanctions.unfiled _ BookSanctionTests.before rfl _).mpr ok)
  obtain ⟨x,l⟩ := make 15 (by decide)
  obtain ⟨y,r⟩ := make 16 (by decide)
  obtain ⟨p,q⟩ := amounts _ _ _ l
  obtain ⟨s,t⟩ := amounts _ _ _ r
  exact ⟨x,y,l,r,p,s,q,t⟩

end Obligations.Audit.BookSync
