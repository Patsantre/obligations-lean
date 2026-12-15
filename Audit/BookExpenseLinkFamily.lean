import Audit.BookExpenseLinkUnion
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookAuthorArchive BookCoercion BookFill.ChargeTests

variable {I : Type} (reports : I → List Point) (mode : Reading) (date : Bool)
    (court : Nat) (q : Journal → Nat → Prop) (x : Nat) (c : Causation)

def family (d : Int) (b p : Nat) :=
  atDate mode date d court q x c b p ∧ shared reports d ∧
    ∀ i, history (reports i) d

theorem family_iff (d : Int) (b p : Nat) :
    family reports mode date court q x c d b p ↔
    bounded reports ∧ together mode date d court q (rows reports) x c b p := by
  have funded (xs : List Point) : BookBridge.funded .full []
      (BookUnified.dossier xs d) contribution 0 := by
    refine ⟨?_,Nat.le_refl 420⟩
    simp [BookRecourse.explains]
  constructor
  · rintro ⟨main,sharedAll,each⟩
    have bound : bounded reports := by
      intro i a m
      obtain ⟨_,prev,f,⟨allowed,w,_⟩,_⟩ := each i
      have lim : a.reimbursed ≤ 420 := prev a m
      have y := w a (.tail _ (.tail _ m))
      have z : f 450 = 50 := w _ (.tail _ (.head _))
      have diff := allowed a.reimbursed 450
      exact ⟨lim,by omega⟩
    exact ⟨bound,main,funded _,fun a m => ((mem_rows reports a).mp m).1,
      (share_rows reports bound d).mp sharedAll⟩
  rintro ⟨bound,main,_,_,curve⟩
  have all := (share_rows reports bound d).mpr curve
  refine ⟨main,all,?_⟩
  obtain ⟨f,eq,_,ok⟩ := all
  exact fun i => ⟨funded _,fun a m => (bound i a m).1,f,ok i,eq⟩

theorem complete :
    (∃ d b p, family reports mode date court q x c d b p) ↔
    bounded reports ∧ BookUnified.validHistory (rows reports) ∧
    court = fee mode ∧ demands (record date) endDate (atDay date) (cap date) q ∧
      ∃ e, extra x c = some e := by
  have solution := BookUnified.complete mode true true true true .deathFirst (rows reports)
  constructor
  · rintro ⟨d,b,p,h⟩
    obtain ⟨bound,ok⟩ := (family_iff ..).mp h
    obtain ⟨acceptedRows,eq,req,_,e,cost,_⟩ := (exact105 ..).mp ok
    exact ⟨bound,solution.mp ⟨d,(BookUnified.decision ..).mp acceptedRows⟩,eq,req,e,cost⟩
  rintro ⟨bound,h,eq,req,e,cost⟩
  obtain ⟨d,ok⟩ := solution.mpr h
  exact ⟨d,d.toNat,burden d + e,(family_iff ..).mpr ⟨bound,
    (exact105 ..).mpr ⟨(BookUnified.decision ..).mpr ok,eq,req,rfl,e,cost,rfl⟩⟩⟩

end Obligations.Audit.BookExpenseLink
