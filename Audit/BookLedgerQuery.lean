import Audit.BookLedgerJoint
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookSemantic BookBeneficiary

def check (r : BookCoercion.Reading) (court : Nat) (d : Int) (xs requested : List Point) :=
  decide (0 ≤ d ∧ d ≤ 30) && BookReadingCase.run r court xs (⟨420,(50-d).toNat⟩ :: requested)

theorem exact105 (r : BookCoercion.Reading) (court : Nat) (d : Int) (xs requested : List Point) :
    check r court d xs requested = true ↔
      system.admissible (sample r xs) ∧ (∀ p ∈ requested, p.reimbursed ≤ 450) ∧
      ∃ x w, Witness system (sample r xs) (x,w) ∧ w .court = court ∧
        x.delta = d ∧ extendsRows x.share requested := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,BookReadingCase.exact105]
  constructor
  · rintro ⟨⟨lo,hi⟩,ha,t,x,w,hw,v,rows⟩
    obtain ⟨h,e⟩ := BookReadingCase.project _ _ _ hw
    obtain ⟨u,hu⟩ := realize _ _ h
    have split : x.delta + (x.share 420 : Int) = 50 := h.2 .split _ _ ⟨rfl,rfl⟩
    have one : x.share 420 = (50-d).toNat := rows _ (.head _)
    have cast := Int.toNat_of_nonneg (show 0 ≤ 50-d by omega)
    exact ⟨ha,fun p m => t p (.tail _ m),x,u,hu,(recover _ _ _ hu).2.1.trans (e.symm.trans v),
      by omega,fun p m => rows p (.tail _ m)⟩
  rintro ⟨ha,t,x,w,hw,v,rfl,rows⟩
  obtain ⟨h,_,_⟩ := recover _ _ _ hw
  have bounds := (BookCoercion.verified_exact ..).mp h.1.1
  refine ⟨bounds,ha,?_,x,w,⟨hw.1.1,hw.2⟩,v,?_⟩
  · intro p m
    rcases List.mem_cons.mp m with rfl|b
    · exact show 420 ≤ 450 by decide
    exact t p b
  intro p m
  rcases List.mem_cons.mp m with rfl|b
  · have split : x.delta + (x.share 420 : Int) = 50 := h.2 .split _ _ ⟨rfl,rfl⟩
    change x.share 420 = (50-x.delta).toNat
    rw [show 50 - x.delta = (x.share 420 : Int) by omega]
    simp
  exact rows p b

theorem inhabited (r : BookCoercion.Reading) :
    ∃ a, a.reading = r ∧ system.admissible a ∧ ∃ o, Witness system a o :=
  ⟨sample r [BookUnified.firstRecord],rfl,BookSemantic.nonempty r,
    joint105 _ (BookSemantic.nonempty r)⟩

end Obligations.Audit.BookLedger
