import Audit.BookLedgerGap
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookSemantic BookBeneficiary BookUnified BookFill.ChargeTests

def replaceLoss (a : Input) (o : SheetFor a) (d : Int) : SheetFor a :=
  let z := a.history
  update z.part z.objected z.intact z.yes z.seq o d

theorem generate (a : Input) (ha : model.admissible a) (b : Int) (base : SheetFor a)
    (start : result a b base) (d : Int) (o : SheetFor a) :
    result a d o ↔ d ∈ solutions a.history.rows ∧ o = replaceLoss a base d := by
  have move (u : SheetFor a) (h : result a d u) : replaceLoss a base d = u :=
    transport _ _ _ _ _ _ _ _ _ _ _ _ ((posted_iff ..).mp (start.2.1 []))
      ((posted_iff ..).mp (h.2.1 []))
  constructor
  · intro h
    exact ⟨(list_exact a ha d).mpr ⟨o,h⟩,(move o h).symm⟩
  rintro ⟨m,rfl⟩
  obtain ⟨u,h⟩ := (list_exact a ha d).mp m
  rw [move u h]
  exact h

theorem enumerate105 (a : Input) (ha : model.admissible a) :
    ∃ base : SheetFor a, result a (answer a.history.rows) base ∧
      ∀ o, (∃ d, result a d o) ↔ o ∈ (solutions a.history.rows).map (replaceLoss a base) := by
  have m : answer a.history.rows ∈ solutions a.history.rows :=
    (exhaustive a ha _).mpr ⟨_,realization a (BookSemantic.valid _ ha.2.2),rfl⟩
  obtain ⟨base,h⟩ := (list_exact _ ha _).mp m
  refine ⟨base,h,fun o => ?_⟩
  rw [List.mem_map]
  exact exists_congr fun d => (generate a ha _ base h d o).trans (and_congr_right fun _ => eq_comm)

def options (r : BookCoercion.Reading) (court : Nat) (xs requested : List Point) :=
  ((BookBridge.through 30).map Int.ofNat).filter fun d => check r court d xs requested

theorem options_exact (r : BookCoercion.Reading) (court : Nat) (xs requested : List Point) (d : Int) :
    d ∈ options r court xs requested ↔
      system.admissible (sample r xs) ∧ (∀ p ∈ requested, p.reimbursed ≤ 450) ∧
      ∃ x w, Witness system (sample r xs) (x,w) ∧ w .court = court ∧
        x.delta = d ∧ extendsRows x.share requested := by
  rw [← exact105,options,List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have lim := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have cast : (d.toNat : Int) = d := Int.toNat_of_nonneg lim.1
  exact List.mem_map.mpr ⟨d.toNat,(BookBridge.mem ..).mpr (by omega),cast⟩

end Obligations.Audit.BookLedger
