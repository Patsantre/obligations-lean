import Audit.BookCurveRange
namespace Obligations.Audit.BookCurve
open BookUnified BookBeneficiary BookSemantic Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Error where
  | history
  | amount
  deriving DecidableEq

def query (xs : List Point) (n : Nat) : Except Error (Nat × Nat) :=
  if chronological ⟨0,0⟩ xs then
    match lookup xs n with
    | none => .error .amount
    | some p => .ok p
  else .error .history

theorem answer_exact (r : BookCoercion.Reading) (xs : List Point) (n b : Nat) :
    (∃ p, query xs n = .ok p ∧ p.1 ≤ b ∧ b ≤ p.2) ↔
      model.admissible (sample r xs) ∧ n ≤ 450 ∧
        ∃ x, realizes (sample r xs) x ∧ x.share n = b := by
  have adm : model.admissible (sample r xs) ↔ chronological ⟨0,0⟩ xs = true := by
    simp [model,sample,chronology]
  by_cases h : chronological ⟨0,0⟩ xs = true
  · rw [and_iff_right (adm.mpr h),← lookup_exact _ (adm.mpr h)]
    simp only [query,h,if_true,sample]
    cases lookup xs n <;> simp
  · simp [query,h,adm]

def together (xs requested : List Point) : Bool :=
  let ps := anchors 450 50 xs ++ requested
  chronological ⟨0,0⟩ xs &&
    requested.all (fun p => decide (p.reimbursed ≤ 450)) &&
    ps.all (fun p => ps.all fun q =>
      decide (p.attributable ≤ q.attributable + (p.reimbursed - q.reimbursed)))

theorem together_exact (r : BookCoercion.Reading) (xs requested : List Point) :
    together xs requested = true ↔
      model.admissible (sample r xs) ∧ (∀ p ∈ requested, p.reimbursed ≤ 450) ∧
        ∃ x, realizes (sample r xs) x ∧ extendsRows x.share requested := by
  have adm : model.admissible (sample r xs) ↔ chronological ⟨0,0⟩ xs = true := by
    simp [model,sample,chronology]
  simp only [together,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,adm,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change compatible (anchors 450 50 xs ++ requested) ↔ _
  rw [← curve_iff]
  constructor
  · rintro ⟨f,h,rows⟩
    exact ⟨allocate f,extend _ f h (fun p m => rows p ((ChoiceLossBook.mem_append ..).mpr (.inl m))),
      fun p m => rows p ((ChoiceLossBook.mem_append ..).mpr (.inr m))⟩
  rintro ⟨x,h,more⟩
  obtain ⟨al,rows,_⟩ := recover _ _ h
  refine ⟨x.share,al,?_⟩
  intro p m
  exact ((ChoiceLossBook.mem_append ..).mp m).elim (rows p) (more p)

end Obligations.Audit.BookCurve
