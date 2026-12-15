import Audit.BookDirectionLogChoice
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (mode : Reading)
    (prior : List (Posting K)) (a : Instruction K)

def room (t : Moment) (k : K) :=
  (match mode with
    | .current => spare ls cs k t
    | .reserve => cap ls cs t k) - used prior t k

def before : Amounts :=
  ⟨room ls cs mode prior a.row.atTime a.left,room ls cs mode prior a.row.atTime a.right⟩

def valid :=
  a.left ≠ a.right ∧ BookRevisit.supported ls a.left ∧ BookRevisit.supported ls a.right

instance : Decidable (valid ls a) := by unfold valid BookRevisit.supported; infer_instance

def post (x : Amounts) : Posting K :=
  ⟨a.row,fun k => BookPayers.point a.left x.first k + BookPayers.point a.right x.second k⟩

def candidate (p : Posting K) :=
  valid ls a ∧ ∃ x, applies a.facts (before ls cs mode prior a) a.row.amount x ∧ post a x = p

def next : Except Gap (Posting K) :=
  if valid ls a then
    (divide a.facts (before ls cs mode prior a) a.row.amount).map (post a)
  else .error .pair

theorem next_iff (p : Posting K) : next ls cs mode prior a = .ok p ↔
    candidate ls cs mode prior a p := by
  simp only [next,candidate,←divide_iff]
  split
  · rename_i h
    cases divide a.facts (before ls cs mode prior a) a.row.amount <;> simp [h,Except.map]
  rename_i h
  simp [h]

theorem amounts (p : Posting K) (h : candidate ls cs mode prior a p) :
    p.row = a.row ∧ sum p.share (ids ls cs) = a.row.amount ∧
      ∀ k, k ∉ ids ls cs → p.share k = 0 := by
  obtain ⟨⟨_,l,r⟩,x,⟨o,_,law⟩,rfl⟩ := h
  refine ⟨rfl,?_,?_⟩
  · have single (k : K) (m : BookRevisit.supported ls k) (n : Nat) :
        sum (BookPayers.point k n) (ids ls cs) = n := by
      rw [CapitalReview.spike (ids ls cs) (nodup _) k (BookRevisit.present _ _ _ m)
        (BookPayers.point k n) (fun j e => if_neg (Ne.symm e))]
      simp [BookPayers.point]
    simp only [post,add,single _ l,single _ r]
    exact law.2.2.1
  intro k miss
  have nl : k ≠ a.left := fun e => miss (e.symm ▸ BookRevisit.present ls cs _ l)
  have nr : k ≠ a.right := fun e => miss (e.symm ▸ BookRevisit.present ls cs _ r)
  simp [post,BookPayers.point,nl,nr]

end Obligations.Audit.BookDirectionLog
