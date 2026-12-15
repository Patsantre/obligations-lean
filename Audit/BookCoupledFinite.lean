import Audit.BookCoupledScan
namespace Obligations.Audit.BookCoupled
open BookFill
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I : Type} (connect : I → I → Bool) (domain : I → List Nat)

variable {H : Type} (link : H → H → Prop) (ok : H → Nat → Prop)
  (encode : H → I) (exampleOf : I → H)

theorem representative (ids : List I) (all : ∀ i, i ∈ ids)
    (cover : ∀ i n, ok (exampleOf i) n → n ∈ domain i)
    (enough : ∀ x n, n ∈ domain (encode x) → ok x n)
    (lift : ∀ i j, connect i j = true → Joined link (exampleOf i) (exampleOf j))
    (down : ∀ x y, link x y → Joined (fun i j => connect i j = true) (encode x) (encode y)) :
    scan connect domain ids = true ↔ simultaneous link ok := by
  rw [scan_exact _ _ _ all]
  constructor
  · rintro ⟨n,h,g⟩
    exact ⟨fun x => n (encode x),fun x => enough _ _ (h _),
      fun x y a => joined_equal _ _ g (down x y a)⟩
  rintro ⟨n,h,g⟩
  exact ⟨fun i => n (exampleOf i),fun i => cover _ _ (h _),
    fun i j a => joined_equal _ _ g (lift i j a)⟩

end Obligations.Audit.BookCoupled
