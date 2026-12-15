import Audit.BookDepositCutsBook
namespace Obligations.Audit.BookDepositCuts
open Deposit BookLodging BookLodgeTrace SubstitutePerformance
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {v : Venue} {day n face : Nat}

variable (f : File) (q : Cash f.venue f.lodged)

theorem after (h : calculate f = some q) (k : Nat) (e : Event) (m : movement e)
    (atK : (k,e) ∈ f.events) : f.lodged ≤ k := by
  have z := ((exactLog f q h).2 k e m).mpr atK
  cases w : q.phase <;> simp [stamp,w] at z <;> omega

theorem zero (h : calculate f = some q) (pos : 0 < f.principal)
    (now : Nat) (le : f.lodged ≤ now) :
    q.credited now = 0 ↔ seen f.events now .refundDebtor = true := by
  rw [credit f q h now,amount]
  cases seen f.events now .refundDebtor <;> simp [le,Nat.ne_of_gt pos]

def first (p : Nat → Prop) (k : Nat) := p k ∧ ∀ j, j < k → ¬ p j

theorem firstExact (h : calculate f = some q) (k : Nat) (e : Event) (m : movement e) :
    first (fun j => seen f.events j e = true) k ↔ (k,e) ∈ f.events := by
  constructor
  · rintro ⟨u,p⟩
    obtain ⟨j,v,w⟩ := (visible f q h k e m).mp u
    have eq : k = j := by
      have ne : ¬ j < k := fun lt => p j lt ((visible f q h j e m).mpr ⟨j,v,Nat.le_refl _⟩)
      omega
    exact ((exactLog f q h).2 k e m).mp (eq.symm ▸ v)
  intro u
  simp only [first,uniqueDay f q h k e m u]
  exact ⟨Nat.le_refl _,fun _ lt => Nat.not_le_of_gt lt⟩

theorem findReturn (h : calculate f = some q) (pos : 0 < f.principal) (k : Nat) :
    first (fun j => f.lodged ≤ j ∧ q.credited j = 0) k ↔
    (k,Event.refundDebtor) ∈ f.events := by
  have eq (j : Nat) : (f.lodged ≤ j ∧ q.credited j = 0) ↔
      seen f.events j .refundDebtor = true := by
    constructor
    · exact fun ⟨le,z⟩ => (zero f q h pos j le).mp z
    intro y
    obtain ⟨t,v,le⟩ := (visible f q h j _ (.inr rfl)).mp y
    have a := Nat.le_trans (after f q h t _ (.inr rfl)
      (((exactLog f q h).2 t _ (.inr rfl)).mp v)) le
    exact ⟨a,(zero f q h pos j a).mpr y⟩
  rw [← firstExact f q h k _ (.inr rfl)]
  simp only [first,eq]

theorem findCollection (h : calculate f = some q) (k : Nat)
    (opening : SolidaryCreditors.External n face) (within : q.principal ≤ opening.remaining)
    (i : Fin n) :
    first (fun j => (q.groupPosition opening within j i).2.isSome = true) k ↔
    (k,Event.payCreditor) ∈ f.events := by
  rw [← firstExact f q h k _ (.inl rfl)]
  have eq (j : Nat) : (q.groupPosition opening within j i).2.isSome = true ↔
      seen f.events j .payCreditor = true := by
    rw [receipt f q h j opening within i]
    cases seen f.events j .payCreditor <;> simp
  simp only [first,eq]

end Obligations.Audit.BookDepositCuts
