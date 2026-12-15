import Audit.BookRevokeForm
namespace Obligations.Audit.BookRevoke
open IndependentGuarantee IndependentGuarantee.Variation
open Surety (Moment)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def live (f : Form) (m : Medium) (assent : Bool) (atTime known : Surety.Moment) :=
  ((file f m assent).stateAt known).map fun s =>
    ((s.external atTime).isSome,(s.internal atTime known).isSome)

theorem ordinary (m : Medium) (assent : Bool) :
    live .original m assent ⟨13,2⟩ ⟨13,2⟩ = .ok (m == .oral || assent,true) ∧
    live .original m assent ⟨14,2⟩ ⟨14,2⟩ = .ok (m == .oral,true) ∧
    live .original m assent ⟨15,2⟩ ⟨15,2⟩ = .ok (m == .oral,m == .oral) := by
  cases m <;> cases assent <;> exact ⟨rfl,rfl,rfl⟩

theorem agreedOral :
    live .oral .oral true ⟨14,1⟩ ⟨15,2⟩ = .ok (true,true) ∧
    live .oral .oral true ⟨14,2⟩ ⟨15,2⟩ = .ok (false,true) ∧
    live .oral .oral true ⟨15,2⟩ ⟨15,2⟩ = .ok (false,false) := by
  exact ⟨rfl,rfl,rfl⟩

theorem missingChannel (m : Medium) (assent : Bool) :
    live .channel m assent ⟨15,2⟩ ⟨15,2⟩ = .ok (true,true) := by
  cases m <;> cases assent <;> rfl

end Obligations.Audit.BookRevoke
