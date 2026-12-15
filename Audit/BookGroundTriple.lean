import Audit.BookGroundCompute
namespace Obligations.Audit.BookGround
open Consistency Composition BookReadings BookChronology BookFill BookFill.ChargeTests
open BookSanctionTests BookFill.Identity BookCoherence BookSuretyPayment
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false
local notation "Large" => instanceAtDate n hn true

abbrev ListOfClaims := Lawsuits String String
def ignored := {suit with route := Surety.FilingRoute.informalDemand}
def one : ListOfClaims := [suit]
def two : ListOfClaims := [suit,ignored]
def three : ListOfClaims := [suit,ignored,ignored]
def tests (a b c : Bool) (xs : ListOfClaims) (v : Nat) :=
  (a = true → xs = one → v = 400 ∨ v = 450) ∧
  (b = true → xs = two → v = 450 ∨ v = 500) ∧
  (c = true → xs = three → v = 400 ∨ v = 500)

def trial (a b c : Bool) := feasible Small (byDocket Small) (tests a b c)

theorem tied (m : ListOfClaims → Nat) (ok : printed Small (byDocket Small) m) :
    m one = m two ∧ m one = m three := by
  have g := ((printed_exact ..).mp ok).2
  exact ⟨g _ _ (.inr rfl),g _ _ (.inr rfl)⟩

theorem realize (v : Nat) (lo : 400 ≤ v) (hi : v ≤ 500) :
    ∃ m, printed Small (byDocket Small) m ∧ m one = v ∧ m two = v ∧ m three = v := by
  obtain ⟨w,h,e⟩ := (choices105 n hn v).1.mpr ⟨lo,hi⟩
  obtain ⟨m,s,hit⟩ := read Small _ w h
  have g := (printed_exact ..).mpr s
  have eq : m one = v := Option.some.inj (Option.some.inj ((hit one).symm.trans e))
  have a := tied n hn m g
  exact ⟨m,g,eq,a.1.symm.trans eq,a.2.symm.trans eq⟩

theorem pairs :
    trial n hn true true false ∧ trial n hn true false true ∧ trial n hn false true true := by
  obtain ⟨m,g,u,v,_⟩ := realize n hn 450 (by decide) (by decide)
  obtain ⟨s,t,a,_,c⟩ := realize n hn 400 (by decide) (by decide)
  obtain ⟨x,y,_,j,k⟩ := realize n hn 500 (by decide) (by decide)
  refine ⟨⟨m,g,?_⟩,⟨s,t,?_⟩,⟨x,y,?_⟩⟩
  · intro l
    exact ⟨fun _ h => .inr (h.symm ▸ u),fun _ h => .inl (h.symm ▸ v),by simp⟩
  · intro l
    exact ⟨fun _ h => .inl (h.symm ▸ a),by simp,fun _ h => .inl (h.symm ▸ c)⟩
  intro l
  exact ⟨by simp,fun _ h => .inr (h.symm ▸ j),fun _ h => .inr (h.symm ▸ k)⟩

theorem conflict : ¬ trial n hn true true true := by
  rintro ⟨m,h,g⟩
  obtain ⟨a,b⟩ := tied n hn m h
  have x := (g one).1 rfl rfl
  have y := (g two).2.1 rfl rfl
  have z := (g three).2.2 rfl rfl
  omega
end Obligations.Audit.BookGround
