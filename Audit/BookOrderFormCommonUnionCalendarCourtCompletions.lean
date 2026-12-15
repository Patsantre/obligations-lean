import Audit.BookOrderFormCommonUnionCalendarCourtSketch
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered

variable {X Y : Type}
def aligned (rel : X → Y → Prop) : List X → List Y → Prop
  | [], [] => True
  | a :: xs, b :: ys => rel a b ∧ aligned rel xs ys
  | _, _ => False

def expandAll (choicesFor : X → List Y) : List X → List (List Y)
  | [] => [[]]
  | a :: xs =>
    let tail := expandAll choicesFor xs
    (choicesFor a).bind fun b => tail.map (b :: ·)

theorem expands (choicesFor : X → List Y) (rel : X → Y → Prop) (extra : Y → Prop)
    (law : ∀ a b, b ∈ choicesFor a ↔ rel a b ∧ extra b) (xs : List X) (ys : List Y) :
    ys ∈ expandAll choicesFor xs ↔ aligned rel xs ys ∧ ∀ y ∈ ys, extra y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [expandAll,aligned]
  | cons a xs ih =>
    cases ys with
    | nil => simp [expandAll,Composition.member_bind,aligned]
    | cons b ys =>
      simp only [expandAll,Composition.member_bind,law,List.mem_map,List.cons.injEq,aligned]
      constructor
      · rintro ⟨_,⟨h,q⟩,_,m,rfl,rfl⟩
        obtain ⟨rest,w⟩ := (ih _).mp m
        refine ⟨⟨h,rest⟩,?_⟩
        intro y n
        rcases List.mem_cons.mp n with rfl|e
        · exact q
        exact w _ e
      rintro ⟨⟨h,rest⟩,ok⟩
      exact ⟨b,⟨h,ok _ (.head _)⟩,ys,(ih _).mpr ⟨rest,fun _ m => ok _ (.tail _ m)⟩,rfl,rfl⟩

abbrev Marked (P : Type) := Sketch P × List Subsidiary.Portion

def fill (face : DebtId → Nat) (m : Marked P) : List (Voucher P) :=
  let n := (domain face m.1.key.1).covered m.2
  if m.1.credit.getD n = n then
    (bits m.1.early).map fun b => ⟨completeRow m.1 b n,m.2⟩
  else []

def compatible (m : Marked P) (v : Voucher P) := agrees m.1 v.ref ∧ v.spans = m.2
def credited (face : DebtId → Nat) (v : Voucher P) :=
  (domain face v.ref.key.1).covered v.spans = v.ref.credit

theorem fill_exact (face : DebtId → Nat) (m : Marked P) (v : Voucher P) :
    v ∈ fill face m ↔ compatible m v ∧ credited face v := by
  let n := (domain face m.1.key.1).covered m.2
  have known : m.1.credit.getD n = n ↔ ∀ k, m.1.credit = some k → n = k := by
    cases m.1.credit <;> simp [Option.getD,eq_comm]
  unfold fill
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i eq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,(bits_exact ..).mp hb,known.mp eq⟩,rfl⟩,rfl⟩
    contradiction
  rintro ⟨⟨⟨key,time,pay,gross,scope,a,b⟩,spans⟩,ok⟩
  unfold credited at ok
  rw [key,spans] at ok
  have eq := known.mpr (fun k h => ok.trans (b k h))
  rw [if_pos eq]
  refine List.mem_map.mpr ⟨_,(bits_exact ..).mpr a,?_⟩
  rw [ok,← spans]
  rcases v with ⟨⟨_,_,_,_,_,_,_⟩,_⟩
  dsimp only at key time pay gross scope
  simp only [completeRow,key,time,pay,gross,scope]

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
