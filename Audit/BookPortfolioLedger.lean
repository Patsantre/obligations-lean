import Audit.BookPortfolio
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "A" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 1500000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
local notation "M" => registry R (BookColumns.plan R W) (domain (histories cut day) r)
local notation "Z" => RegistryIdentity.Result R F

def atBalance (n : Nat) (k : Key) := (record p a b other n k).getD 0

theorem balance_box (l u : Nat) (t : Ledger) :
    (∃ n, (l ≤ n ∧ n ≤ u) ∧ t = record p a b other n) ↔
      ∀ k, ∃ n, t k = some n ∧ atBalance p a b other l k ≤ n ∧ n ≤ atBalance p a b other u k := by
  constructor
  · rintro ⟨n,h,rfl⟩ k
    cases k <;> first | exact ⟨_,rfl,Nat.le_refl _,Nat.le_refl _⟩ | exact ⟨n,rfl,h⟩
  intro all
  obtain ⟨n,eq,bounds⟩ := all .surviving
  refine ⟨n,bounds,?_⟩
  funext k
  obtain ⟨m,hit,low,high⟩ := all k
  cases k <;> first | exact eq | exact hit.trans (congrArg some (Nat.le_antisymm high low))

theorem ledger_projection (ord : b ≤ a) (fixed : staticRows s) (good : G)
    (xs : Lawsuits Id Party) (t : Ledger) :
    (∃ y : Z, Witness M ((A) xs) y ∧ read y.1 = t) ↔
      ∀ k, ∃ n, t k = some n ∧
        atBalance p a b other (lo amount (summaryOf out cut day xs)) k ≤ n ∧
        n ≤ atBalance p a b other (hi amount (summaryOf out cut day xs)) k := by
  rw [← balance_box]
  constructor
  · rintro ⟨y,w,rfl⟩
    have commonY := RegistryIdentity.extract R F _ _ y w
    have ok := (BookColumns.joint R W (stamp cut day xs) r y.1).mp commonY
    have core := ((whole_exact p out a b other cut day amount D xs r y.1).mp ok).1
    obtain ⟨_,n,wn,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
    exact ⟨n,(range ..).mp wn,eq⟩
  rintro ⟨n,bounds,et⟩
  obtain ⟨o,_,extend⟩ := shared_sheet p out a b other cut day amount terms r s ord fixed good
  have ok := extend xs n bounds
  obtain ⟨locals,h⟩ := (RegistryIdentity.exact R F (domain (histories cut day) r) ((A) xs) _).mpr ok
  have accept := (BookColumns.joint R W (stamp cut day xs) r _).mp ok
  have core := ((whole_exact p out a b other cut day amount D xs r _).mp accept).1
  obtain ⟨_,m,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
  have e : n = m := Option.some.inj (congrFun eq .surviving)
  subst m
  exact ⟨(setSurviving o n,locals),h,eq.trans et.symm⟩

def sectionPlan (ord : b ≤ a) (fixed : staticRows s) (good : G) :
    SectionPlan (Lawsuits Id Party) r where
  Rule := _
  Claim := _
  Result := Z
  model := M
  view := A
  reading := fun _ => rfl
  valid := fun _ => ⟨rfl,rfl⟩
  ledger := fun y => read y.1
  low := fun xs => atBalance p a b other (lo amount (summaryOf out cut day xs))
  high := fun xs => atBalance p a b other (hi amount (summaryOf out cut day xs))
  projection := ledger_projection p out a b other cut day amount terms r s ord fixed good

end Obligations.Audit.BookFill
