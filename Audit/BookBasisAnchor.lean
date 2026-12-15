import Audit.BookJointFieldsTests
namespace Obligations.Audit.BookBasis
open BookFill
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
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 1500000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)

def atFile (xs : Lawsuits Id Party) :=
  validAt R P (stamp cut day xs) r ∧ ∃ o, common R F ((AtD) xs) o

theorem anchor105 (ord : b ≤ a) (fixed : staticRows s) (xs : Lawsuits Id Party) :
    G ↔ atFile p out a b other cut day amount terms r s xs := by
  rw [BookColumns.compatible]
  constructor
  · intro yes
    obtain ⟨good,o,h⟩ := yes (stamp cut day xs) rfl
    exact ⟨good,o,(BookColumns.joint ..).mpr h⟩
  rintro ⟨readyAt,o,h⟩ u hu
  rw [show u = stamp cut day u.history from hu]
  have valid := (ready_iff p out a b other cut day amount terms xs r s).mp
    ((valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mp readyAt)
  have acc := (BookColumns.joint R W (stamp cut day xs) r o).mp h
  obtain ⟨core,extra⟩ := (whole_exact p out a b other cut day amount D xs r o).mp acc
  obtain ⟨matched,_,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
  have fit := (fits_iff p out a b other cut day amount terms xs r s o).mp extra
  let ys := u.history
  let n := lo amount (summaryOf out cut day ys)
  refine ⟨(valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mpr
    ((ready_iff p out a b other cut day amount terms ys r s).mpr ?_),setSurviving o n,?_⟩
  · intro j m root
    have old := valid j m root
    unfold ready BookFill.input at old ⊢
    rw [(fixed j m).1 ys xs]
    exact old
  apply (whole_exact p out a b other cut day amount D ys r _).mpr
  refine ⟨(exact_result _ _ _ _ _ _ _ _ _ _ ord _).mpr
    ⟨matched,n,(endpoints cut day amount _ (summary_ok out cut day ys).2).1,?_⟩,
    (fits_iff p out a b other cut day amount terms ys r s _).mpr
      (static_move fixed terms xs ys r o n fit)⟩
  funext k
  cases k <;> first | rfl | exact congrFun eq _

end Obligations.Audit.BookBasis
