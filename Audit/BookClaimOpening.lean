import Audit.BookPointBank
import Audit.BookRewardClaim
import Audit.BookPartiesMutual
namespace Obligations.Audit.BookClaimOpening
open Formation BookReward
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
abbrev Key := Discharge.Target String String
abbrev Source := Origin String
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

inductive File where
  | single (data : BookReward.File String) (k : Kind) (id : String) (people : List String) (p : String)
  | sale (s : Sale String String) (ref id : String) (signed : Moment) (first result : Evidence)

def source : File → Source
  | .single f k id _ p => origin f k id p
  | .sale s ref id t a b => price s ref id t a b

variable (cut seen : Moment)
def accepted : File → Bool
  | .single f k _ people p => BookReward.select f k cut seen people p
  | .sale s ref id t a b => decide (s.seller ≠ s.buyer) &&
      decide (assess (price s ref id t a b) cut seen = some true)

def conditions : File → Prop
  | .single f k _ people p =>
      p ∈ people ∧ f.debtor ≠ p ∧
      f.finish.before f.start = false ∧ cut.before f.finish = false ∧ seen.before cut = false ∧
      f.first.atTime seen = some true ∧ (f.result p).atTime seen = some true ∧
      ¬ BookParties.disputed (BookReward.possible f k cut seen people)
  | .sale s ref id t a b =>
      s.seller ≠ s.buyer ∧ established (price s ref id t a b) cut seen

theorem accepted_iff (x : File) : accepted cut seen x = true ↔ conditions cut seen x := by
  cases x with
  | sale s ref id t a b =>
    simp [accepted,conditions,Formation.exact]
  | single f k id people p =>
    rw [accepted,conditions,select_exact]
    constructor
    · rintro ⟨mem,yes,certain⟩
      have pos : BookReward.possible f k cut seen people p := ⟨mem,by simp [yes]⟩
      have sep := separate f k cut seen people
      have ne := sep p pos
      rw [status,if_neg ne] at yes
      obtain ⟨i,j,l,m,n⟩ := (confirmed ..).mp yes
      exact ⟨mem,ne,i,j,l,m,n,fun d =>
        (BookParties.ambiguity_exact _ (.perform f.amount) _ ⟨p,pos⟩ sep).mp d ⟨p,certain⟩⟩
    rintro ⟨mem,ne,i,j,l,m,n,no⟩
    have yes : status f k cut seen p = some true := by
      rw [status,if_neg ne]
      exact (confirmed ..).mpr ⟨i,j,l,m,n⟩
    have pos : BookReward.possible f k cut seen people p := ⟨mem,by simp [yes]⟩
    refine ⟨mem,yes,(BookParties.known_exact _ _ _ (separate f k cut seen people) _).mpr ?_⟩
    intro q h
    exact Classical.byContradiction fun diff => no ⟨p,q,pos,h,diff⟩

def rights : File → Prop
  | .single f k _ people p =>
    BookParties.certain f.debtor (.perform f.amount) (BookReward.possible f k cut seen people) p
  | .sale s _ _ _ _ _ =>
    ∃ ne : s.seller ≠ s.buyer,
      BookParties.right (BookParties.purchase s ne) ⟨s.seller,s.buyer,.perform (.pay s.priceRubles)⟩ ∧
      BookParties.right (BookParties.purchase s ne) ⟨s.buyer,s.seller,.perform (.transferOwnership s.item)⟩

theorem claims (x : File) (h : accepted cut seen x = true) :
    established (source x) cut seen ∧ rights cut seen x ∧
      (source x).target.debtor ≠ (source x).target.creditor := by
  cases x with
  | single f k id people p =>
    obtain ⟨_,ne,i,j,l,m,n,_⟩ := (accepted_iff ..).mp h
    exact ⟨(Formation.exact ..).mp ((confirmed f k id p cut seen).mpr ⟨i,j,l,m,n⟩),
      ((select_exact ..).mp h).2.2,ne⟩
  | sale s ref id t a b =>
    obtain ⟨ne,ok⟩ := (accepted_iff ..).mp h
    have two := reciprocal s ref id t a b
    exact ⟨ok,⟨ne,(BookParties.purchase_exact s ne _).mpr two.1,
      (BookParties.purchase_exact s ne _).mpr two.2⟩,Ne.symm ne⟩

variable (fs : List File)
def identifiable (x : File) :=
  match FormationCheck.lookup (fs.map source) (source x).target with
  | .ok o => decide (o = source x)
  | .error _ => false

theorem identified (x : File) : identifiable fs x = true ↔
    FormationCheck.lookup (fs.map source) (source x).target = .ok (source x) := by
  unfold identifiable
  cases FormationCheck.lookup (fs.map source) (source x).target <;> simp

def valid := fs.all fun x => accepted cut seen x && identifiable fs x

theorem valid_iff : valid cut seen fs = true ↔
    (∀ x ∈ fs, conditions cut seen x) ∧
    ∀ x ∈ fs, ∀ y ∈ fs, (source y).target = (source x).target → source y = source x := by
  simp only [valid,List.all_eq_true,Bool.and_eq_true,accepted_iff,identified,FormationCheck.lookup_iff]
  constructor
  · intro h
    exact ⟨fun x m => (h x m).1,fun x m y n => (h x m).2.2.2 _ (List.mem_map_of_mem _ n)⟩
  rintro ⟨a,b⟩ x m
  refine ⟨a x m,List.mem_map_of_mem _ m,rfl,?_⟩
  intro o u
  obtain ⟨y,n,rfl⟩ := List.mem_map.mp u
  exact b x m y n

end Obligations.Audit.BookClaimOpening
