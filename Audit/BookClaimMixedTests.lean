import Audit.BookClaimMixedJoint
namespace Obligations.Audit.BookClaimMixedTests
open BookClaimMixed BookClaimMixedRun BookClaimMixedJoint BookClaimDivision
open BookClaimCessionTests (buyer msg)
open BookClaimExposure (paid paid105)
open BookSameData (bill)
open BookEditionsTests (points)
open BookClaimSeriesTests (equal)
open BookClaimTwoTests (pay)
open BookPointLinks (sample)
open BookClaimTwoJoint (actual)
open BookClaimJournal (follows sums)
open BookClaimChannels (legal)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def r : Row := ⟨sample 1 39 11 11,equal⟩
def u : Row := ⟨{sample 2 351 12 12 with recipient := buyer},equal⟩
def first : List Line := [⟨⟨29,10⟩,0⟩]
def last (p z : Nat) : Line := ⟨⟨p-z,0⟩,351-(p-z)⟩
def book (p z : Nat) : Book := ⟨[r],[u],first,[last p z]⟩
def b := openingAt paid 1
theorem pre : follows b [r] first := (BookClaimJournal.run_iff ..).mp rfl
theorem v : prior buyer msg [r] := by
  intro q h
  have := (List.mem_cons.mp h).resolve_right (by simp)
  subst q
  exact ⟨rfl,rfl⟩
theorem w : BookClaimChannelsAccount.informed buyer msg [u] := by
  intro q h
  have := (List.mem_cons.mp h).resolve_right (by simp)
  subst q
  exact ⟨rfl,.inr rfl⟩

variable (p z : Nat)
theorem post (lt : p < 290) :
    legal (cut b p z first) [u] [last p z] := by
  refine ⟨⟨.proportional,rfl,?_,?_⟩,trivial⟩
  · change PaymentAllocation.Order.proportional.Allows ⟨p-z,0⟩ (min 351 (p-z+0)) ⟨p-z,0⟩
    simp [PaymentAllocation.Order.Allows,PaymentAllocation.Amounts.total]
    omega
  change p-z+0+(351-(p-z)) = 351
  omega

def admitted (m : Book) := audit buyer msg b p (actual paid pay 1) z m

theorem cases_iff (lt : p < 290) (m : Book) :
    admitted p z m ↔ z ≤ 29 ∧ z ≤ p ∧ p ≤ 261+z ∧ m = book p z := by
  have le : p ≤ b.first := Nat.le_of_lt lt
  have make (h : valid b p z first) : admitted p z (book p z) :=
    ⟨rfl,v,w,pre,(BookClaimChannelsSplit.split_iff ..).mp (post p z lt),
      (BookClaimMixedLedger.ledger _ _ _ _ _ _ _ _ _ le pre v w (post p z lt)).mpr h,
      BookClaimMixedLedger.balance _ _ _ _ _ _ _ _ _ le pre v w (post p z lt) h⟩
  have eq : valid b p z first ↔ z ≤ 29 ∧ z ≤ p ∧ p ≤ 261+z := by
    change (z ≤ 29 ∧ z ≤ p ∧ 29 ≤ 290-p+z) ↔ _
    omega
  constructor
  · intro h
    have keep := h
    obtain ⟨rows,i,j,g,t,l,_⟩ := h
    have pieces := BookClaimMixedDate.unique buyer msg _ _ i j
    rw [←rows] at pieces
    have same : [r] = m.rs := congrArg Prod.fst
      ((show BookClaimMixedDate.divide buyer msg (actual paid pay 1) = ([r],[u]) from rfl).symm.trans pieces)
    rw [←same] at g
    have a := Except.ok.inj (((BookClaimJournal.run_iff ..).mpr g).symm.trans
      ((BookClaimJournal.run_iff ..).mpr pre))
    rw [same] at g
    have good := (BookClaimMixedLedger.ledger _ _ _ _ _ _ _ _ _ le g i j
      ((BookClaimChannelsSplit.split_iff ..).mpr t)).mp l
    rw [a] at good
    obtain ⟨x,y,c⟩ := eq.mp good
    exact ⟨x,y,c,BookClaimMixedRun.unique _ _ _ _ _ _ le _ _ keep (make good)⟩
  rintro ⟨x,y,c,rfl⟩
  exact make (eq.mpr ⟨x,y,c⟩)

def outcome (closed seen : Bool) := ∃ m, result paid 1 p buyer msg pay z m closed seen

theorem answer (pos : 0 < p) (lt : p < 290) (closed seen : Bool) :
    outcome p z closed seen ↔ z ≤ 29 ∧ z ≤ p ∧ p ≤ 261+z ∧
      (closed = true ↔ p = 261+z) ∧ seen = false := by
  have h : input paid 1 p buyer p 290 bill [] points true [] :=
    ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨paid105,by simp⟩,by decide,by decide,by decide,
     (BookClaimPartialJoint.share ..).mpr ⟨pos,lt,by decide,Nat.le_of_lt lt,Nat.mul_comm 290 p⟩⟩
  have equiv (m : Book) := criterion paid 1 p buyer msg pay p 290 bill [] points true [] z m closed seen h
  have le : p ≤ b.first := Nat.le_of_lt lt
  constructor
  · rintro ⟨m,mh⟩
    obtain ⟨hit,c,s⟩ := (equiv m).mp mh
    obtain ⟨x,y,l,rfl⟩ := (cases_iff p z lt m).mp ((found _ _ _ _ _ _ _ _ le).mp hit)
    change closed = decide (29 + (p-z) = 290) at c
    change seen = false at s
    refine ⟨x,y,l,?_,s⟩
    rw [c,decide_eq_true_eq]
    omega
  rintro ⟨x,y,l,c,rfl⟩
  refine ⟨book p z,(equiv _).mpr ⟨(found _ _ _ _ _ _ _ _ le).mpr
    ((cases_iff p z lt _).mpr ⟨x,y,l,rfl⟩),?_,rfl⟩⟩
  change closed = decide (29 + (p-z) = 290)
  apply Bool.eq_iff_iff.mpr
  rw [c,decide_eq_true_eq]
  omega

theorem ambiguity (pos : 0 < p) (lt : p < 290) :
    ((∃ x, outcome p x true false) ∧ (∃ y, outcome p y false false)) ↔ 261 ≤ p := by
  constructor
  · rintro ⟨⟨x,u⟩,_⟩
    have eq := ((answer p x pos lt true false).mp u).2.2.2.1.mp rfl
    omega
  intro a
  exact ⟨⟨p-261,(answer p _ pos lt true false).mpr (by simp;omega)⟩,
    ⟨29,(answer p _ pos lt false false).mpr (by simp;omega)⟩⟩

theorem witness105 :
    (∀ x, 0 < x → x < 290 →
      (((∃ i, outcome x i true false) ∧ (∃ j, outcome x j false false)) ↔ 261 ≤ x)) ∧
    outcome 280 19 true false ∧ outcome 280 20 false false ∧ ¬ outcome 280 18 true false :=
  ⟨ambiguity,(answer 280 _ (by decide) (by decide) _ _).mpr (by decide),
    (answer 280 _ (by decide) (by decide) _ _).mpr (by decide),
    fun h => (by decide : ¬ 280 ≤ 261+18) (((answer 280 _ (by decide) (by decide) _ _).mp h).2.2.1)⟩

end Obligations.Audit.BookClaimMixedTests
