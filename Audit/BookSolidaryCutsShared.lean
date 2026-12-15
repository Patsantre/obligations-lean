import Audit.BookSolidaryCutsChoice
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookMatrix
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n grounds count : Nat}
variable (x : BookSharedMatrix.Entry n 1) (xs : List (BookSharedMatrix.Entry n 1))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector n) (s : Series n grounds count)
local notation "Prior" => BookSharedMatrix.branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r .solidary .several
local notation "Face" => sumMembers n r
local notation "Files" => (x :: xs).map BookSharedMatrix.Entry.info

def protectedAt (law : Grounds) (face : Nat) (s : Series n grounds count) :=
  certified face s law ∧ ∀ d j l, l ≠ j → ∀ e q,
    (PC.result face (update (current s d) (.personal j e)) (entries s d)).passes l q ↔
      (PC.result face (current s d) (entries s d)).passes l q

def shared (asks : Requests n grounds) :=
  BookSharedMatrix.branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r .solidary .several ∧
  (∀ w ∈ x :: xs, matchesPaid s w) ∧
  ∃ z, BookSharedMatrix.respectsAll ((x :: xs).map BookSharedMatrix.Entry.info) z ∧
    BookJointBasis.result z = (.solidary,.several) ∧
    protectedAt (BookJointBasis.grounds z.whole z.debt) (sumMembers n r) s ∧
    ∃ v, answers (sumMembers n r) s asks v

def check (asks : Requests n grounds) :=
  BookSharedMatrix.qualify delta f g a m mail gs x xs detail prices limit i day r .solidary .several &&
    ((x :: xs).all fun w => counted s w) && decideRows (sumMembers n r) s asks

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r s

theorem decision105 (asks : Requests n grounds) :
    Run asks = true ↔ Sheet asks := by
  simp only [check,Bool.and_eq_true,BookSharedMatrix.qualify105 part objected intact yes seq,
    List.all_eq_true,countedExact,decideExact,shared]
  constructor
  · rintro ⟨⟨h,p⟩,ok,v,u⟩
    obtain ⟨z,t,e⟩ := h.2.2
    have law : (BookJointBasis.grounds z.whole z.debt).regime = .solidary := (Prod.mk.inj e).1
    exact ⟨h,p,z,t,e,⟨(certifiedExact _ _ _ law).mpr ok,isolated (sumMembers n r) s (BookJointBasis.grounds z.whole z.debt)⟩,v,u⟩
  rintro ⟨h,p,z,_,e,ok,u⟩
  have law : (BookJointBasis.grounds z.whole z.debt).regime = .solidary := (Prod.mk.inj e).1
  exact ⟨⟨h,p⟩,(certifiedExact _ _ _ law).mp ok.1,u⟩

theorem total105 (asks : Requests n grounds) (ok : Sheet asks)
    (w : BookSharedMatrix.Entry n 1) (u : w ∈ x :: xs) :
    sumMembers n (fun j => w.paid j 0) + remaining Face s s.log.length = w.branch.2.amount := by
  have valid := (decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks).mpr ok
  have h := (Bool.and_eq_true ..).mp valid
  exact (paidTotal _ _ _ ((Bool.and_eq_true ..).mp h.2).1 (ok.2.1 w u)).trans (ok.1.2.1 w u).2

theorem assess105 (asks : Requests n grounds) (ok : Sheet asks) (d : Nat)
    (j : Fin n) (others : List (Fin n)) (q : Nat) :
    BookDemand.valid (opening n Face)
      (entries s d ++ BookDemand.sendTo (j :: others) q) ↔
      0 < q ∧ q ≤ remaining Face s d := by
  obtain ⟨_,_,_,_,_,p,_⟩ := ok
  exact (p.1 d).2.2.2 j others q

end Obligations.Audit.BookSolidaryCuts
