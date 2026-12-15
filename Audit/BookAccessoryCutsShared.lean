import Audit.BookAccessoryCutsCompare
namespace Obligations.Audit.BookAccessoryCuts
open Security BookExchangeCuts
open ReciprocalPerformance BookSynallagma
open PerformanceTerm ConditionalPerformance UnilateralExercise
open BookLodgeTrace BookLodging Deposit BookCreditorCuts
open SolidaryCreditors BookPriorityClaim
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
variable (f : BookRemedies.File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n : Nat} (x : BookSharedMatrix.Entry 1 n) (xs : List (BookSharedMatrix.Entry 1 n))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector 1) (t : SolidaryCreditors.Terms n)
variable (pool : List (SolidaryCreditors.Demand n)) (primary priority : BookCreditorCuts.Log n)
variable (j : Fin n) (file : BookLodgeTrace.File)

variable {P A : Type} {contract : Agreement P A}
variable (extra : List Trigger) (os : BookTriggerCuts.Log contract)

variable {U V : Type} (s : Exchange U V) (journal : Journal)

variable {K : Type} [DecidableEq K] {groups width : Nat}
variable (key : K) (sources : Sources K groups width)

def position (s : Exchange U V) (key : K) (file : BookLodgeTrace.File) (face d : Nat) :
    Security.Position K U :=
  ⟨key,s.customer,s.provider,.contract,balance file face d,balance file face d,Nat.le_refl _⟩

def secured (s : Exchange U V) (journal : Journal) (key : K) (sources : Sources K groups width)
    (file : BookLodgeTrace.File) (face d : Nat) :=
  let p := position s key file face d
  p.balance = remaining s (view journal file d) .customer d ∧
  review p file face d sources (vendor s journal file d) ∧
  (exhausted file face d = true ∧ 0 < p.balance ↔
    file.principal = face ∧ ∃ k, (k,Event.refundDebtor) ∈ file.events ∧ file.lodged < k ∧ k ≤ d) ∧
  ∀ lapse x, safe p (policy file face d sources lapse) (vendor s journal file d) x →
    0 < total x → pass s (rules .proportional) (view journal file d) d .provider (total x)

def shared :=
  BookExchangeCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal ∧
  ∀ d, 1 < d → file.lodged ≤ d → d ≤ file.asOf → secured s journal key sources file (sumMembers 1 r) d

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources
local notation "Run" => BookExchangeCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal
local notation "Face" => sumMembers 1 r

theorem decision105 : Run = true ↔ Sheet := by
  rw [BookExchangeCuts.decision105 part objected intact yes seq,shared]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  intro d maturity lo hi
  obtain ⟨_,_,_,pos,within,_,q,e,_⟩ := h.1.1
  refine ⟨(h.2.2.1 d lo hi).symm,reviewExact _ _ _ _ _ _,gain file _ d q e lo
    (Nat.lt_of_lt_of_le pos within) within,?_⟩
  intro lapse x valid positive
  exact ((h.2.2.2.1 d maturity hi).1 _).mpr
    ⟨positive,Nat.le_trans valid.2 (Nat.min_le_left ..)⟩

theorem recovery105 (d : Nat) (maturity : 1 < d) (lo : file.lodged ≤ d) (hi : d ≤ file.asOf)
    (lapse : Bool) (k : Nat) :
    (Run && decide (k ≤ BookAccessoryCuts.limit (position s key file Face d)
      (policy file Face d sources lapse) (vendor s journal file d))) = true ↔
    Sheet ∧ ∃ x, safe (position s key file Face d) (policy file Face d sources lapse)
      (vendor s journal file d) x ∧ total x = k := by
  rw [Bool.and_eq_true,decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources,
    decide_eq_true_eq]
  exact and_congr_right fun h => (((h.2 d maturity lo hi).2.1.1 lapse).2.1 k).symm

theorem extension105 (h : Sheet) (d : Nat) (maturity : 1 < d) (lo : file.lodged ≤ d)
    (hi : d ≤ file.asOf) (lapse : Bool) (paid : Payments groups width)
    (valid : safe (position s key file Face d) (policy file Face d sources lapse)
      (vendor s journal file d) paid) (k : Nat) :
    (∃ y, safe (position s key file Face d) (policy file Face d sources lapse)
      (vendor s journal file d) (add paid y) ∧ total y = k) ↔
      total paid + k ≤ BookAccessoryCuts.limit (position s key file Face d)
        (policy file Face d sources lapse) (vendor s journal file d) :=
  ((((h.2 d maturity lo hi).2.1.1 lapse).2.2 paid valid).2.2 k)

theorem difference105 (h : Sheet) (d : Nat) (maturity : 1 < d) (lo : file.lodged ≤ d)
    (hi : d ≤ file.asOf) :
    let p := position s key file Face d
    let u := vendor s journal file d
    BookAccessoryCuts.limit p (policy file Face d sources true) u ≠
        BookAccessoryCuts.limit p (policy file Face d sources false) u ↔
      (file.principal = Face ∧ ∃ k, (k,Event.refundDebtor) ∈ file.events ∧ file.lodged < k ∧ k ≤ d) ∧
        0 < BookAccessoryCuts.limit p sources u := by
  have t := h.2 d maturity lo hi
  dsimp only
  rw [t.2.1.2.2.1,← t.2.2.1,← zeroExact]
  have le : BookAccessoryCuts.limit (position s key file Face d) sources (vendor s journal file d) ≤
      (position s key file Face d).balance :=
    Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..)
  exact ⟨fun ⟨e,p⟩ => ⟨⟨e,Nat.lt_of_lt_of_le p le⟩,p⟩,fun ⟨⟨e,_⟩,p⟩ => ⟨e,p⟩⟩

theorem loan105 (h : Sheet) (d : Nat) (maturity : 1 < d) (lo : file.lodged ≤ d)
    (hi : d ≤ file.asOf) (loan : Installments K U) (cal : Calendar) (term : Term)
    (id : key = loan.id) (bal : balance file Face d = (loan.position d).balance) :
    let p := position s key file Face d
    let z := loanPosition loan (.invalid term) cal d
    alternative sources loan cal term d ∧
    (p.due = z.due → ∀ upper, BookAccessoryCuts.limit p sources upper = BookAccessoryCuts.limit z sources upper) ∧
    (z.due = 0 → ∀ upper, BookAccessoryCuts.limit z sources upper = 0) :=
  (h.2 d maturity lo hi).2.1.2.1 loan cal term d id bal

end Obligations.Audit.BookAccessoryCuts
