import Audit.BookTermRegisterGap
namespace Obligations.Audit.BookTermRegister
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
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)


open ReciprocalPerformance

def fits (v : Version) := decide (1 ∉ v.cal.closedDays ∧ 4 ∉ v.cal.closedDays)
def line (w : Case) := BookThirdRegister.chain w.1.1.2 w.1.2.basis

def report (w : Case) (t : BookThirdRegister.Timeline) (r : Nat → Entry) :=
  BookClock.paired w.2.cal ∧
  (∀ d (wide : Bool), supplied (dealOf w.2) (journal (flow w.1 wide)) .customer d =
    min w.2.advance (if wide then (t d).2 else (t d).1).used) ∧
  ∀ d, answers w.1 w.2 d (r d)

theorem reportExact (w : Case) (ok : BookReceiveRegister.fits w.1.1.2 = true) (r : Nat → Entry) :
    report w (line w) r ↔ fits w.2 = true ∧ r = result w := by
  simp only [report,BookClock.paired_exact,fits,decide_eq_true_eq,answersExact]
  constructor
  · exact fun h => ⟨h.1,funext h.2.2⟩
  rintro ⟨h,rfl⟩
  refine ⟨h,?_,fun _ => rfl⟩
  intro d wide
  rw [suppliedExact, line, posted _ ok wide d]

def shared :=
  BookThirdRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ t : BookThirdRegister.Timeline, ∃ r : Nat → Entry, ∀ w ∈ x :: xs, t = line w ∧ report w t r

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookThirdRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, fits w.2 = true ∧ result x = result w := by
  apply and_congr_right
  intro prior
  obtain ⟨u,c⟩ := (BookThirdRegister.together105 ..).mp prior
  have rowsOk := ((BookReceiveRegister.together105 ..).mp u).2
  have mem (w : Case) (h : w ∈ x :: xs) : w.1 ∈ x.1 :: xs.map Prod.fst :=
    List.mem_map.mpr ⟨w,h,rfl⟩
  have each (w : Case) (h : w ∈ x :: xs) := rowsOk w.1.1 (List.mem_map.mpr ⟨w.1,mem w h,rfl⟩)
  constructor
  · rintro ⟨t,r,all⟩
    have eq (w : Case) (h : w ∈ x :: xs) := (reportExact w (each w h).1 r).mp
      (by rw [← (all w h).1]; exact (all w h).2)
    exact fun w h => ⟨(eq w h).1,(eq x (by simp)).2.symm.trans (eq w h).2⟩
  intro all
  refine ⟨line x,result x,?_⟩
  intro w h
  have e : line x = line w := BookThirdRegister.sameChain _ _ _ _ (each w h).2
    (c x.1 (by simp)).1 (c w.1 (mem w h)).1
  exact ⟨e,e.symm ▸ (reportExact w (each w h).1 _).mpr (all w h)⟩


end Obligations.Audit.BookTermRegister

