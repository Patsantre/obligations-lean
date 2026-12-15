import Audit.BookSolidaryCutsShared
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

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r s
local notation "Test" => decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s

theorem extension105 (ok : Sheet (noneAsked n grounds)) (asks : Requests n grounds) :
    Sheet asks ↔ ∃ v, answers Face s asks v := by
  constructor
  · rintro ⟨_,_,_,_,_,_,u⟩
    exact u
  intro u
  obtain ⟨a,b,z,h,e,p,_⟩ := ok
  exact ⟨a,b,z,h,e,p,u⟩

theorem gap105 (ok : Sheet (noneAsked n grounds)) (u : Question n grounds) :
    (Run (addQuery u true) && Run (addQuery u false)) = true ↔
      ∃ v w, agrees Face s v ∧ agrees Face s w ∧ claim Face s v u ∧ ¬ claim Face s w u := by
  have exactQueries := extension105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s ok
  rw [Bool.and_eq_true,Test,Test,exactQueries,exactQueries]
  simp only [answers,addQuery,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨v,h,t⟩,w,e,k⟩
    exact ⟨v,h,w,e,t,k⟩
  rintro ⟨v,h,w,e,t,k⟩
  exact ⟨⟨v,h,t⟩,w,e,k⟩

theorem forced105 (ok : Sheet (noneAsked n grounds)) (u : Question n grounds) :
    (∀ v, agrees Face s v → claim Face s v u) ↔
      passesTest Face s (largest Face s (noneAsked n grounds)) u = true := by
  have valid := (Bool.and_eq_true ..).mp ((Test _).mpr ok)
  obtain ⟨a,v,h⟩ := (decideExact ..).mp valid.2
  exact forced _ _ _ ((consistentExact ..).mpr ⟨a,v,h.1⟩)

theorem individual105 (ok : Sheet (noneAsked n grounds)) (d : Nat)
    (j l : Fin n) (ne : l ≠ j) (e : SeveralDebtors.PersonalEvent) (q : Nat) :
    (PC.result Face (update (current s d) (.personal j e)) (entries s d)).passes l q ↔
      (PC.result Face (current s d) (entries s d)).passes l q := by
  obtain ⟨_,_,_,_,_,p,_⟩ := ok
  exact p.2 d j l ne e q

end Obligations.Audit.BookSolidaryCuts
