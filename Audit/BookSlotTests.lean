import Audit.BookSlotTable
import Audit.BookSlotCourt
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

def terms (holder : Holder) : ChoiceOfPerformance.Alternative Bool :=
  ⟨fun _ => True,⟨true,false,by decide,trivial,trivial⟩,holder⟩

instance (h : Holder) : DecidablePred (terms h).available := fun _ => isTrue trivial

def hour : Span := ⟨0,59,by decide⟩

def lateFile : List (Row Bool) := [
  ⟨hour,⟨.notice .creditor (.received 14),true⟩⟩,
  ⟨hour,⟨.notice .debtor (.received 15),false⟩⟩]

def record := reviewed (terms .debtor) Deadline.byPerformanceTerm
  ⟨none,some ⟨20,some 10⟩⟩ (.calendarDays 3 (by decide)) {} 1 19 20 lateFile

theorem delayed :
    certifies (record .declaration) 15 false = true ∧
    certifies (record .retrospective) 14 true = true ∧
    ¬ ∃ out, ∀ r, robust (record r) 19 out := by
  refine ⟨rfl,rfl,?_⟩
  have l : certifies (record .declaration) 15 false = true := rfl
  have r : certifies (record .retrospective) 14 true = true := rfl
  exact no_common (terms .debtor) Deadline.byPerformanceTerm
    ⟨none,some ⟨20,some 10⟩⟩ (.calendarDays 3 (by decide)) {} 1 19 20 lateFile
    15 14 false true l r (by decide)

def read (holder : Holder) (cut : Nat) (rs : List (Row Bool)) :=
  answers (validRows (terms holder) (.prescribed (.fixed ⟨4,4,by decide⟩)) {} 1 cut rs)

def perform : Row Bool := ⟨hour,⟨.byPerformance 5,true⟩⟩
def demand : Row Bool := ⟨hour,⟨.notice .creditor (.received 5),false⟩⟩

theorem transition :
    read .debtor 5 [perform,demand] = [(5,false)] ∧
    read .creditor 5 [demand,perform] = [(5,true)] ∧
    read .thirdParty 5 [demand,perform] = [(5,true)] ∧
    read .debtor 5 [demand,⟨hour,⟨.byPerformance 4,true⟩⟩] = [(4,true)] ∧
    read .thirdParty 5 [perform,⟨hour,⟨.notice .thirdParty (.received 4),false⟩⟩] = [(4,false)] ∧
    read .debtor 4 [perform,demand] = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tie :
    confirms (conflict ⟨1,3,by decide⟩ ⟨4,6,by decide⟩) ∧
    ¬ confirms (conflict ⟨1,3,by decide⟩ ⟨3,6,by decide⟩) ∧
    ¬ confirms (conflict hour hour) := by
  simp only [conflict_iff]
  decide

end Obligations.Audit.BookSlot
