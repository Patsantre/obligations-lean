import Audit.BookPriorityUnknown
namespace Obligations.Audit.BookPriority

def supplyAt (i : Level) := search (fun l => if l = i then .applicable else .absent) (route .supply)

theorem supply_chain : (route .supply).map supplyAt =
    [.chosen .supply,.chosen .sale,.chosen .contract,.chosen .obligations,
     .chosen .transactions,.chosen .similar,.chosen .principles] := by decide

theorem general_before_analogy :
    search (fun l => if l = .obligations ∨ l = .similar then .applicable else .absent)
      (route .supply) = .chosen .obligations := by decide

theorem sale_before_contract :
    search (fun l => if l = .supply then .absent else .applicable)
      (route .supply) = .chosen .sale := by decide

theorem missing_contract :
    search (fun l => if l = .named then .unknown else .applicable)
      (route .namedContract) = .unknown .named := by decide

theorem harm_separate :
    branch .restitution False False = .chosen .obligations ∧
    accordSource False False True False ≠ .chosen .obligations ∧
    accordSource False False False True ≠ .chosen .obligations := by
  simp [applies,accord_allowed]

theorem tort_cash {A P L : Type} (o : Obligation P A) (address : P → L) :
    tortPlace False False o address .cash none = some (address o.creditor) :=
  (place_exact ..).mpr ⟨⟨id,id⟩,rfl⟩

theorem priority_and_nature :
    branch .enrichment True True = .chosen .enrichment ∧
    branch .enrichment False True = .excluded .obligations := by
  simp [resolve_branch,specific]

end Obligations.Audit.BookPriority
