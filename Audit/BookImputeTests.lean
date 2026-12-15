import Audit.BookImputeTable
import Audit.BookImputeBridge
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

def exampleRows : Input := [
  (⟨true,1⟩,⟨1,80⟩),(⟨false,5⟩,⟨2,90⟩),(⟨false,3⟩,⟨3,10⟩),
  (⟨false,5⟩,⟨4,60⟩),(⟨false,5⟩,⟨5,30⟩)]

theorem multiple :
    execute (amounts exampleRows) 70 = some [[10],[30,20,10],[0]] ∧
    execute (amounts exampleRows) 71 = none ∧
    execute (amounts exampleRows) 300 = some [[10],[90,60,30],[80]] :=
  ⟨rfl,rfl,rfl⟩

theorem delayed :
    let p := binary 1 4 true false
    choose p = .ok (.firstThen .second) ∧
    (PairTiming.dated 1 4).defaultOrder .securedOtherwise .unsecured 2 = .firstThen .first ∧
    choose {p with notice := .sent .conduct .first (some true) .before} = .ok (.only .first) ∧
    choose {p with notice := .sent .oral .first none .during} = .error .receipt ∧
    choose {p with notice := .sent .written .first (some true) .unclear} = .error .promptness ∧
    choose {p with notice := .sent .written .first (some true) .late} = .ok (.firstThen .second) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem open_dates :
    let p := binary 1 4 false false
    choose {p with timing := some (.withoutDeadlines 4 2)} = .ok (.firstThen .second) ∧
    choose {p with timing := some (.withoutDeadlines 3 3)} = .ok .proportional ∧
    choose {p with timing := none} = .error .timing ∧
    choose {p with timing := none,special := .law (.only .second)} = .ok (.only .second) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem many (xs : Input) (paid : Nat) :
    sorted none (sort xs) ∧
    ((∃ rs, execute (amounts xs) paid = some rs) ↔ integral (amounts xs) paid) ∧
    ∀ rs, execute (amounts xs) paid = some rs →
      sum rs + (paid - weight (fun _ x => x.amount) xs) = paid := by
  refine ⟨ordered xs,?_,?_⟩
  · simp only [run,solve]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
  intro rs h
  rw [whole _ _ _ ((run ..).mp h),counted_money]
  omega

end Obligations.Audit.BookImpute
