import Audit.BatchLiability

namespace Obligations.Audit.BatchLiabilityTests
open Setoff Discharge BatchLiability
open Surety (Moment)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def seen : Moment := ⟨7,0⟩
def price : Security.Installments String String :=
  ⟨"цена","Д","К",0,1000,[⟨1,1000⟩],by decide,[]⟩
def advance : Security.Installments String String :=
  ⟨"возврат","К","Д",0,500,[⟨1,500⟩],by decide,[]⟩
def duty (k : String) (x : Security.Installments String String) : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments k "просрочка" x 2 seen},true⟩
def book : Book String String := {duties := [duty "поставка" price,duty "аванс" advance]}

def first : Notice String :=
  {id := "А",declarant := "Д",recipient := "К",delivery := .received 3,limit := some 300,
   active := Claim.ofInstallments "аванс" "рубль" advance,
   passive := Claim.ofInstallments "поставка" "рубль" price}
def second : Notice String :=
  {id := "Б",declarant := "К",recipient := "Д",delivery := .received 5,
   active := first.passive,passive := first.active}
def barred : Notice String :=
  {first with id := "В",delivery := .received 2,active := {first.active with limitationExpired := .decided true ⟨1,0⟩}}
def notices := [second,first,barred,first]

private def get {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def ledger := get (evaluate book notices seen) rfl

theorem batch : BatchWitness.common book notices seen seen ledger :=
  BatchWitness.joint _ _ _ _ _ rfl

theorem totals : ledger.applied "А" = 300 ∧ ledger.applied "Б" = 200 ∧
    ledger.applied "В" = 0 ∧ ledger.entries.length = 2 := ⟨rfl,rfl,rfl,rfl⟩

def rates : Damages.DefaultInterest.Rates String := {
  depositsFrom := 1,keyFrom := 2,ruble := "рубль",year := fun _ => .common,
  deposits := fun _ _ _ => none,keyRate := fun _ => some 3650}
def terms := Damages.DefaultInterest.ofInstallments "поставка" "просрочка" "рубль"
  "ЦФО" price 2 seen rates (fun _ => .liable)
def file : Damages.File String String :=
  {ref := terms.ref,market := {place := "склад",currency := "рубль"},completeThrough := seen,
    heads := [⟨"ущерб",⟨2,0⟩,.decided true ⟨2,0⟩,.actual (.established 20 ⟨2,0⟩)⟩]}
def query : Query String := ⟨terms,file,seen,fun _ => 0⟩
def history : Delay.Case String String :=
  {schedule := (duty "поставка" price).case.schedule,
   ends := [⟨terms.ref,"зачёт/1/А/0",⟨1,0⟩,⟨0,300⟩,.otherDischarge,.decided true seen⟩,
            ⟨terms.ref,"зачёт/1/Б/0",⟨1,0⟩,⟨300,500⟩,.otherDischarge,.decided true seen⟩]}

theorem posted : ledger.book.history query.key seen seen = .ok history := by rfl
noncomputable def account := get (history.bindAccount terms) rfl
noncomputable def accrued := get (account.accrued seen seen) rfl
noncomputable def details : History String := ⟨account,file,accrued,⟨20,0,0,0⟩,[],[],[]⟩

theorem admissible : (DefaultInterestConsistency.model String String).admissible
    ⟨details,seen,seen,()⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem charges : accrued.amount = 3 := by rfl

theorem combined : ∃ v, joint seen book notices seen (fun _ : Unit => query)
    (ledger,fun _ => (500,v)) ∧ v.interest = .ok 3 ∧ v.damages = .ok 17 := by
  obtain ⟨v,h,w⟩ := DefaultInterestConsistency.interest_realizable
    ⟨details,seen,seen,()⟩ admissible
  refine ⟨v,⟨rfl,batch,fun _ => ⟨rfl,details,⟨rfl,history,posted,rfl⟩,admissible,h,w⟩⟩,?_⟩
  rw [h.1]
  change Except.ok (ε := Damages.DefaultInterest.Issue String) (accrued.amount-0-(0-(20-accrued.amount))) =
    .ok 3 ∧ Except.ok (ε := Damages.DefaultInterest.Issue String)
    (20-accrued.amount-0-(0-accrued.amount)) = .ok 17
  rw [charges]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BatchLiabilityTests
