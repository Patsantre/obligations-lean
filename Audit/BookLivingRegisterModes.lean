import Audit.BookLivingRegisterDates
namespace Obligations.Audit.BookLivingRegister
open MaintenancePayments MaintenanceConsistency PaymentAllocation Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
open MaintenanceIndexation (Method installmentAmount)
inductive Mode where
  | separate | carry | terms
  deriving DecidableEq

def rules := [Mode.separate,.carry,.terms]

def adjust (mode : Mode) (p : Installment) : Installment :=
  match mode with
  | .separate =>
    let method := match p.method with
      | .subsistence old now _ => Method.subsistence old now 0
      | .specialStatute r => .specialStatute r
    {p with method := method,amountByTerms := none}
  | .carry => {p with amountByTerms := none}
  | .terms => p

theorem dueDay (mode : Mode) (p : Installment) : (adjust mode p).dueDay = p.dueDay := by
  cases mode <;> rfl

def plan (a : Award Nat) (mode : Mode) : Award Nat :=
  {a with
    first := adjust mode a.first, second := adjust mode a.second,
    successive := by rw [dueDay,dueDay];exact a.successive}

structure Version where
  award : Award Nat
  previous : List Wire
  designation : Direction Side

abbrev Case := BookYieldRegister.Case × Version
def bank (x : Case) := BookFXRegister.result x.1.1.2
def paid (x : Case) := x.1.2.paid

def transfer (x : Case) (date : Option Nat) : Wire :=
  ⟨⟨0,1,0,date,none⟩,paid x,x.2.designation⟩

def file (x : Case) (mode : Mode) (date : Option Nat) : Dossier :=
  ⟨plan x.2.award mode,x.2.previous ++ [transfer x date]⟩

def choices : BookFXRegister.Report → List (Option Nat)
  | .dated k _ => [some k]
  | .openDate c => (BookFXRegister.dates c.days).map some
  | _ => []

def options (prices : BookFXRegister.Entry) := none :: (choices prices.1 ++ choices prices.2)

theorem fromWindow (x : Case) (q : Option BookFXRegister.Quote)
    (h : BookFXRegister.conditional (bank x) q) (d : Nat) (inside : BookFXRegister.inside x.1.1.2.window d) :
    some d ∈ options (bank x) := by
  obtain ⟨p,b,_⟩ := (BookFXRegister.conditionalExact x.1.1.2 q).mp h
  rw [bank,BookFXRegister.within _ p b]
  apply List.mem_cons_of_mem
  apply List.mem_append_of_mem_left
  exact List.mem_map.mpr ⟨d,(BookFXRegister.datesExact ..).mpr inside,rfl⟩

def gross (a : Award Nat) (s : Side) : Result Nat :=
  let p := a.period s
  tag ((installmentAmount a.purpose a.initialAmount p.method p.amountByTerms p.rounding).mapError Issue.indexation)

abbrev Gross := Result Nat × Result Nat
def totals (x : Case) (mode : Mode) : Gross :=
  let a := plan x.2.award mode
  (gross a .first,gross a .second)

def priced (x : Case) (mode : Mode) (y : Gross) :=
  let a := plan x.2.award mode
  ∀ s : Side, let p := a.period s
    read (match s with | .first => y.1 | .second => y.2) =
      (installmentAmount a.purpose a.initialAmount p.method p.amountByTerms p.rounding).mapError Issue.indexation

theorem pricedExact (x : Case) (mode : Mode) (y : Gross) :
    priced x mode y ↔ y = totals x mode := by
  constructor
  · intro h
    exact Prod.ext ((readExact ..).mp (h .first)) ((readExact ..).mp (h .second))
  rintro rfl s
  cases s <;> exact readTag _

end Obligations.Audit.BookLivingRegister
