import Audit.BookGroundTriple
namespace Obligations.Audit.BookText

/- Гл. 1 § 1 п. 3, с. 17–20. Каждый конструктор означает полный контекст
примера, включая существенные обстоятельства. Выбор ключа события —
отдельная реконструкция. -/
inductive Situation where
  | obscureDraft | receivedPerformance | pendingReturn
  | trafficSpike | unsuitableCrane | boilerQuestion
  deriving DecidableEq

inductive Stage where
  | formation | performance | afterEnd
  deriving DecidableEq

def phase : Situation → Stage
  | .obscureDraft => .formation
  | .pendingReturn => .afterEnd
  | _ => .performance

inductive Act where
  | interpretForDrafter | demandSecurity | pledge | checkAccess | warn | inform
  deriving DecidableEq

def instruction : Situation → Content Act
  | .obscureDraft => .refrain .interpretForDrafter
  | .receivedPerformance => .refrain .demandSecurity
  | .pendingReturn => .refrain .pledge
  | .trafficSpike => .perform .checkAccess
  | .unsuitableCrane => .perform .warn
  | .boilerQuestion => .perform .inform

structure Event (P D : Type) where
  actor : P
  deal : D
  stage : Stage
  act : Act
  deriving DecidableEq

variable {P D : Type}

def task (who : P) (deal : D) (s : Situation) : Content (Event P D) :=
  match instruction s with
  | .perform a => .perform ⟨who,deal,phase s,a⟩
  | .refrain a => .refrain ⟨who,deal,phase s,a⟩

def policy (e : Event P D) : Prop :=
  e.act = .checkAccess ∨ e.act = .warn ∨ e.act = .inform

theorem all_six (who : P) (deal : D) (s : Situation) :
    Content.Respected policy (task who deal s) := by
  cases s <;> simp [Content.Respected,task,instruction,policy]

variable {E : Type} (rules : Content E → Prop)
def satisfies (seen : E → Prop) := ∀ c, rules c → Content.Respected seen c
def clash := ∃ e, rules (.perform e) ∧ rules (.refrain e)

theorem possible : (∃ seen, satisfies rules seen) ↔ ¬ clash rules := by
  constructor
  · rintro ⟨_,h⟩ ⟨e,a,b⟩
    exact (h _ b) (h _ a)
  intro h
  refine ⟨fun e => rules (.perform e), ?_⟩
  rintro (e|e) h'
  · exact h'
  · exact fun a => h ⟨e,a,h'⟩

theorem breach (seen : E → Prop) (e : E) (need : rules (.perform e)) (missed : ¬seen e) :
    ¬ satisfies rules seen := fun h => missed (h _ need)

end Obligations.Audit.BookText
