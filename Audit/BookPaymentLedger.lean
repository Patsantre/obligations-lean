import Audit.BookPaymentPlan

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PartialPerformanceConsistency (Outcome)
open LocalVariants (validUse)
variable {J : Type} [DecidableEq J]

variable (r : Record) (v : Side → Outcome)

def sheet : Sheet
  | .credited s => component r.payment.shares s
  | .closing s => component r.file.payment.balances s - component r.payment.shares s
  | .excess => r.file.payment.paid - r.payment.shares.total
  | .refusal s => v s

theorem allocation_ok :
    ParagraphFields.extendsReport (sheet r v) (shares r r.payment.shares) := by
  intro k x h
  cases k <;> first | exact Option.some.inj h | cases h

theorem discharge_ok :
    ParagraphFields.extendsReport (sheet r v)
      (settled r (executed (received r.file).history r.payment)) := by
  have one := r.payment.withinFirst
  have two := r.payment.withinSecond
  have total := r.payment.accountedFor
  intro k x h
  cases k with
  | credited s =>
    apply Option.some.inj
    refine Eq.trans ?_ h
    cases s
    · change some r.payment.shares.first = some (r.file.payment.balances.first -
        (r.file.payment.balances.first - r.payment.shares.first))
      congr 1; omega
    · change some r.payment.shares.second = some (r.file.payment.balances.second -
        (r.file.payment.balances.second - r.payment.shares.second))
      congr 1; omega
  | closing s => cases s <;> exact Option.some.inj h
  | excess =>
    change some r.payment.unapplied = some x at h
    change r.file.payment.paid - r.payment.shares.total = x
    have := Option.some.inj h
    omega
  | refusal => cases h

theorem offer_ok (s : Side) :
    ParagraphFields.extendsReport (sheet r v) (offered r s (v s)) := by
  intro k x h
  cases k with
  | credited i | refusal i =>
    by_cases e : s = i
    · subst i; simp [offered] at h; exact h
    · simp [offered,e] at h
  | closing | excess => cases h

abbrev Output {p : Paragraph} (z : Setup p) := (instanceAt p z.args).Outcome

def answer : (i : Tag) → Output (sourceData r i)
  | .timing => r.payment.shares
  | .allocation => r.payment.shares
  | .discharge => executed (received r.file).history r.payment
  | .origin s => v s
  | .partialOffer s => v s

def move {p q : Paragraph} (e : p = q) (z : Setup p) (x : Output z) : Output (e ▸ z) :=
  by subst q; exact x

variable (rs : J → Record)
abbrev book := data (refs rs) (plan rs)

def assigned (vs : J → Side → Outcome) (s : Slot (refs rs)) :
    Option (Answer (refs rs) (book rs) s) :=
  some (move (num rs s).symm _ (answer (rs s.val.2.1) (vs s.val.2.1) (anchor rs s)))

def shared (vs : J → Side → Outcome) : ParagraphFields.Outcome (J × Field) (fun k => Value k.2) :=
  fun k => sheet (rs k.1) (vs k.1) k.2

theorem extend (vs : J → Side → Outcome) (j : J) (line : Line)
    (w : ParagraphFields.extendsReport (sheet (rs j) (vs j)) line) :
    ParagraphFields.extendsReport (shared rs vs)
      (fun k => if k.1 = j then line k.2 else none) := by
  rintro ⟨i,k⟩ x h
  by_cases e : i = j
  · subst i
    exact w _ _ (by simpa using h)
  · simp [e] at h

end Obligations.Audit.BookPayments
