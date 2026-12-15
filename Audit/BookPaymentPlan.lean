import Audit.BookPayments

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PartialPerformanceConsistency (Outcome)
open LocalVariants (validUse)
variable {J : Type} [DecidableEq J]

structure Record where
  file : File
  payment : Payment file
  run : post file = .ok payment

def component (x : Amounts) : Side → Nat
  | .first => x.first
  | .second => x.second

def offer (r : Record) (s : Side) : Assessment PartialPerformanceConsistency.History Unit :=
  let f := r.file
  let proposed := component r.payment.shares s
  ⟨⟨f.basis s,⟨component f.payment.balances s,proposed⟩⟩,f.cut,f.known,()⟩

inductive Tag where
  | timing | allocation | discharge | origin (s : Side) | partialOffer (s : Side)
  deriving DecidableEq

def paragraph : Tag → Paragraph
  | .timing => ⟨.performance,7⟩
  | .allocation => ⟨.performance,14⟩
  | .discharge => ⟨.termination,1⟩
  | .origin _ => ⟨.notion,1⟩
  | .partialOffer _ => ⟨.performance,4⟩

def side : Tag → Option Side
  | .origin s | .partialOffer s => some s
  | _ => none

inductive Field where
  | credited (s : Side)
  | closing (s : Side)
  | excess
  | refusal (s : Side)
  deriving DecidableEq

def Value : Field → Type
  | .refusal _ => Outcome
  | _ => Nat

abbrev Line := ParagraphFields.Report Field Value
abbrev Sheet := ParagraphFields.Outcome Field Value

def shares (r : Record) (x : Amounts) : Line
  | .credited s => some (component x s)
  | .closing s => some (component r.file.payment.balances s - component x s)
  | .excess => some (r.file.payment.paid - x.total)
  | .refusal _ => none

def settled (r : Record) (x : Account → Nat) : Line
  | .credited s => some (component r.file.payment.balances s - x (.debt s))
  | .closing s => some (x (.debt s))
  | .excess => some (x .unapplied)
  | .refusal _ => none

def offered (r : Record) (s : Side) (x : Outcome) : Line
  | .credited i => if s = i then some (offer r s).history.offer.offered else none
  | .refusal i => if s = i then some x else none
  | _ => none

variable (rs : J → Record)
def refs (i : J × Tag) : Reference J (Option Side) :=
  ⟨paragraph i.2,i.1,side i.2,(rs i.1).file.cut,(rs i.1).file.known⟩

structure Setup (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : (instanceAt p args).History

def anchor (s : Slot (refs rs)) : Tag :=
  match (number (refs rs) s) with
  | ⟨.performance,⟨7,_⟩⟩ => .timing
  | ⟨.performance,⟨14,_⟩⟩ => .allocation
  | ⟨.termination,⟨1,_⟩⟩ => .discharge
  | _ => .origin (s.val.2.2.1.getD .first)

theorem num (s : Slot (refs rs)) :
    number (refs rs) s = paragraph (anchor rs s) := by
  obtain ⟨k,⟨j,i⟩,h⟩ := s
  subst k
  cases i <;> rfl

def sourceData (r : Record) : (i : Tag) → Setup (paragraph i)
  | .timing => ⟨PUnit.unit,(dated r.file).history⟩
  | .allocation => ⟨PUnit.unit,(net r.file).history⟩
  | .discharge => ⟨PUnit.unit,(received r.file).history⟩
  | .origin s => ⟨PUnit.unit,(offer r s).history⟩
  | .partialOffer s => ⟨PUnit.unit,(offer r s).history⟩

def setup (s : Slot (refs rs)) : Setup (number (refs rs) s) :=
  (num rs s).symm ▸ sourceData (rs s.val.2.1) (anchor rs s)

def plan : Plan (refs rs) Unit (J × Field) (fun k => Value k.2) where
  args s := (setup rs s).args
  facts s _ := (setup rs s).facts
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true
  write i := by
    obtain ⟨j,t⟩ := i
    cases t with
    | timing | allocation => exact fun x k => if k.1 = j then shares (rs j) x k.2 else none
    | discharge => exact fun x k => if k.1 = j then settled (rs j) x k.2 else none
    | origin s | partialOffer s => exact fun x k => if k.1 = j then offered (rs j) s x k.2 else none

end Obligations.Audit.BookPayments
