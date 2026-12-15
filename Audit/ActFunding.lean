import Audit.ActPaymentClaims
import Audit.ReturnCapacity

/- Реконструкция. Внешний номер дела и номер локальной проводки
отделены от номера банковской операции. -/
namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

structure Part (K P A : Type) where
  alias : A
  row : Receipt K P

structure Wire (K P A : Type) where
  id : K
  unit : K
  sent : Moment
  known : Moment
  amount : Nat
  parts : List (Part K P A)

def cost (p : Part K P A) := p.row.amount
def financial : Credit K → Bool
  | .paidPenalty | .paidDamages => true
  | _ => false

variable (resolve : A → I) (a : Case K P I T)

def fits (w : Wire K P A) (p : Part K P A) : Bool :=
  let f := (a.history.src (resolve p.alias)).file
  financial p.row.credit && p.row.ref == f.ref && p.row.currency == f.market.currency &&
  p.row.currency == w.unit && p.row.when == w.sent && p.row.known == w.known &&
  !w.sent.before f.ref.occurred

def check : List (Wire K P A) → Bool
  | [] => true
  | w :: ws => !ws.any (fun v => v.id == w.id) && !w.known.before w.sent &&
    decide (sum cost w.parts ≤ w.amount) && w.parts.all (fits resolve a w) && check ws

def wires (ws : List (Wire K P A)) :=
  ws.filter fun w => !a.cut.before w.sent && !a.knownThrough.before w.known

def select (i : I) (d : Observation) (c : Credit K) (ps : List (Part K P A)) :=
  (ps.filter fun p => decide (resolve p.alias = i) && !d.cut.before p.row.when &&
    !d.known.before p.row.known && p.row.credit == c).map Part.row

def parts (ws : List (Wire K P A)) := ws.bind Wire.parts

def matched {X : Type} [DecidableEq X] : List X → List X → Bool
  | [],ys => ys.isEmpty
  | x :: xs,ys => decide (x ∈ ys) && matched xs (ys.erase x)

def aligns (f : File K P) (d : Observation) (ps : List (Part K P A)) (i : I) (c : Credit K) :=
  match f.entries d.cut d.known (· == c) with
  | .error _ => false
  | .ok rs => matched rs (select resolve i d c ps)

def balanced (ws : List (Wire K P A)) (i : I) (t : T) : Bool :=
  let f := (file a i t).file
  let d := dates a i t
  let ps := parts (wires a ws)
  aligns resolve f d ps i .paidPenalty && aligns resolve f d ps i .paidDamages

def index (p : Part K P A) := (resolve p.alias,p.row.id)

def unique {X : Type} [DecidableEq X] : List X → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && unique xs

def clean (ws : List (Wire K P A)) :=
  unique ((parts (wires a ws)).map (index resolve))

def separate :=
  ∀ i j, (a.history.src i).file.ref = (a.history.src j).file.ref → i = j

def sound (ws : List (Wire K P A)) :=
  valid a ∧ check resolve a (wires a ws) = true ∧
  (∀ i t, balanced resolve a ws i t = true) ∧ clean resolve a ws = true ∧ separate a

end Obligations.Audit.ActFunding
