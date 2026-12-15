import Audit.BookSemanticHistory
namespace Obligations.Audit.BookSemantic
open BookUnified BookBeneficiary Consistency
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Facts where
  part : Bool
  objected : Bool
  intact : Bool
  yes : Bool
  seq : Sequence
  rows : List Point

structure Allocation where
  delta : Int
  share : Nat → Nat

inductive Rule where | record (r : Point) | initial | fullPayment | split

inductive Claim where | principal (reimbursed : Nat) | combined

def value (o : Allocation) : Claim → Int
  | .principal n => o.share n
  | .combined => o.delta + o.share contribution

abbrev Input := Assessment Facts BookCoercion.Reading

def applicable (a : Input) : Rule → Claim → Int → Prop
  | .record r, c, v => r ∈ a.history.rows ∧ c = .principal r.reimbursed ∧ v = r.attributable
  | .initial, c, v => c = .principal 0 ∧ v = 0
  | .fullPayment, c, v => c = .principal 450 ∧ v = 50
  | .split, c, v => c = .combined ∧ v = 50

def feasible (a : Input) (o : Allocation) :=
  let z := a.history
  BookCoercion.verified a.reading z.part z.objected z.intact z.yes z.seq o.delta ∧
  BookBankGap.fits BookBankGap.actual (some o.delta) (assigned 50 (o.share contribution))
    (BookBankGap.result BookBankGap.actual false) ∧
  BookBridge.funded .full [] (dossier z.rows o.delta) contribution 0 ∧
  consistent 450 50 [] o.share

def model : Model Facts BookCoercion.Reading Rule Claim Int Allocation where
  admissible a := a.cut = BookBankGap.actual.cut ∧ a.knownThrough = BookBankGap.actual.known ∧
    Trace ⟨0,0⟩ a.history.rows
  possible := feasible
  derives := applicable
  satisfies o c v := value o c = v
  gap a c := ∃ x y, feasible a x ∧ feasible a y ∧
    (∀ n k v, applicable a n k v → value x k = v ∧ value y k = v) ∧ value x c ≠ value y c

def witness (xs : List Point) : Allocation :=
  ⟨answer xs,lower (anchors 450 50 xs)⟩
end Obligations.Audit.BookSemantic
