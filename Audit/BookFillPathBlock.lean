import Audit.BookFillDebtPath
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open ClaimTransfer DebtAssumption
variable {P : Type} [DecidableEq P]
variable (path : DebtPath P) (price : BookDeposit.Ledger P) (j : BookCash.Attempt String P)
local notation "U" => path.change
local notation "E" => path.estate
local notation "B" => path.running
local notation "D" => path.decision

inductive PathKey where | move | defence | act | heir | contract
  deriving DecidableEq

def pathRoot : PathKey → Paragraph
  | .move => ⟨.succession,11⟩
  | .defence => ⟨.succession,12⟩
  | .act => ⟨.succession,13⟩
  | .heir => ⟨.succession,14⟩
  | .contract => ⟨.succession,15⟩

def pathBlock (P : Type) [DecidableEq P] : Block PathKey where
  root := pathRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (pathRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .move => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .defence => ⟨String,P,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩
    | .act => ⟨String,P,Unit,inferInstance,inferInstance,inferInstance,String,PUnit.unit⟩
    | .heir => ⟨String,P,Unit,inferInstance,inferInstance,inferInstance,Nat,PUnit.unit⟩
    | .contract => ⟨String,P,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩

def pathRows : (pathBlock P).Source where
  cut i := match i with
    | .heir => (E).cut
    | .contract => snapshot price
    | _ => (U).cut
  known i := match i with
    | .heir => (E).known
    | .contract => snapshot price
    | _ => (U).known
  facts
    | .move => decisionInput path
    | .defence => defenceInput path
    | .act => actInput path
    | .heir => estateInput path
    | .contract => attemptInput price j

structure PathOK : Prop where
  positive : 0 < path.amount
  start : path.opening.before (U).signed = true
  clock : (U).known.before (U).cut = false
  distinct : path.debtor ≠ path.holder
  incoming : path.debtor ≠ (U).incoming
  different : path.holder ≠ (U).incoming
  consent : ∀ t, (U).consent = some t → t.before (U).signed = false
  posted : (pathFile path).atTime (U).cut (U).known = .ok (B,D)
  mode : (D).mode = .replacement
  time : (D).effective = some path.effective
  later : (U).cut.before (E).occurred = true
  occurred : (E).cut.before (E).occurred = false
  knowledge : (E).known.before (E).cut = false
  accepted : (E).accepted.before (E).occurred = false
  visible : (E).known.before (E).accepted = false
  creditor : (E).heir ≠ path.holder
  predecessor : (E).heir ≠ (U).incoming
  dated : ((E).payments ++ (E).other).all (fun y =>
    !y.time.before (E).occurred && !(E).cut.before y.time) = true
  fresh : BookWires.once (((U).journal.map ClaimTransfer.Entry.id) ++
    ((E).payments ++ (E).other).map BookCash.Paid.id) = true
  journal : (U).journal.all (fun e => e.right == path.id && path.opening.before e.time &&
    !(U).cut.before e.time) = true

structure AttemptOK : Prop where
  sides : price.buyer ≠ price.seller
  buyer : price.buyer ≠ j.incoming
  seller : price.seller ≠ j.incoming
  amount : 0 < j.quantity
  check : (attemptInput price j).book.check (snapshot price) (snapshot price) = .ok ()

end Obligations.Audit.BookFill
