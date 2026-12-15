import Audit.BookClaimMixedDate
namespace Obligations.Audit.BookClaimMixedRun
open BookClaimMixed BookClaimMixedLedger BookClaimDivision BookClaimJournal
open BookClaimCession (Letter)
open BookClaimChannelsAccount (informed)
open BookClaimChannels (finish)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 5000000

inductive Problem where
  | address | allocation | prior (why : Failure) | later (why : Failure)
  deriving DecidableEq

structure Book where
  rs : List Row
  us : List Row
  xs : List Line
  ys : List Line

variable (buyer : String) (n : Letter) (b : Amounts) (a : Nat) (rows : List Row) (z : Nat)
def solve : Except Problem Book :=
  match BookClaimMixedDate.split buyer n rows with
  | none => .error .address
  | some (rs,us) =>
    match run b rs with
    | .error why => .error (.prior why)
    | .ok xs =>
      if z ≤ (sums xs).share.first ∧ z ≤ a ∧ (sums xs).share.first ≤ b.first-a+z then
        match BookClaimChannels.run (cut b a z xs) us with
        | .error why => .error (.later why)
        | .ok ys => .ok ⟨rs,us,xs,ys⟩
      else .error .allocation

def audit (m : Book) :=
  rows = m.rs ++ m.us ∧ prior buyer n m.rs ∧ informed buyer n m.us ∧
  follows b m.rs m.xs ∧
  BookClaimChannelsSplit.two (cut b a z m.xs) m.us m.ys ∧
  agrees buyer n b a z (finish (cut b a z m.xs) m.us m.ys) (slips m.rs m.us m.xs m.ys) ∧
  totals b a z m.rs m.us m.xs m.ys

theorem exact (le : a ≤ b.first) (m : Book) :
    solve buyer n b a rows z = .ok m ↔ audit buyer n b a rows z m := by
  constructor
  · unfold solve
    intro eq
    split at eq
    · contradiction
    rename_i rs us d
    obtain ⟨eqn,v,w⟩ := (BookClaimMixedDate.split_iff ..).mp d
    split at eq
    · contradiction
    rename_i xs p
    have hp := (run_iff ..).mp p
    split at eq
    · rename_i h
      split at eq
      · contradiction
      rename_i ys q
      have hq := (BookClaimChannels.correct ..).mp q
      cases eq
      exact ⟨eqn,v,w,hp,(BookClaimChannelsSplit.split_iff ..).mp hq,
        (ledger _ _ _ _ _ _ _ _ _ le hp v w hq).mpr h,
        balance _ _ _ _ _ _ _ _ _ le hp v w hq h⟩
    contradiction
  rintro ⟨eqn,v,w,p,t,u,_⟩
  have q := (BookClaimChannelsSplit.split_iff ..).mpr t
  have h := (ledger _ _ _ _ _ _ _ _ _ le p v w q).mp u
  have d := (BookClaimMixedDate.split_iff buyer n rows m.rs m.us).mpr ⟨eqn,v,w⟩
  rw [solve,d]
  simp only [(run_iff ..).mpr p,if_pos (show _ ∧ _ ∧ _ from h),
    (BookClaimChannels.correct ..).mpr q]

theorem unique (le : a ≤ b.first) (m l : Book)
    (h : audit buyer n b a rows z m) (g : audit buyer n b a rows z l) : m = l :=
  Except.ok.inj (((exact _ _ _ _ _ _ le _).mpr h).symm.trans ((exact _ _ _ _ _ _ le _).mpr g))

end Obligations.Audit.BookClaimMixedRun
