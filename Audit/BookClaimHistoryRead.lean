import Audit.BookClaimHistoryRows
namespace Obligations.Audit.BookClaimHistoryRead
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows
variable (k z : Nat) (s : Timing) (law pact : Option Bool)

def snapshot (l : Ledger) (key : Key) (d : D) (cut : Nat) (rs : List Row) :=
  l.history key (day cut) (day 20) = .ok (finish (entered d rs) cut)

theorem read (pos : 0 < k) (le : z ≤ 29*k) :
    snapshot (ledger k z s law pact) main (base k) 20 (first k z) ∧
    snapshot (ledger k z s law pact) price (sale k) 20 (second k) ∧
    snapshot (ledger k z s law pact) main (base k) 11 (front k z) ∧
    snapshot (ledger k z s law pact) price (sale k) 11 [f k] ∧
    snapshot (ledger k z s law pact) reverseKey (duty reverseKey k (basisDay s)) 20 [] := by
  obtain ⟨p,q,v,w,e⟩ := picks k z s law pact pos le
  obtain ⟨a,b⟩ := paths k z pos le
  have h : Path (sale k) price [f k] (sale k).case [f k].eraseDups (entered (sale k) [f k]) := by
    unfold sale f
    postRows
  exact ⟨history (base k) _ _ _ _ _ rfl rfl rfl rfl rfl rfl p a,
    history (sale k) _ _ _ _ _ rfl rfl rfl rfl rfl rfl q (salePath k pos),
    history (base k) _ _ _ _ _ rfl rfl rfl rfl rfl rfl v b,
    history (sale k) _ _ _ _ _ rfl rfl rfl rfl rfl rfl w h,
    history (duty reverseKey k (basisDay s)) _ _ _ _ _ rfl rfl rfl rfl rfl rfl e (.nil _)⟩

end Obligations.Audit.BookClaimHistoryRead
