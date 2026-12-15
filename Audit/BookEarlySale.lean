import Audit.BookRepriceTests
namespace Obligations.Audit.BookEarlySale
open Surety Surety.Change BookLife BookFill BookFill.ChargeTests BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Edit where
  face : Nat
  consent : Bool
  funded : 1100 ≤ face

def view (e : Edit) (t : Nat) := reading (tranche {}).initial (some (change e.face e.consent)) t t
def protectedFace (e : Edit) := min (view e 5).debtor.principal (view e 5).surety.principal

theorem terms (e : Edit) :
    (view e 5).debtor.principal = e.face ∧
    protectedFace e = if e.consent then e.face else min e.face 2100 := by
  obtain ⟨face,consent,paid⟩ := e
  cases consent <;> simp [protectedFace,view,reading,change,tranche,Bounds.includes,
    Option.any,Option.getD,firstDate] <;> split <;> simp_all <;> omega

def revised (n : Nat) : PostedPayments String String :=
  let loan : Security.Installments String String :=
    {cappedOut.file.loan with principal := n, schedule := [⟨1,n⟩], accountsForPrincipal := by simp}
  {cappedOut with file := {cappedOut.file with loan := loan}}

def before (e : Edit) (t : Nat) := if t < 3 then cappedOut else revised (view e t).debtor.principal
def pool (e : Edit) : Balances := ⟨e.face-1100,1000⟩

theorem snapshot (e : Edit) :
    accounts (before e 2) 2 = both ∧ accounts (before e 5) 5 = pool e := by
  refine ⟨rfl,?_⟩
  unfold before
  rw [(terms e).1]
  rfl

theorem frozen (e : Edit) :
    (∃ b, accounts (before e 2) 2 = b ∧ accounts (before e 5) 5 = b) ↔ e.face = 2100 := by
  rw [(snapshot e).1,(snapshot e).2]
  constructor
  · rintro ⟨b,rfl,h⟩
    have a : e.face - 1100 = 1000 := congrArg Balances.originalCreditor h
    omega
  · intro h
    exact ⟨both,rfl,by simp [pool,h,both]⟩

def allocation (e : Edit) (cash : Nat) : Distribution :=
  let left := e.face - 1100
  ⟨min cash left,min 1000 (cash-left),cash-(left+1000),⟨left-cash,1000-(cash-left)⟩⟩

theorem split (e : Edit) (cash : Nat) (t : BookReadings.Terms) :
    (accounts (before e 5) 5).distribute cash (choose sarbash t .priority) = .ok (allocation e cash) := by
  rw [(snapshot e).2]
  change (pool e).distribute cash .originalFirst = _
  unfold Balances.distribute
  dsimp [pool,allocation]
  split
  · omega
  simp [pure,Except.pure,bind,Except.bind]
  all_goals omega

def post (e : Edit) (cash : Nat) := receive (before e 5) 5 (allocation e cash)
def ledger (e : Edit) (cash t : Nat) := if t < 5 then before e t else post e cash

theorem settled (e : Edit) (cash : Nat) :
    (ledger e cash 5).file.balances 5 = .ok (allocation e cash).remaining := by
  change (post e cash).file.balances 5 = _
  rw [accounts_exact _ _ (by rfl) (by rfl)]
  unfold post
  rw [accounts_move,(snapshot e).2]
  simp [pool,allocation]
  all_goals omega

theorem total (e : Edit) (cash : Nat) :
    let a := allocation e cash
    a.toCreditor + a.toSurety + a.surplus = cash ∧
    a.remaining.originalCreditor + a.remaining.surety + cash = e.face - 100 + a.surplus := by
  have := e.funded
  dsimp [allocation]
  omega

end Obligations.Audit.BookEarlySale
