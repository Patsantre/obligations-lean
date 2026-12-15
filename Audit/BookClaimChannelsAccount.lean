import Audit.BookClaimChannelsSplit
namespace Obligations.Audit.BookClaimChannelsAccount
open BookClaimChannels BookClaimDivision BookClaimPartial BookClaimPartialLots
open BookClaimCession (original direct Letter deal)
open BookPointLinks (paid Receipt)
open BookClaimJournal (portions)
set_option maxHeartbeats 5000000

variable (buyer : String) (n : Letter)
def informed (rs : List Row) :=
  ∀ r ∈ rs, n.state (deal buyer) r.money.whenPaid = .ok .effective ∧
    (original r.money = true ∨ r.money.recipient = buyer)

theorem effective (rs : List Row) (ls : List Line) (ok : informed buyer n rs) :
    (∀ p ∈ portions rs ls, supported buyer n p = true) ∧
    paid (early buyer n) (portions rs ls) = 0 := by
  induction rs generalizing ls with
  | nil => cases ls <;> simp [portions,paid]
  | cons r rs ih =>
    cases ls with
    | nil => simp [portions,paid]
    | cons x xs =>
      obtain ⟨a,b⟩ := ok r (List.mem_cons_self ..)
      obtain ⟨u,v⟩ := ih xs (fun q h => ok q (List.mem_cons_of_mem _ h))
      rw [portions,List.forall_mem_cons,paid,v]
      refine ⟨⟨?_,u⟩,?_⟩
      · change supported buyer n r.money = true
        simp [supported,a,b]
      have no : early buyer n {r.money with amount := x.share.first} = false := by
        change early buyer n r.money = false
        simp [early,a]
      simp [no]

def state (face part other : Nat) : State := ⟨⟨face-part,other⟩,part⟩

variable (face part other : Nat) (rs : List Row) (ls : List Line)

def matched (z : Nat) :=
  let t := finish (state face part other) rs ls
  ∃ l, feasible buyer n (start buyer face part) (portions rs ls) z l ∧
    l.retained = t.held.first ∧ l.holderBalance = t.acquired ∧
    l.remaining = t.held.first + t.acquired ∧ l.otherUnapplied = 0

theorem match_iff (le : part ≤ face) (ok : informed buyer n rs)
    (h : legal (state face part other) rs ls) (z : Nat) :
    matched buyer n face part other rs ls z ↔ z = 0 := by
  obtain ⟨valid,no⟩ := effective buyer n rs ls ok
  have range := BookClaimPartialLots.range buyer n (portions rs ls) part z le
  obtain ⟨a,b,_⟩ := conservation _ _ _ h
  simp only [state] at a b
  constructor
  · rintro ⟨l,g,_⟩
    have high := (range.mp ⟨l,g⟩).2.2.2
    rw [upper,no] at high
    omega
  intro zero
  obtain ⟨l,g⟩ := range.mpr ⟨valid,by omega,by unfold lower;omega,by omega⟩
  obtain ⟨x,y,u,_⟩ := BookClaimPartial.final _ _ _ _ _ _ ((iff_trace ..).mp g)
  have bal : l.retained + l.holderBalance = l.remaining := Nat.add_sub_of_le l.withinRemaining
  change _ = face-part+z at x
  change _ = face-(face-part) at y
  rw [Nat.sub_sub_self le] at y
  simp only [matched,state]
  exact ⟨l,g,by omega,by omega,by omega,u⟩

end Obligations.Audit.BookClaimChannelsAccount
