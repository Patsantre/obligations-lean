import Audit.BookClaimPartialTests
namespace Obligations.Audit.BookClaimChannels
open BookClaimDivision BookClaimJournal
open BookClaimCession (original direct)
open BookPointLinks (paid)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 4000000

structure State where
  held : Amounts
  acquired : Nat

def State.atRow (s : State) (r : Row) : Amounts :=
  if original r.money then s.held else ⟨s.acquired,0⟩

def State.next (s : State) (r : Row) (x : Line) : State :=
  if original r.money then ⟨after s.held x,s.acquired⟩ else
    ⟨s.held,s.acquired-x.share.first⟩

def run (s : State) : List Row → Except Failure (List Line)
  | [] => .ok []
  | r::rs => match step (s.atRow r) r with
    | .error why => .error ⟨0,why⟩
    | .ok x => match run (s.next r x) rs with
      | .error z => .error ⟨z.row+1,z.reason⟩
      | .ok xs => .ok (x::xs)

def legal (s : State) : List Row → List Line → Prop
  | [],[] => True
  | r::rs,x::xs => lawful (s.atRow r) r x ∧ legal (s.next r x) rs xs
  | _,_ => False

def finish (s : State) : List Row → List Line → State
  | r::rs,x::xs => finish (s.next r x) rs xs
  | _,_ => s

variable (s : State) (rs : List Row) (ls : List Line)
theorem correct : run s rs = .ok ls ↔ legal s rs ls := by
  induction rs generalizing s ls with
  | nil => cases ls <;> simp [run,legal]
  | cons r rs ih =>
    rw [run]
    cases h : step (s.atRow r) r with
    | error why => cases ls <;> simp [legal,←BookClaimDivision.exact,h]
    | ok x =>
      simp only
      cases t : run (s.next r x) rs with
      | error why =>
        cases ls with
        | nil => simp [legal]
        | cons y ys =>
          simp only [legal,←BookClaimDivision.exact,h,Except.ok.injEq]
          constructor
          · intro a;contradiction
          rintro ⟨rfl,g⟩
          rw [←ih,t] at g
          contradiction
      | ok xs =>
        cases ls with
        | nil => simp [legal]
        | cons y ys =>
          simp only [legal,←BookClaimDivision.exact,h,Except.ok.injEq,List.cons.injEq]
          constructor
          · rintro ⟨rfl,rfl⟩;exact ⟨rfl,(ih ..).mp t⟩
          rintro ⟨rfl,g⟩
          exact ⟨rfl,Except.ok.inj (t.symm.trans ((ih ..).mpr g))⟩

def balanced :=
  let t := finish s rs ls
  t.held.first + paid original (portions rs ls) = s.held.first ∧
  t.acquired + paid direct (portions rs ls) = s.acquired ∧
  t.held.second + (sums ls).share.second = s.held.second ∧
  (sums ls).share.first + (sums ls).share.second + (sums ls).spare = incoming rs ∧
  paid original (portions rs ls) + paid direct (portions rs ls) = (sums ls).share.first

theorem conservation (h : legal s rs ls) : balanced s rs ls := by
  induction rs generalizing s ls with
  | nil =>
    cases ls <;> first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | contradiction
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,b,c⟩ := law_balance _ _ _ h.1
      have t := ih _ _ h.2
      unfold balanced at *
      cases v : original r.money <;>
        unfold original at v <;>
        simp only [original,State.atRow,State.next,v,Bool.false_eq_true,if_true,if_false,
          finish,portions,paid,direct,Bool.not_true,Bool.not_false,sums,incoming,after] at t a b ⊢ <;>
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end Obligations.Audit.BookClaimChannels
