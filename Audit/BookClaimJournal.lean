import Audit.BookClaimDivision
namespace Obligations.Audit.BookClaimJournal
open PaymentAllocation BookClaimDivision
open BookPointLinks (Receipt)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Failure where
  row : Nat
  reason : Problem
  deriving DecidableEq

def run (b : Amounts) : List Row → Except Failure (List Line)
  | [] => .ok []
  | r::rs => match step b r with
    | .error why => .error ⟨0,why⟩
    | .ok x => match run (after b x) rs with
      | .error z => .error ⟨z.row+1,z.reason⟩
      | .ok xs => .ok (x::xs)

def follows (b : Amounts) : List Row → List Line → Prop
  | [],[] => True
  | r::rs,x::xs => lawful b r x ∧ follows (after b x) rs xs
  | _,_ => False

def checked (b : Amounts) : List Row → List Line → Prop
  | [],[] => True
  | r::rs,x::xs => registered b r x ∧ reasoning b r x ∧ checked (after b x) rs xs
  | _,_ => False

variable (b : Amounts) (rs : List Row) (xs : List Line)
theorem run_iff : run b rs = .ok xs ↔ follows b rs xs := by
  induction rs generalizing b xs with
  | nil => cases xs <;> simp [run,follows]
  | cons r rs ih =>
    rw [run]
    cases e : step b r with
    | error why =>
      cases xs <;> simp [follows,←BookClaimDivision.exact,e]
    | ok x =>
      simp only
      cases u : run (after b x) rs with
      | error why =>
        cases xs with
        | nil => simp [follows]
        | cons z zs =>
          simp only [follows,←BookClaimDivision.exact,e,Except.ok.injEq]
          constructor
          · intro h; contradiction
          rintro ⟨rfl,f⟩
          rw [←ih,u] at f
          contradiction
      | ok ys =>
        cases xs with
        | nil => simp [follows]
        | cons z zs =>
          simp only [follows,←BookClaimDivision.exact,e,Except.ok.injEq,List.cons.injEq]
          constructor
          · rintro ⟨rfl,rfl⟩; exact ⟨rfl,(ih ..).mp u⟩
          rintro ⟨rfl,f⟩
          exact ⟨rfl,Except.ok.inj (u.symm.trans ((ih ..).mpr f))⟩

theorem certify (h : follows b rs xs) : checked b rs xs := by
  induction rs generalizing b xs with
  | nil => cases xs <;> first | trivial | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,f⟩ := h
      exact ⟨(BookClaimDivision.read _ _ _ ((BookClaimDivision.exact ..).mpr a)).2,
        reasons _ _ _ a,ih _ _ f⟩

def final (b : Amounts) : List Line → Amounts
  | [] => b
  | x::xs => final (after b x) xs

def sums : List Line → Line
  | [] => ⟨⟨0,0⟩,0⟩
  | x::xs =>
    let y := sums xs
    ⟨⟨x.share.first+y.share.first,x.share.second+y.share.second⟩,x.spare+y.spare⟩

def incoming : List Row → Nat
  | [] => 0
  | r::rs => r.money.amount + incoming rs

def balanced :=
  (final b xs).first + (sums xs).share.first = b.first ∧
  (final b xs).second + (sums xs).share.second = b.second ∧
  (sums xs).share.total + (sums xs).spare = incoming rs

theorem conservation (h : follows b rs xs) : balanced b rs xs := by
  induction rs generalizing b xs with
  | nil => cases xs <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,t⟩ := h
      have eq := law_balance _ _ _ a
      have recd := ih _ _ t
      simp only [balanced,final,sums,incoming,Amounts.total] at recd ⊢
      omega

def portions : List Row → List Line → List Receipt
  | r::tail,x::ys => {r.money with amount := x.share.first}::portions tail ys
  | _,_ => []

theorem stable_ids (h : follows b rs xs) :
    (portions rs xs).map Receipt.id = rs.map (fun r => r.money.id) := by
  induction rs generalizing b xs with
  | nil => cases xs <;> rfl
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [portions,List.map,ih _ _ h.2]

def firstFailure (b : Amounts) : List Row → Nat → Problem → Prop
  | [],_,_ => False
  | r::_,0,why => step b r = .error why
  | r::tail,i+1,why => ∃ x, lawful b r x ∧ firstFailure (after b x) tail i why

theorem failure (i : Nat) (why : Problem) :
    run b rs = .error ⟨i,why⟩ ↔ firstFailure b rs i why := by
  induction rs generalizing b i with
  | nil => simp [run,firstFailure]
  | cons r rs ih =>
    rw [run]
    cases e : step b r with
    | error p => cases i <;> simp [firstFailure,←BookClaimDivision.exact,e]
    | ok x =>
      simp only
      cases i with
      | zero =>
        cases run (after b x) rs with
        | error z => simp [firstFailure,e]
        | ok zs => simp [firstFailure,e]
      | succ i =>
        rw [firstFailure]
        simp only [←BookClaimDivision.exact,e,Except.ok.injEq,exists_eq_left,←ih]
        cases u : run (after b x) rs with
        | error z => cases z; simp [u]
        | ok zs => simp [u]

end Obligations.Audit.BookClaimJournal
