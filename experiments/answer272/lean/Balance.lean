import Wide
import Narrow

/-! Независимая спецификация проводок четырёх форм.
Предел исходного обязательства и величина платежа задаются первичными
фактами. Признания уступки, суммы зачёта и остатка среди предпосылок нет. -/
namespace Ledger.Balance
open Allocation Narrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Перешедшая часть не превышает долга и разрешённого объёма.
Используется меньший предел. После зачёта исчерпан долг или лимит.
Нулевое событие не порождает проводок. -/
def Accounts (proper : Bool) (paid offered limit available : Nat) (r : Row) : Prop :=
  ∃ assigned used old new counter totalDue events legs,
    r = [bit proper,assigned,used,old,new,counter,totalDue,events,legs] ∧
    assigned ≤ offered ∧ (assigned = offered ∨ old = 0) ∧
    paid + assigned + old = 100 ∧ new + used = assigned ∧
    counter + used = available ∧ totalDue = old + new ∧
    used ≤ limit ∧ (used = limit ∨ new = 0 ∨ counter = 0) ∧
    ((used = 0 ∧ events = 0) ∨ (0 < used ∧ events = 1)) ∧ legs = 2 * events

def transfer (paid offered : Nat) := min (100-paid) offered
def consumed (paid offered limit available : Nat) :=
  min (transfer paid offered) (min limit available)
def booked (proper : Bool) (paid offered limit available : Nat) : Row :=
  let a := transfer paid offered
  let b := consumed paid offered limit available
  let n := bit (0 < b)
  [bit proper,a,b,100-paid-a,a-b,available-b,(100-paid-a)+(a-b),n,2*n]

theorem first_cut (paid offer a old : Nat) (h : paid ≤ 100) :
    (a ≤ offer ∧ (a = offer ∨ old = 0) ∧ paid + a + old = 100) ↔
    (a = transfer paid offer ∧ old = 100 - paid - a) := by
  unfold transfer
  omega

theorem second_cut (x lim av b d e : Nat) :
    (d + b = x ∧ e + b = av ∧ b ≤ lim ∧ (b = lim ∨ d = 0 ∨ e = 0)) ↔
    (b = min x (min lim av) ∧ d = x - b ∧ e = av - b) := by omega

theorem frequency (b n : Nat) :
    ((b = 0 ∧ n = 0) ∨ (0 < b ∧ n = 1)) ↔ n = bit (0 < b) := by
  by_cases z : b = 0
  · simp [z,bit]
  · simp [z,bit,show 0 < b by omega]

theorem account_iff (prop : Bool) (paid offer lim av : Nat) (p : paid ≤ 100) (r : Row) :
    Accounts prop paid offer lim av r ↔ r = booked prop paid offer lim av := by
  let a := transfer paid offer
  let b := consumed paid offer lim av
  constructor
  · rintro ⟨x,y,c,d,e,t,n,k,rfl,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    obtain ⟨hx,hc⟩ := (first_cut paid offer x c p).mp ⟨h1,h2,h3⟩
    obtain ⟨hy,hd,he⟩ := (second_cut x lim av y d e).mp ⟨h4,h5,h7,h8⟩
    have hn := (frequency y n).mp h9
    rw [h10,h6,hn,hc,hd,he,hy,hx]
    rfl
  · rintro rfl
    obtain ⟨h1,h2,h3⟩ := (first_cut paid offer a (100-paid-a) p).mpr ⟨rfl,rfl⟩
    obtain ⟨h4,h5,h7,h8⟩ := (second_cut a lim av b (a-b) (av-b)).mpr ⟨rfl,rfl,rfl⟩
    exact ⟨a,b,100-paid-a,a-b,av-b,(100-paid-a)+(a-b),bit (0 < b),2*bit (0 < b),
      rfl,h1,h2,h3,h4,h5,rfl,h7,h8,(frequency b _).mpr rfl,rfl⟩

theorem limit_eq (use : Bool) (lim av : Nat) :
    put use (min lim av) = min (put use lim) av := by cases use <;> simp [put]

theorem settlement_iff (prop may use : Bool) (paid part lim av : Nat)
    (p : paid ≤ 100) (r : Row) :
    Licensed (settlement prop may use paid part lim av) r ↔
      Accounts prop paid (put may part) (put use lim) av r := by
  rw [account_iff _ _ _ _ _ p]
  unfold settlement
  simp only [limit_eq,singleton_iff]
  rfl

theorem accurate (prop may use : Bool) (paid part lim av : Nat)
    (p : paid ≤ 100) (s : Sheet) :
    valid (settlement prop may use paid part lim av) s = true ↔
    ∀ r, r ∈ s ↔ Accounts prop paid (put may part) (put use lim) av r := by
  simp only [criterion,Exact,settlement_iff _ _ _ _ _ _ _ p]

theorem not_twice (p : Bool) (paid offer lim av a b c d e t n k : Nat)
    (h : Accounts p paid offer lim av [bit p,a,b,c,d,e,t,n,k]) :
    paid + t + b = 100 ∧ e + b = av ∧ n ≤ 1 ∧ k = 2*n := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,_,_,_,_,_,_,_,_,_,_⟩ := h
  simp only [List.cons.injEq] at eq
  omega

theorem applied257 (t : Time) (cap part paid : Nat) (hp : paid ≤ 100) (s : Sheet) :
    accepts (factsP257 t cap part paid askP257) s = true ↔
      ∀ r, r ∈ s ↔ Accounts true paid part cap 50 r :=
  accurate true true true paid part cap 50 hp s

theorem applied171 (t : Time) (who basis msg : Nat) (s : Sheet) :
    let binds := on msg && (who == 20 || who == 30)
    let use := !binds || before basis 10
    accepts (factsP171 t who basis msg askP171) s = true ↔
      ∀ r, r ∈ s ↔ Accounts true 10 60 (put use 40) 50 r :=
  accurate true true _ 10 60 40 50 (by decide) s

theorem applied177 (t : Time) (law special clause consent : Nat) (s : Sheet) :
    let title := off law && (off special || on consent)
    let proper := title && (off clause || on consent)
    accepts (factsP177 t law special clause consent askP177) s = true ↔
    ∀ r, r ∈ s ↔ Accounts proper 10 (put title 60) (put title 40) 50 r :=
  accurate _ _ _ 10 60 40 50 (by decide) s

end Ledger.Balance
