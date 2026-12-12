import Audit.EpisodeSource
import Audit.SharedRateCalendar

namespace Obligations.Audit.ClaimCalendar
open EpisodeSource Damages.DefaultInterest
open CurrencyClause (Nominal)

structure Calendar (K : Type) where
  ruble : K
  depositsFrom : Nat
  keyFrom : Nat
  year : Nat → InterestForUse.Year
  keyRate : Nat → Option Nominal
  deposits : K → Nat → Option Nominal

variable {K P : Type} [DecidableEq K] (d : Source K P)
def account := d.interest.account
def rates := (account d).rates
def first := d.claim.ref.occurred.day
def last := d.archive.completeThrough.day
def covers (n : Nat) := first d ≤ n ∧ n ≤ last d
instance (n : Nat) : Decidable (covers d n) := by unfold covers; infer_instance

/-- Общая часть календаря. Для ранних периодов и особых условий
квалификация ставки и делителя остаётся в материалах каждого дела. -/
def Fits (c : Calendar K) :=
  (account d).currency = c.ruble ∧ (rates d).ruble = c.ruble ∧
  (rates d).depositsFrom = c.depositsFrom ∧ (rates d).keyFrom = c.keyFrom ∧
  ∀ n, covers d n →
    (rates d).year n = c.year n ∧
    (c.keyFrom ≤ n → (rates d).keyRate n = c.keyRate n) ∧
    (c.depositsFrom ≤ n → n < c.keyFrom →
      (rates d).deposits (account d).district c.ruble n = c.deposits (account d).district n)

def withCalendar (c : Calendar K) : Account K P :=
  {account d with rates := {rates d with
    ruble := c.ruble, depositsFrom := c.depositsFrom, keyFrom := c.keyFrom,
    year := c.year, keyRate := c.keyRate,
    deposits := fun district _ n => c.deposits district n}}

theorem ordinary (c : Calendar K) (fit : Fits d c) (n : Nat) (atDay : covers d n) :
    (rates d).ordinary (account d).district (account d).currency n =
      (withCalendar d c).rates.ordinary (account d).district (account d).currency n := by
  obtain ⟨currency,ruble,start,finish,all⟩ := fit
  obtain ⟨_,key,deposit⟩ := all n atDay
  simp only [Rates.ordinary,withCalendar,currency,ruble,start,finish]
  by_cases early : n < c.depositsFrom
  · simp [early]
  by_cases middle : n < c.keyFrom
  · simp [early,middle,deposit (Nat.le_of_not_gt early) middle]
  · simp [early,middle,key (Nat.le_of_not_gt middle)]

theorem charge (c : Calendar K) (fit : Fits d c) (n base : Nat) (atDay : covers d n)
    (ordinaryOnly : Bool) :
    (account d).charge n base ordinaryOnly = (withCalendar d c).charge n base ordinaryOnly := by
  have rate := ordinary d c fit n atDay
  have daily (v : Nominal) : (rates d).daily n base v = (withCalendar d c).rates.daily n base v := by
    simp only [Rates.daily,withCalendar,fit.2.2.1,(fit.2.2.2.2 n atDay).1]
  unfold Account.charge
  change (account d).rates.ordinary _ _ _ = _ at rate
  simp only [withCalendar] at rate ⊢
  simp only [withCalendar,rates] at daily
  simp only [rates,rate,daily]

variable (e : Source K P)

def agrees (n : Nat) :=
  (rates d).year n = (rates e).year n ∧
  ((rates d).keyFrom ≤ n → (rates d).keyRate n = (rates e).keyRate n) ∧
  ((rates d).depositsFrom ≤ n → n < (rates d).keyFrom →
    (account d).district = (account e).district →
      (rates d).deposits (account d).district (rates d).ruble n =
      (rates e).deposits (account e).district (rates d).ruble n)

instance (n : Nat) : Decidable (agrees d e n) := by unfold agrees; infer_instance

def scan (start : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (agrees d e (start+k)) && scan start k

theorem scan_iff (start len : Nat) :
    scan d e start len = true ↔ ∀ n, start ≤ n → n < start+len → agrees d e n := by
  induction len with
  | zero => simp [scan]; intros; omega
  | succ k ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨endDay,all⟩ n lo hi
      by_cases lastDay : n = start+k
      · exact lastDay.symm ▸ endDay
      · exact all n lo (by omega)
    · intro all
      exact ⟨all _ (by omega) (by omega),fun n lo hi => all n lo (by omega)⟩

def test (rub : K) :=
  (account d).currency = rub ∧ (account e).currency = rub ∧
  (rates d).ruble = rub ∧ (rates e).ruble = rub ∧
  (rates d).depositsFrom = (rates e).depositsFrom ∧ (rates d).keyFrom = (rates e).keyFrom ∧
  scan d e (max (first d) (first e)) (min (last d) (last e) + 1 - max (first d) (first e)) = true

instance (rub : K) : Decidable (test d e rub) := by unfold test; infer_instance

private theorem overlap :
    scan d e (max (first d) (first e)) (min (last d) (last e) + 1 - max (first d) (first e)) = true ↔
      ∀ n, covers d n → covers e n → agrees d e n := by
  rw [scan_iff]
  unfold covers
  exact ⟨fun h n a b => h n (by omega) (by omega),fun h n a b => h n (by omega) (by omega)⟩

def merge (rub : K) : Calendar K where
  ruble := rub
  depositsFrom := (rates d).depositsFrom
  keyFrom := (rates d).keyFrom
  year n := if covers d n then (rates d).year n else (rates e).year n
  keyRate n := if covers d n then (rates d).keyRate n else (rates e).keyRate n
  deposits district n := if covers d n ∧ district = (account d).district then
    (rates d).deposits district rub n else (rates e).deposits district rub n

theorem merged (rub : K) (ok : test d e rub) : Fits d (merge d e rub) ∧ Fits e (merge d e rub) := by
  obtain ⟨a,b,r,s,start,stop,check⟩ := ok
  constructor
  · exact ⟨a,r,rfl,rfl,fun n h => by simp [merge,h]⟩
  · refine ⟨b,s,start.symm,stop.symm,?_⟩
    intro n within
    by_cases h : covers d n
    · obtain ⟨year,key,dep⟩ := (overlap d e).mp check n h within
      rw [r] at dep
      simp only [merge,h,if_true,true_and]
      refine ⟨year.symm,fun l => (key l).symm,?_⟩
      intro l u
      split
      · rename_i eq
        simpa [eq] using (dep l u eq.symm).symm
      · rfl
    · simp [merge,h]

theorem test_iff (rub : K) :
    test d e rub ↔ ∃ c, c.ruble = rub ∧ Fits d c ∧ Fits e c := by
  constructor
  · exact fun ok => ⟨merge d e rub,rfl,merged d e rub ok⟩
  · rintro ⟨c,rfl,⟨a,r,l,u,x⟩,b,s,m,v,y⟩
    refine ⟨a,b,r,s,l.trans m.symm,u.trans v.symm,(overlap d e).mpr ?_⟩
    intro n h k
    obtain ⟨year,key,deposit⟩ := x n h
    obtain ⟨year',key',deposit'⟩ := y n k
    unfold agrees
    rw [l,u,r]
    refine ⟨year.trans year'.symm,fun t => (key t).trans (key' t).symm,?_⟩
    intro lo hi district
    rw [deposit lo hi,deposit' lo hi,district]

end Obligations.Audit.ClaimCalendar
