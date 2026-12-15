import Audit.CreditMoneyReadings

namespace Obligations.Audit.CreditMoneyHistory
open CreditMoneyRegistry CreditMoneyReadings CreditOperationReview CreditOperationBalance
open CreditMoneyBook BatchCounterBands Discharge Surety Consistency Composition

variable {P : Type} [DecidableEq P]
variable (b : Book String P) (t : Moment) (vs : List (Posting P))

structure Row where
  key : Target String P
  history : Delay.Case String P
  report : Breakdown
  due : Nat
  unused : Nat
  hist : b.history key t t = .ok history
  assessed : assess b key t vs = .ok report
  rem : b.remaining key t t = .ok due
  checked : review b key t vs = .ok (some unused)

def file : File (Row b t vs) := fun i =>
  ⟨selected i.history t,capacity i.history t - selected i.history t,i.report.recorded⟩

def recorded (i : Row b t vs) : Totals := ⟨i.report.credited,i.due,i.unused⟩

def shifted (i : Row b t vs) : Totals :=
  let extra := min i.due i.unused
  ⟨i.report.credited + extra,i.due - extra,i.unused - extra⟩

theorem sameKey (i j : Row b t vs) (eq : i.key = j.key) : i = j := by
  obtain ⟨k,c,r,n,u,h,a,m,d⟩ := i
  obtain ⟨l,e,s,p,q,g,f,x,y⟩ := j
  change k = l at eq
  subst l
  cases Except.ok.inj (h.symm.trans g)
  cases Except.ok.inj (a.symm.trans f)
  cases Except.ok.inj (m.symm.trans x)
  cases Option.some.inj (Except.ok.inj (d.symm.trans y))
  rfl

theorem source (valid : BatchCounterCredit.law b t vs) (i : Row b t vs) :
    file b t vs i = ⟨i.report.credited,i.due,i.report.credited+i.unused⟩ := by
  obtain ⟨cap,sel,mass⟩ := observed b i.key t vs (sound _ _ _ _ valid) i.history i.report
    i.due i.unused i.hist i.assessed i.rem i.checked
  simp only [file,← sel,← cap,← mass,Nat.add_sub_cancel]

theorem both (valid : BatchCounterCredit.law b t vs) :
    supports (file b t vs) t .designated (recorded b t vs) ∧
    supports (file b t vs) t .whole (shifted b t vs) := by
  constructor
  · apply (fixed ..).mpr
    intro i
    rw [source b t vs valid i]
    exact (CreditMoneyReadings.amounts ..).1
  apply (fixed ..).mpr
  intro i
  rw [source b t vs valid i]
  exact (CreditMoneyReadings.amounts ..).2

theorem gap (valid : BatchCounterCredit.law b t vs) (i : Row b t vs) :
    bookAnswer (file b t vs i) = none ↔ 0 < i.due ∧ 0 < i.unused := by
  rw [source b t vs valid i,unresolved]

theorem exact (valid : BatchCounterCredit.law b t vs) (v : Row b t vs → Totals) :
    (∃ s, supports (file b t vs) t s v) ↔
      v = recorded b t vs ∨ v = shifted b t vs := by
  obtain ⟨left,right⟩ := both b t vs valid
  rw [uniform]
  simp only [(fixed ..).mp left,(fixed ..).mp right]
  constructor
  · rintro (h|h)
    · exact .inl (funext h).symm
    · exact .inr (funext h).symm
  rintro (rfl|rfl)
  · exact .inl (fun _ => rfl)
  · exact .inr (fun _ => rfl)

end Obligations.Audit.CreditMoneyHistory
