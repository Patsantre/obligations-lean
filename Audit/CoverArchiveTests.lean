import Audit.CoverArchive

namespace Obligations.Audit.CoverArchiveTests
open Consistency Composition CoverExposure CoverArchive
open IndependentGuarantee.BeneficiaryLiability
open Surety (Moment)

def day (d : Nat) : Moment := ⟨d,0⟩
def doc (d id n : Nat) (f : Flow) : DocumentArchive.Line Flow :=
  ⟨⟨day d,f⟩,id,n⟩

def book : BalanceHistory.File Flow :=
  [doc 8 4 15 .toPrincipal,doc 7 3 10 .toBank,doc 6 2 20 .fromSurety,
    doc 5 1 30 .fromPrincipal,doc 5 1 30 .fromPrincipal]

def dossier (xs : BalanceHistory.File Flow) : History :=
  {atTime := day 4,id := 100,payment := ⟨100,60,70,{irregular := .upTo 20}⟩,
   attributable := true,payableAnyway := 60,archive := xs}

def byDay (xs : BalanceHistory.File Flow) (t : Nat) : Assessment History Unit :=
  ⟨dossier xs,day t,day 10,()⟩

theorem balances :
    limit (dossier book).payment = 80 ∧
    pockets (snapshot (dossier book) (day 3)) = ⟨0,0,0⟩ ∧
    pockets (snapshot (dossier book) (day 4)) = ⟨100,0,0⟩ ∧
    pockets (snapshot (dossier book) (day 5)) = ⟨70,30,0⟩ ∧
    pockets (snapshot (dossier book) (day 6)) = ⟨50,30,20⟩ ∧
    (snapshot (dossier book) (day 8)).causal = 40 ∧
    restored (snapshot (dossier book) (day 8)) = 25 ∧
    review (byDay book 8) = true := by decide

theorem realized : ∃ o, Witness timeline (byDay book 8) o :=
  joint _ ((review_iff _).mp balances.2.2.2.2.2.2.2)

theorem oneSplit (o) (w : Witness timeline (byDay book 8) o) :
    ∃ c d x, o (day 6) = some (c,x) ∧ o (day 8) = some (d,x) ∧
      x.bank ≥ 10 ∧ x.principal ≥ 15 ∧
      (x.bank - 10) + (x.principal - 15) + x.surety = 15 := by
  obtain ⟨⟨c,x⟩,l,_⟩ := atTime _ o w (day 6) rfl
  obtain ⟨⟨d,y⟩,r,v⟩ := atTime _ o w (day 8) rfl
  have eq : x = y := ((Family.witness_iff ..).mp w).1.2 (day 6) (day 8) rfl _ _ l r
  subst y
  have room' : 10 ≤ x.bank ∧ 15 ≤ x.principal := v.1.1.2.2.1
  have sum : (x.bank - 10) + (x.principal - 15) + x.surety + 25 = 40 :=
    (conservation _ _ v).1
  exact ⟨c,d,x,l,r,room'.1,room'.2,by omega⟩

def early := [doc 5 1 30 .fromPrincipal,doc 4 2 15 .toPrincipal]

theorem failures :
    valid (snapshot (dossier early) (day 8)) = true ∧
    review (byDay early 8) = false ∧
    review (byDay (doc 9 5 31 .fromPrincipal :: book) 8) = true ∧
    review (byDay (doc 9 5 31 .fromPrincipal :: book) 9) = false ∧
    review (byDay (doc 9 5 16 .toBank :: book) 9) = false ∧
    review (byDay (doc 9 100 1 .fromPrincipal :: book) 9) = false ∧
    review (byDay (doc 9 4 15 .fromPrincipal :: book) 9) = false ∧
    review (byDay [doc 3 1 1 .fromPrincipal] 8) = false := by decide

theorem earlyImpossible : ¬ ∃ out, Witness timeline (byDay early 8) out := by
  intro w
  have ok := (domain_iff _).mpr (show
      (byDay early 8).knownThrough.before (byDay early 8).cut = false ∧
      DocumentArchive.Valid (original (dossier early)) early (day 8) ∧
      ∃ out, Witness timeline (byDay early 8) out from
      ⟨rfl,(DocumentArchive.check_iff _ _ _).mp (by decide),w⟩)
  have conflict := (review_iff _).mpr ok
  rw [failures.2.1] at conflict
  contradiction

def proposed (x : Shares) : Hypothesis :=
  fun h => if h.pockets = ⟨50,30,20⟩ then some x else none

def fixed : Assessment History Unit :=
  {byDay book 8 with history := {dossier book with
    evidence := fun p _ => if p = ⟨50,30,20⟩ then some ⟨15,15,10⟩ else none}}

theorem alternatives :
    test (byDay book 6) (proposed ⟨5,20,15⟩) = true ∧
    test (byDay book 7) (proposed ⟨5,20,15⟩) = false ∧
    test (byDay book 8) (proposed ⟨10,15,15⟩) = true ∧
    test (byDay book 8) (proposed ⟨15,15,10⟩) = true ∧
    test fixed (proposed ⟨10,15,15⟩) = false ∧
    test fixed (proposed ⟨15,15,10⟩) = true := by decide

theorem distinct :
    ∃ o v, Witness timeline (byDay book 8) o ∧ Witness timeline (byDay book 8) v ∧
      o (day 8) ≠ v (day 8) := by
  obtain ⟨_,o,w,h⟩ := (test_iff ..).mp alternatives.2.2.1
  obtain ⟨_,v,g,j⟩ := (test_iff ..).mp alternatives.2.2.2.1
  obtain ⟨c,l⟩ := h ⟨day 8,rfl⟩ ⟨10,15,15⟩ rfl
  obtain ⟨d,r⟩ := j ⟨day 8,rfl⟩ ⟨15,15,10⟩ rfl
  refine ⟨o,v,w,g,?_⟩
  intro eq
  have bad : (10 : Nat) = 15 := congrArg (fun z : Result => z.2.bank)
    (Option.some.inj (l.symm.trans (eq.trans r)))
  contradiction

end Obligations.Audit.CoverArchiveTests
