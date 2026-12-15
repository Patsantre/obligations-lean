import Audit.BatchPayments

namespace Obligations.Audit.BatchSettlement
open Consistency Composition Discharge BatchPayments BatchIdentityFields BatchFields
open BatchParagraphs (Input Outcome)
open Surety (Moment)
variable {I P : Type} [DecidableEq P]
variable (s : Archive P) (req : I → Request P) (cut : Moment) (ps : List (Payment P))

abbrev Base (I P : Type) := Outcome I P × Table P

def opening (known : Moment) (l : Setoff.Result P) : State P :=
  fun k => (l.book.remaining k cut known).toOption

def ready (a : Assessment (Input P) Unit) := a.knownThrough.before cut = false ∧
  ∃ l, Setoff.evaluate a.history.1 a.history.2 a.knownThrough = .ok l ∧
    (run cut (opening cut a.knownThrough l) ps).isSome

def model :=
  let m := BatchFields.model (queries s req) cut
  {m with
    admissible := fun a => m.admissible a ∧ ready cut ps a
    possible := fun a (o : Base I P × List Answer) => m.possible a o.1 ∧
      trace cut a.knownThrough (opening cut a.knownThrough o.1.1.ledger) ps o.2
    satisfies := fun (o : Base I P × List Answer) => m.satisfies o.1}

variable (a : Assessment (Input P) Unit) (x : Base I P) (rs : List Answer)

theorem exact : Witness (model s req cut ps) a (x,rs) ↔
    Witness (BatchFields.model (queries s req) cut) a x ∧
    trace cut a.knownThrough (opening cut a.knownThrough x.1.ledger) ps rs :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem computed (clock : a.knownThrough.before cut = false) :
    Witness (model s req cut ps) a (x,rs) ↔
    Witness (BatchFields.model (queries s req) cut) a x ∧
      run cut (opening cut a.knownThrough x.1.ledger) ps = some rs := by
  rw [exact,run_exact _ _ _ clock]

theorem realizable : JointlyRealizable (model s req cut ps) := by
  rintro b ⟨valid,clock,l,eval,ok⟩
  obtain ⟨y,w⟩ := BatchIdentityFields.realizable s req cut b valid
  have eq : l = y.1.ledger := Except.ok.inj (eval.symm.trans w.1.1.1.1)
  subst l
  cases h : run cut (opening cut b.knownThrough y.1.ledger) ps with
  | none => simp [h] at ok
  | some answers => exact ⟨(y,answers),(computed s req cut ps b y answers clock).mpr ⟨w,h⟩⟩

theorem determined (clock : a.knownThrough.before cut = false)
    (y z : Base I P × List Answer) (h : Witness (model s req cut ps) a y)
    (g : Witness (model s req cut ps) a z) : y = z := by
  rcases y with ⟨u,v⟩
  rcases z with ⟨m,n⟩
  obtain ⟨one,p⟩ := (computed _ _ _ _ _ _ _ clock).mp h
  obtain ⟨two,q⟩ := (computed _ _ _ _ _ _ _ clock).mp g
  cases BatchFields.determined _ _ _ _ _ one two
  exact Prod.ext rfl (Option.some.inj (p.symm.trans q))

theorem shared_balance (w : Witness (model s req cut ps) a (x,rs)) (k : Debt P)
    (r : Row P) (entry : x.2 (k,cut) = some r) :
    ∃ n, finish (opening cut a.knownThrough x.1.ledger) ps rs k = some n ∧
      n + credited k ps rs = r.1.1 := by
  obtain ⟨base,path⟩ := (exact ..).mp w
  obtain ⟨i,same,rfl⟩ := (base.1.2 _ _).mp entry
  obtain ⟨debt,date⟩ := Prod.mk.inj same
  have read := (base.1.1.1.2 i).1
  rw [debt,date] at read
  have eq := conservation _ _ _ _ _ path k
  unfold opening at eq
  rw [read] at eq
  cases h : finish (opening cut a.knownThrough x.1.ledger) ps rs k with
  | none =>
    unfold opening at h
    rw [h] at eq
    contradiction
  | some n =>
    unfold opening at h
    rw [h] at eq
    exact ⟨n,rfl,Option.some.inj eq⟩

end Obligations.Audit.BatchSettlement
