import Audit.FullDamagesConsistency

namespace Obligations.Audit.FullDamagesFiles
open Consistency Damages
open Surety (Moment)

variable [DecidableEq K] [DecidableEq P]

abbrev Position (K : Type) := Except (Issue K) (Loss × Nat)

/-- Проверка первичных данных отделена от определения денежной обязанности.
Ошибки выписки и оценки сохраняются с исходной причиной. -/
def position (f : File K P) (cut seen : Moment) : Except (Issue K) (Loss × Nat) := do
  let rows ← f.entries cut seen
  let loss ← f.assessLoss rows cut seen
  return (loss,loss.net - sumCredits rows .paidDamages)

def full (f : File K P) (cut seen : Moment) : Prop :=
  f.limitTerms = none ∧ f.limit = .full ∧ f.penalty = none ∧
  cut.before f.ref.occurred = false ∧ seen.before cut = false ∧ f.completeThrough.before cut = false

def payment (f : File K P) (pay : K → Nat → A) (p : Loss × Nat) : Award P A :=
  { actual := p.1.actual, profit := p.1.profit, restored := p.1.restored,
    furtherReduction404 := p.1.furtherReduction404, damages := p.2,
    damagesDuty := Money.paymentDuty f.ref.debtor f.ref.creditor (pay f.market.currency) p.2 }

theorem award_exact (f : File K P) (cut seen : Moment) (pay : K → Nat → A)
    (valid : full f cut seen) :
    f.award (some ⟨f.ref,.liable⟩) cut seen pay = (position f cut seen).map (payment f pay) := by
  obtain ⟨terms,limit,penalty,occurred,clock,complete⟩ := valid
  cases entries : f.entries cut seen with
  | error e =>
    simp [position,File.award,File.actionable,penalty,clock,complete,occurred,Breach.liability,
      LiabilityFinding.liable,entries,Option.any,bind,Except.bind,pure,Except.pure,Except.map]
  | ok rows =>
    cases loss : f.assessLoss rows cut seen <;>
      simp [position,File.award,File.actionable,penalty,clock,complete,occurred,Breach.liability,
        LiabilityFinding.liable,entries,loss,File.boundedDamages,terms,limit,Limit.apply,payment,
        Option.any,Option.elim,Penalty.DamagesRule.remaining,Money.paymentDuty,pure,Except.pure,
        bind,Except.bind,Except.map]

def consistent (f : File K P) (cut seen : Moment) : Position K → Prop
  | .error e => f.entries cut seen = .error e ∨
      ∃ rows, f.entries cut seen = .ok rows ∧ f.assessLoss rows cut seen = .error e
  | .ok (loss,n) => ∃ rows, f.entries cut seen = .ok rows ∧ f.assessLoss rows cut seen = .ok loss ∧
      n + min (sumCredits rows .paidDamages) loss.net = loss.net

theorem consistent_iff (f : File K P) (cut seen : Moment) (o : Position K) :
    consistent f cut seen o ↔ o = position f cut seen := by
  cases rows : f.entries cut seen with
  | error e => cases o <;> simp [consistent,position,rows,bind,Except.bind,eq_comm]
  | ok xs =>
    cases loss : f.assessLoss xs cut seen with
    | error e => cases o <;> simp [consistent,position,rows,loss,bind,Except.bind,eq_comm]
    | ok l =>
      cases o with
      | error => simp [consistent,position,rows,loss,bind,Except.bind,pure,Except.pure]
      | ok p =>
        obtain ⟨v,n⟩ := p
        simp [consistent,position,rows,loss,bind,Except.bind,pure,Except.pure]
        constructor
        · rintro ⟨rfl,h⟩
          exact ⟨rfl,by omega⟩
        · rintro ⟨rfl,rfl⟩
          exact ⟨rfl,by omega⟩

def model (K P A : Type) [DecidableEq K] [DecidableEq P] :
    Model (File K P) Unit Unit (K → Nat → A)
      (File K P × Except (Issue K) (Award P A)) (Position K) where
  admissible a := full a.history a.cut a.knownThrough
  possible a o := consistent a.history a.cut a.knownThrough o
  derives a _ pay result := result = (a.history,a.history.award (some ⟨a.history.ref,.liable⟩) a.cut a.knownThrough pay)
  satisfies o pay result := result.2 = o.map (payment result.1 pay)
  gap a _ := ∃ e, position a.history a.cut a.knownThrough = .error e

theorem witness_exact (a : Assessment (File K P) Unit) (valid : (model K P A).admissible a)
    (o : Position K) :
    Composition.Witness (model K P A) a o ↔ o = position a.history a.cut a.knownThrough := by
  constructor
  · exact fun w => (consistent_iff ..).mp w.1
  · rintro rfl
    refine ⟨(consistent_iff ..).mpr rfl,?_⟩
    rintro _ pay _ rfl
    exact award_exact _ _ _ _ valid

theorem realizable : JointlyRealizable (model K P A) := by
  intro a valid
  exact ⟨_,(witness_exact a valid _).mpr rfl⟩

/-- Все установленные исходы прежней двухстатейной модели переносятся
на тот же файл, даты, состав потерь и денежный остаток. -/
theorem legacy_exact (a : Assessment (FullDamagesConsistency.History K P) Unit)
    (valid : (FullDamagesConsistency.model K P A).admissible a) (pay : K → Nat → A) (o : Loss × Nat) :
    let b : Assessment (File K P) Unit := ⟨a.history.file,a.cut,a.knownThrough,()⟩
    (model K P A).admissible b ∧
      (Composition.Witness (FullDamagesConsistency.model K P A) a o ↔
        Composition.Witness (model K P A) b (.ok o)) := by
  intro b
  obtain ⟨prior,w⟩ := FullDamagesConsistency.damages_realizable (A := A) a valid
  obtain ⟨_,_,_,_,_,terms,limit,penalty,occurred,clock,complete,entries⟩ := valid
  have domain : (model K P A).admissible b := ⟨terms,limit,penalty,occurred,clock,complete⟩
  refine ⟨domain,?_⟩
  rw [witness_exact b domain]
  have transfer (x : Loss × Nat) (h : Composition.Witness (FullDamagesConsistency.model K P A) a x) :
      position b.history b.cut b.knownThrough = .ok x := by
    have value : a.history.file.assessLoss a.history.entries a.cut a.knownThrough = .ok x.1 :=
      h.2 () pay (.valuation _) rfl
    have amount := FullDamagesConsistency.witness_balance a pay h
    change a.history.file.entries a.cut a.knownThrough = .ok a.history.entries at entries
    simp [position,b,entries,value,bind,Except.bind,pure,Except.pure,← amount]
  constructor
  · exact fun h => (transfer o h).symm
  · intro eq
    exact (Except.ok.inj (eq.trans (transfer prior w))).symm ▸ w

theorem successful_iff (a : Assessment (File K P) Unit) (valid : (model K P A).admissible a)
    (pay : K → Nat → A) :
    (¬ (model K P A).gap a pay) ↔
      ∃ loss n, Composition.Witness (model K P A) a (.ok (loss,n)) ∧
        a.history.award (some ⟨a.history.ref,.liable⟩) a.cut a.knownThrough pay =
          .ok (payment a.history pay (loss,n)) := by
  change (¬ ∃ e, position a.history a.cut a.knownThrough = .error e) ↔ _
  simp only [witness_exact a valid,award_exact _ _ _ _ valid]
  cases position a.history a.cut a.knownThrough with
  | error e => simp
  | ok p =>
    obtain ⟨loss,n⟩ := p
    exact ⟨fun _ => ⟨loss,n,rfl,rfl⟩,fun _ ⟨_,bad⟩ => by cases bad⟩

private def sample (ids : List (String × Nat)) : File String String :=
  let day : Moment := ⟨11,0⟩
  { ref := ⟨"продажа","передача","непередача","продавец","покупатель",day⟩
    market := {place := "Москва",currency := "рубль"}
    completeThrough := ⟨31,0⟩
    heads := ids.map fun item =>
      ⟨item.1,day,.decided true day,.actual (.established item.2 day)⟩ }

private def sampleResult (ids : List (String × Nat)) :=
  (position (sample ids) ⟨20,0⟩ ⟨25,0⟩).map fun p => (p.1.actual,p.1.profit,p.2)

example : sampleResult [("стоимость",4000),("задержка",900)] = .ok (4900,0,4900) ∧
    sampleResult [("задержка",900)] = .ok (900,0,900) ∧
    sampleResult [] = .ok (0,0,0) ∧
    sampleResult [("задержка",900),("задержка",900)] = .error (.conflictingEntry "задержка") :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.FullDamagesFiles
