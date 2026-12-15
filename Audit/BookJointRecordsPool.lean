import Audit.BookLodgeScaleComplete
import Audit.PaymentConsistency
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

structure Dossier where
  paid : Bool
  item : BookSeller.Claim
  edit : Edit
  cash : Nat
  file : File
  versions : List Scenario

structure Context where
  part : Bool
  objected : Bool
  intact : Bool
  yes : Bool
  seq : Sequence

structure Outcome where
  version : Scenario
  answer : Answer

def due (h : Dossier) := amountsOf (net h.paid h.item)

def valid (h : Dossier) (c : Context) (u : Outcome) :=
  u.version ∈ h.versions ∧
  solution h.paid h.item c.part c.objected c.intact c.yes c.seq h.edit h.cash
    u.version.1 h.file u.version.2 u.answer.multiplier u.answer.category u.answer.result

def posting (h : Dossier) (m : Nat) (o : Order) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨units m (due h),m*h.file.principal,o⟩,⟨h.file.lodged,0⟩,⟨h.file.lodged,0⟩,()⟩

def linked (h : Dossier) (u : Outcome) :=
  awardData (allocation h.edit h.cash) u.version.1 (awardDue h.edit h.cash u.version.1) ∧
  ∃ o, choose u.version.2 = .ok o ∧
    PaymentConsistency.distribution.admissible (posting h u.answer.multiplier o) ∧
    Witness PaymentConsistency.distribution (posting h u.answer.multiplier o) u.answer.result.posted

variable (h : Dossier) (c : Context) (u : Outcome)

theorem payment (m : Nat) (o : Order) (y : Amounts)
    (law : o.Allows (units m (due h)) (m*h.file.principal) y) :
    PaymentConsistency.distribution.admissible (posting h m o) ∧
    Witness PaymentConsistency.distribution (posting h m o) y := by
  let b := units m (due h)
  let n := m*h.file.principal
  have cap : n ≤ b.total := by
    change m*h.file.principal ≤ _
    rw [← law.2.2.1]
    exact Nat.add_le_add law.1 law.2.1
  have enough := (exactOrder b n o).mp ⟨y,law⟩
  have ok : PaymentConsistency.distribution.admissible (posting h m o) := by
    refine ⟨by simp [posting,Surety.Moment.before],cap,?_⟩
    cases o with
    | only side => cases side <;> exact enough
    | firstThen => trivial
    | proportional => exact enough.2
  obtain ⟨z,w⟩ := PaymentConsistency.distribution_realizable _ ok
  exact ⟨ok,(o.shares_unique b n z y w.1 law) ▸ w⟩

theorem linked105 (a : valid h c u) : linked h u := by
  obtain ⟨_,k,_,live,_,_,_,⟨o,choice,law⟩,_⟩ := (refined105 ..).mp a.2
  exact ⟨BookEarlySale.awardPaid _ _ _ BookEarlySale.everyCredit k live,
    o,choice,payment _ _ _ _ law⟩

def generate (h : Dossier) (w : Scenario) :=
  (solve h.paid h.item h.edit h.cash w.1 h.file w.2).map (Outcome.mk w)

def pool (h : Dossier) := h.versions.filterMap (generate h)

theorem generated (m : Nat) (s : CaseStage) (r : Result) (w : Scenario) :
    generate h w = some ⟨w,⟨m,s,r⟩⟩ ↔
    inspect h.paid h.item h.edit h.cash w.1 h.file w.2 = .ok m ∧
    solution h.paid h.item c.part c.objected c.intact c.yes c.seq h.edit h.cash w.1 h.file w.2 m s r := by
  rw [← run105]
  unfold generate
  cases solve h.paid h.item h.edit h.cash w.1 h.file w.2 <;> simp

theorem member :
    u ∈ pool h ↔ u.version ∈ h.versions ∧ generate h u.version = some u := by
  have ver (w : Scenario) (eq : generate h w = some u) : w = u.version := by
    unfold generate at eq
    cases e : solve h.paid h.item h.edit h.cash w.1 h.file w.2 <;> simp [e] at eq
    cases eq
    rfl
  unfold pool
  induction h.versions with
  | nil => simp [List.filterMap]
  | cons w ws ih =>
    cases eq : generate h w with
    | none =>
      simp only [List.filterMap,eq,ih,List.mem_cons]
      constructor
      · exact fun a => ⟨.inr a.1,a.2⟩
      rintro ⟨a|a,b⟩
      · rw [a,eq] at b
        contradiction
      exact ⟨a,b⟩
    | some z =>
      simp only [List.filterMap,eq,ih,List.mem_cons]
      constructor
      · rintro (rfl|a)
        · have e := ver w eq
          exact ⟨.inl e.symm,by rw [← e]; exact eq⟩
        exact ⟨.inr a.1,a.2⟩
      rintro ⟨a|a,b⟩
      · rw [a,eq] at b
        exact .inl (Option.some.inj b).symm
      exact .inr ⟨a,b⟩

theorem sound105 (a : u ∈ pool h) : valid h c u := by
  rcases u with ⟨w,⟨m,s,r⟩⟩
  obtain ⟨v,g⟩ := (member ..).mp a
  exact ⟨v,((generated h c m s r w).mp g).2⟩

theorem cover105 (a : valid h c u) :
    ∃ v ∈ pool h, v.version = u.version ∧ v.answer.category = u.answer.category ∧
      0 < v.answer.multiplier ∧ 0 < u.answer.multiplier ∧
      convert u.answer.multiplier v.answer.result = convert v.answer.multiplier u.answer.result := by
  obtain ⟨d,r,run,_,same⟩ := normalize105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.2
  have g : generate h u.version = some ⟨u.version,⟨d,u.answer.category,r⟩⟩ := by
    unfold generate
    rw [run]
    rfl
  have hit := (member h ⟨u.version,⟨d,u.answer.category,r⟩⟩).mpr ⟨a.1,g⟩
  exact ⟨_,hit,rfl,rfl,(sound105 h c _ hit).2.1,a.2.1,same⟩

end Obligations.Audit.BookJointRecords
