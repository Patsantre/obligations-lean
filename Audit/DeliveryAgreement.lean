import Audit.ReviewedDelivery

namespace Obligations.Audit.DeliveryParagraphs.Review
open Consistency InKindConsistency Damages.IndividualDelivery

variable {J K P A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq A]

def sameClaim (a : Input J K P A) (j k : J) :=
  (a.history.claim j).matter.file.ref = (a.history.claim k).matter.file.ref

/-- При повторении требования его содержание и остаток едины даже
в разных судебных актах. По одному акту един и весь его результат. -/
def consistent (a : Input J K P A) (judgment : J → K) (o : Joint J K P A) :=
  ∀ j k, sameClaim a j k →
    (o.2 j).1.1.demand = (o.2 k).1.1.demand ∧
    (o.2 j).1.1.remaining = (o.2 k).1.1.remaining ∧
    (o.2 j).1.2 = (o.2 k).1.2 ∧
    (judgment j = judgment k → o.2 j = o.2 k)

def unified {P : Type} [DecidableEq P] (give : Right → K → Option A) (judgment : J → K) :=
  Family.model (part (P := P) give judgment) (domain give)
    (fun a o => agree judgment a o ∧ consistent a judgment o)

theorem unified_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (o : Joint J K P A) :
    Composition.Witness (unified give judgment) a o ↔
      Composition.Witness (model give judgment) a o ∧ consistent a judgment o := by
  rw [unified,model,Family.witness_iff,Family.witness_iff]
  exact ⟨fun ⟨⟨ok,c⟩,w⟩ => ⟨⟨ok,w⟩,c⟩,fun ⟨⟨ok,w⟩,c⟩ => ⟨⟨ok,c⟩,w⟩⟩

def units (a : Input J K P A) (j : J) : Nat :=
  let d := (a.history.hearing j).delivery
  match d.hearing.obligation.history with
  | .pending => 1
  | .fulfilled e => if a.cut.before ⟨e.day,d.order⟩ then 1 else 0

def accrued (a : Input J K P A) (j : J) :=
  (a.history.hearing j).delivery.record.accrued a.cut.day

theorem delivery_values (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (o : Joint J K P A) (joint : Composition.Witness (model give judgment) a o)
    (j : J) :
    let h := (a.history.claim j).matter.performance
    (o.2 j).1.1.demand = h.MayDemandInKind h.obligation.duty.creditor h.obligation.duty.debtor ∧
    (o.2 j).1.1.remaining = units a j ∧ (o.2 j).1.1.award = accrued a j := by
  intro h
  have settled := ((witness_iff ..).mp joint).2.2 j
  have base := ((Composition.witness_iff ..).mp settled).1
  have w := ((Composition.witness_iff ..).mp base).1
  refine ⟨?_,w.1.2.1,w.2 () () (.award .record _) rfl⟩
  let d := (a.history.hearing j).delivery
  have same : h = d.hearing := (valid.2 j).2.2.1
  have dated : d.hearing.obligation = FacultativeTiming.datedMain d.debtor d.creditor d.terms
    d.agreementOn d.due d.late d.main d.tender := (valid.2 j).2.2.2.2.1.2.1
  rw [same,dated]
  funext p
  exact propext (w.2 () () (.demand p _) Iff.rfl).symm

theorem claim_eq (give : Right → K → Option A) (a : Input J K P A)
    (valid : domain give a) (j k : J) (same : sameClaim a j k) : a.history.claim j = a.history.claim k := by
  have key (i : J) := (valid.1.2 _ (valid.2 i).1 (valid.2 i).2.1).1
  have eq := key k
  unfold sameClaim at same
  rw [← same,key j] at eq
  exact (List.cons.inj eq).1

def aligned (a : Input J K P A) (judgment : J → K) :=
  ∀ j k, sameClaim a j k → units a j = units a k ∧ (judgment j = judgment k → accrued a j = accrued a k)

theorem consistent_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (o : Joint J K P A) (joint : Composition.Witness (model give judgment) a o) :
    consistent a judgment o ↔ aligned a judgment := by
  have values := delivery_values give judgment a valid o joint
  obtain ⟨⟨rows,court⟩,_,_⟩ := (witness_iff ..).mp joint
  constructor
  · intro h j k same
    obtain ⟨_,balance,_,eq⟩ := h j k same
    rw [← (values j).2.1,← (values k).2.1,← (values j).2.2,← (values k).2.2]
    exact ⟨balance,fun act => congrArg (fun x : Result K P A => x.1.1.award) (eq act)⟩
  · intro h j k same
    have demand := (values j).1
    rw [claim_eq give a valid j k same,← (values k).1] at demand
    have balance := (values j).2.1.trans ((h j k same).1.trans (values k).2.1.symm)
    have row := (rows j).1
    rw [claim_eq give a valid j k same,(rows k).1] at row
    have loss := (Except.ok.inj (Except.ok.inj (Option.some.inj row))).symm
    refine ⟨demand,balance,loss,?_⟩
    intro act
    have gross := (values j).2.2.trans (((h j k same).2 act).trans (values k).2.2.symm)
    refine Prod.ext (Prod.ext ?_ loss) (court j k ⟨same,act⟩)
    change DeliveryOutcome.mk (o.2 j).1.1.demand (o.2 j).1.1.remaining (o.2 j).1.1.award = _
    rw [demand,balance,gross]

theorem existence_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) :
    (∃ o, Composition.Witness (unified give judgment) a o) ↔
      ((∀ j, matchesLoss a j) ∧ matchesCourt a judgment) ∧ aligned a judgment := by
  rw [← joint_iff give judgment a valid]
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨base,all⟩ := (unified_iff ..).mp w
    exact ⟨⟨o,base⟩,(consistent_iff give judgment a valid o base).mp all⟩
  · rintro ⟨⟨o,base⟩,all⟩
    exact ⟨o,(unified_iff ..).mpr ⟨base,(consistent_iff give judgment a valid o base).mpr all⟩⟩

namespace Test
/-- Одно исполнение в день 15. Записи расходятся во времени внутри дня.
Платёж за убытки в день 20 ещё не попал в срез. -/
def timed (cut : Nat) : Input Bool String String String :=
  let old := sample false false
  let h := partialCourtCase.history
  let file := {h.loss.file with receipts := []}
  let c := old.history.claim false
  let claim := {c with matter := {c.matter with file}}
  let r := {old.history.roster with claims := [claim]}
  let cases := fun i : Bool =>
    let d := {h.delivery with order := if i then 24 else 6}
    (⟨d,{h.loss with file,entries := []},h.sameEpisode,h.opened,by rfl⟩ :
      DeliveryLossHistory String String String)
  ⟨⟨r,fun _ => claim,cases⟩,⟨15,cut⟩,old.knownThrough,()⟩

theorem timed_shared (cut : Nat) : shared give act (timed cut) := by
  refine ⟨⟨?_,?_⟩,fun _ => rfl,fun _ _ _ => ⟨rfl,?_⟩⟩
  · refine ⟨rfl,?_⟩
    intro c mem _
    change c ∈ [(timed cut).history.claim false] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst c
    exact ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,.plain rfl rfl rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro j
    refine ⟨.head _,rfl,rfl,rfl,⟨⟨rfl,(by decide : 10 ≤ 15)⟩,rfl,⟨rfl,rfl,rfl⟩,?_⟩,
      (by decide : "аренда станка" ≠ "простой"),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    intro day lo hi
    change 10 ≤ day at lo
    change day < 15 at hi
    change (Surety.Moment.mk day (if j then 24 else 6)).before ⟨1,0⟩ = false ∧
      (Surety.Moment.mk 20 24).before ⟨day,if j then 24 else 6⟩ = false ∧
      (Surety.Moment.mk 20 24).before ⟨day,if j then 24 else 6⟩ = false
    simp [Surety.Moment.before] <;> omega
  · intro row mem
    cases mem

/-- Обе ведомости согласуются по деньгам, но в полдень остатки равны
нулю и единице по одному и тому же требованию. -/
theorem midday_conflict :
    conflicts (timed 12) act [false,true] = [] ∧
    (∃ o, Composition.Witness (model give act) (timed 12) o ∧
      (o.2 false).1.1.remaining = 0 ∧ (o.2 true).1.1.remaining = 1) ∧
    ¬ ∃ o, Composition.Witness (unified give act) (timed 12) o := by
  have valid := (timed_shared 12).1
  obtain ⟨o,w⟩ := (conflicts_clear give act _ valid _ covers).mp rfl
  have v := delivery_values give act _ valid o w
  refine ⟨rfl,⟨o,w,(v false).2.1,(v true).2.1⟩,fun h => ?_⟩
  have eq : 0 = 1 := (((existence_iff give act _ valid).mp h).2 false true rfl).1
  cases eq
end Test

namespace Test
/-- Точное окно расхождения. До обеих записей и начиная со второй
различный порядок регистрации не влияет на остаток на срезе. -/
theorem timed_iff (cut : Nat) :
    (∃ o, Composition.Witness (unified give act) (timed cut) o) ↔ cut < 6 ∨ 24 ≤ cut := by
  have valid := (timed_shared cut).1
  rw [existence_iff give act _ valid,← joint_iff give act _ valid]
  have base : ∃ o, Composition.Witness (model give act) (timed cut) o :=
    shared_realizable give act _ (timed_shared cut)
  rw [and_iff_right base]
  have eq : units (timed cut) false = units (timed cut) true ↔ cut < 6 ∨ 24 ≤ cut := by
    change (if (Surety.Moment.mk 15 cut).before ⟨15,6⟩ then 1 else 0 : Nat) =
      (if (Surety.Moment.mk 15 cut).before ⟨15,24⟩ then 1 else 0 : Nat) ↔ _
    simp [Surety.Moment.before]
    split <;> split <;> simp_all <;> omega
  constructor
  · exact fun h => eq.mp (h false true rfl).1
  · intro h j k _
    refine ⟨?_,fun _ => rfl⟩
    cases j <;> cases k <;> first | rfl | exact eq.mpr h | exact (eq.mpr h).symm

/-- Один и тот же ранний платёж в обеих версиях не может быть зачтён.
При этом версии расходятся по самому наличию периодического начисления. -/
def disputedOrder : Input Bool String String String :=
  let old := sample true false
  let h := earlyCourtCase.history
  let without : DeliveryLossHistory String String String :=
    ⟨{h.delivery with record := .noInKindOrder},h.loss,h.sameEpisode,h.opened,h.outstanding⟩
  {old with history := {old.history with hearing := fun j => if j then h else without}}

theorem order_valid : domain give disputedOrder := by
  refine ⟨(valid true false).1,?_⟩
  intro j
  have row := (valid true false).2 true
  cases j <;> exact row

theorem order_conflict :
    conflicts disputedOrder act [false,true] = [] ∧
    (∃ o, Composition.Witness (model give act) disputedOrder o ∧
      (o.2 false).2 = .error (.exceedsAccrued disputedOrder.cut) ∧
      (o.2 true).2 = .error (.exceedsAccrued disputedOrder.cut) ∧
      (o.2 false).1.1.award = 0 ∧ (o.2 true).1.1.award = 10) ∧
    ¬ ∃ o, Composition.Witness (unified give act) disputedOrder o := by
  obtain ⟨o,w⟩ := (conflicts_clear give act _ order_valid _ covers).mp rfl
  have v := delivery_values give act _ order_valid o w
  have gap := court_gap give act _ order_valid o w
  refine ⟨rfl,⟨o,w,(gap false).mp ⟨trivial,rfl⟩,(gap true).mp ⟨trivial,rfl⟩,
    (v false).2.2,(v true).2.2⟩,fun h => ?_⟩
  have eq : 0 = 10 := (((existence_iff give act _ order_valid).mp h).2 false true rfl).2 rfl
  cases eq
end Test

inductive Difference (J : Type) where
  | financial (conflict : Conflict J)
  | remaining (j k : J)
  | accrual (j k : J)

def comparePair (a : Input J K P A) (judgment : J → K) (j k : J) : List (Difference J) :=
  if (a.history.claim j).matter.file.ref == (a.history.claim k).matter.file.ref then
    (if units a j == units a k then [] else [.remaining j k]) ++
    (if judgment j == judgment k && accrued a j != accrued a k then [.accrual j k] else [])
  else []

def differences (a : Input J K P A) (judgment : J → K) (indices : List J) :=
  (conflicts a judgment indices).map Difference.financial ++
    indices.bind fun j => indices.bind (comparePair a judgment j)

private theorem pair_clear (a : Input J K P A) (judgment : J → K) (j k : J) :
    comparePair a judgment j k = [] ↔ (sameClaim a j k →
      units a j = units a k ∧ (judgment j = judgment k → accrued a j = accrued a k)) := by
  by_cases same : sameClaim a j k
  · unfold sameClaim at *
    by_cases balance : units a j = units a k <;>
      by_cases act : judgment j = judgment k <;>
      by_cases gross : accrued a j = accrued a k <;>
      simp [comparePair,same,balance,act,gross]
  · unfold sameClaim at *
    simp [comparePair,same]

private theorem append_empty (xs ys : List X) : xs ++ ys = [] ↔ xs = [] ∧ ys = [] := by
  cases xs <;> simp

private theorem bind_empty (xs : List X) (f : X → List Y) :
    xs.bind f = [] ↔ ∀ x ∈ xs, f x = [] := by
  induction xs with
  | nil => simp [List.bind]
  | cons h t ih =>
    change f h ++ t.bind f = [] ↔ _
    rw [append_empty,ih]
    simp [List.mem_cons]

theorem differences_clear (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (indices : List J) (covers : ∀ j, j ∈ indices) :
    differences a judgment indices = [] ↔ ∃ o, Composition.Witness (unified give judgment) a o := by
  rw [existence_iff give judgment a valid,← joint_iff give judgment a valid,
    ← conflicts_clear give judgment a valid indices covers,differences,append_empty]
  have zero (xs : List (Conflict J)) : xs.map Difference.financial = [] ↔ xs = [] := by
    cases xs <;> simp
  simp only [zero,bind_empty,covers,true_implies,pair_clear,aligned]

example : differences (Test.timed 12) Test.act [false,true] =
    [.remaining false true,.remaining true false] := rfl
example : differences Test.disputedOrder Test.act [false,true] =
    [.accrual false true,.accrual true false] := rfl
example : differences (Test.timed 24) Test.act [false,true] = [] := rfl
example : differences (Test.sample true false) Test.act [false,true] =
    [.financial (.court false true),.financial (.court true false)] := rfl

/-- Сверка нужна только в день исполнения. Два разных времени допустимы,
если обе записи лежат по одну сторону среза. -/
def recordedTogether (a : Input J K P A) :=
  ∀ j k, sameClaim a j k → ∀ e,
    (a.history.claim j).matter.performance.obligation.history = .fulfilled e → e.day = a.cut.day →
    (a.cut.withinDay < (a.history.hearing j).delivery.order ↔
      a.cut.withinDay < (a.history.hearing k).delivery.order)

theorem recorded_iff (give : Right → K → Option A) (a : Input J K P A) (valid : domain give a) :
    recordedTogether a ↔ ∀ j k, sameClaim a j k → units a j = units a k := by
  have pair (j k : J) (same : sameClaim a j k) : units a j = units a k ↔
      ∀ e, (a.history.claim j).matter.performance.obligation.history = .fulfilled e → e.day = a.cut.day →
        (a.cut.withinDay < (a.history.hearing j).delivery.order ↔
          a.cut.withinDay < (a.history.hearing k).delivery.order) := by
    unfold units
    simp only [← (valid.2 j).2.2.1,← (valid.2 k).2.2.1,← claim_eq give a valid j k same]
    cases (a.history.claim j).matter.performance.obligation.history with
    | pending => simp
    | fulfilled e =>
      by_cases day : e.day = a.cut.day
      · simp [Surety.Moment.before,day]
        split <;> split <;> simp_all <;> omega
      · simp [Surety.Moment.before,day,Ne.symm day]
  exact ⟨fun h j k same => (pair j k same).mpr (h j k same),
    fun h j k same => (pair j k same).mp (h j k same)⟩

theorem shared_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (source : shared give judgment a) :
    (∃ o, Composition.Witness (unified give judgment) a o) ↔ recordedTogether a := by
  have base : ∃ o, Composition.Witness (model give judgment) a o := shared_realizable give judgment a source
  rw [existence_iff give judgment a source.1,← joint_iff give judgment a source.1,
    and_iff_right base,recorded_iff give a source.1]
  exact ⟨fun h j k same => (h j k same).1,
    fun h j k same => ⟨h j k same,fun act => (source.2.2 j k ⟨same,act⟩).1⟩⟩

def commonArchive {P : Type} [DecidableEq P] (give : Right → K → Option A) (judgment : J → K) :=
  { unified (P := P) give judgment with
    admissible := fun a => shared give judgment a ∧ recordedTogether a }

theorem common_realizable (give : Right → K → Option A) (judgment : J → K) :
    JointlyRealizable (commonArchive (P := P) give judgment) :=
  fun a h => (shared_iff give judgment a h.1).mpr h.2

theorem unified_unique (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (x y : Joint J K P A)
    (left : Composition.Witness (unified give judgment) a x)
    (right : Composition.Witness (unified give judgment) a y) : x = y :=
  unique give judgment a valid x y ((unified_iff ..).mp left).1 ((unified_iff ..).mp right).1

/-- Для конечного архива восстанавливаем результат непосредственно по
ключу, независимо от порядка дел и повторной загрузки одной записи. -/
def key (a : Input J K P A) (judgment : J → K) (j : J) :=
  ((a.history.claim j).matter.file.ref,judgment j)

def byKey (a : Input J K P A) (judgment : J → K) (o : Joint J K P A)
    (indices : List J) (id : Damages.Ref K P × K) : Option (Result K P A) :=
  (indices.find? fun j => key a judgment j == id).map o.2

private theorem found (xs : List J) (test : J → Bool) :
    (∀ j, xs.find? test = some j → test j = true) ∧
    (xs.find? test = none ↔ ∀ j ∈ xs, test j = false) := by
  induction xs with
  | nil => simp [List.find?]
  | cons h t ih =>
    cases he : test h with
    | true => simp [List.find?,he,List.mem_cons]
    | false =>
      simp only [List.find?,he,Bool.false_eq_true,if_false]
      exact ⟨ih.1,ih.2.trans ⟨fun all j m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact he
        · exact all _ m,fun all j m => all j (.tail _ m)⟩⟩

theorem by_key_exact (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (o : Joint J K P A) (w : Composition.Witness (unified give judgment) a o)
    (indices : List J) (covers : ∀ j, j ∈ indices) (id : Damages.Ref K P × K) (result : Result K P A) :
    byKey a judgment o indices id = some result ↔
      ∃ j, key a judgment j = id ∧ o.2 j = result := by
  let test := fun j => key a judgment j == id
  have check := found indices test
  change (indices.find? test).map o.2 = some result ↔ _
  cases h : indices.find? test with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨j,eq,_⟩
      have impossible := check.2.mp h j (covers j)
      simp [test,eq] at impossible
  | some i =>
    have eq : key a judgment i = id := (beq_iff_eq _ _).mp (check.1 i h)
    constructor
    · exact fun read => ⟨i,eq,Option.some.inj read⟩
    · rintro ⟨j,same,rfl⟩
      have keys := Prod.mk.inj (eq.trans same.symm)
      exact congrArg some ((((unified_iff ..).mp w).2 i j keys.1).2.2.2 keys.2)

theorem by_key_independent (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (x y : Joint J K P A)
    (left : Composition.Witness (unified give judgment) a x)
    (right : Composition.Witness (unified give judgment) a y)
    (xs ys : List J) (cx : ∀ j, j ∈ xs) (cy : ∀ j, j ∈ ys) :
    byKey a judgment x xs = byKey a judgment y ys := by
  have eq := unified_unique give judgment a valid x y left right
  subst y
  funext id
  have same (r) := (by_key_exact give judgment a x left xs cx id r).trans
    (by_key_exact give judgment a x right ys cy id r).symm
  cases h : byKey a judgment x xs id with
  | some r => exact ((same r).mp h).symm
  | none =>
    cases k : byKey a judgment x ys id with
    | none => rfl
    | some r => exact h.symm.trans ((same r).mpr k)

end Obligations.Audit.DeliveryParagraphs.Review
