import Audit.BookCutJoint
namespace Obligations.Audit.BookCutPartial
open BookCutPosition BookCutJoint BookFilingUnits BookFilingIdentity BookFilingFamily BookAfterCut
open BookSameData (minorFile View Expenses)
open BookAcrossPayments (background)
open Surety.Deadline (Band)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Evidence where
  prior : List Band
  ids : List Nat
  part : Nat → Band
  before : Nat → Nat → Bool
  priorGood : ∀ b ∈ prior, valid b
  good : ∀ i ∈ ids, valid (part i)
  numbered : ∀ i ∈ ids, ∀ j ∈ ids, before i j = true → i < j

abbrev Mask := Nat → Bool
variable (d : Evidence)
def respects (t : Nat → Nat) :=
  ∀ i ∈ d.ids, ∀ j ∈ d.ids, d.before i j = true → t i < t j

def closed (m : Mask) :=
  ∀ i ∈ d.ids, ∀ j ∈ d.ids, d.before i j = true → m j = true → m i = true

def atTime (t : Nat → Nat) (cut : Nat) : Mask := fun i => decide (t i < cut)

theorem boundedIds (ids : List Nat) : ∃ n, ∀ i ∈ ids, i < n := by
  induction ids with
  | nil => exact ⟨0,by simp⟩
  | cons i xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max (i+1) n,?_⟩
    intro j m
    rcases List.mem_cons.mp m with e|e
    · omega
    have := h j e
    omega

theorem possible (m : Mask) : closed d m ↔ ∃ t cut, respects d t ∧
    ∀ i ∈ d.ids, atTime t cut i = m i := by
  constructor
  · intro cl
    obtain ⟨n,h⟩ := boundedIds d.ids
    refine ⟨fun i => if m i then i else n+i,n,?_,?_⟩
    · intro i a j b edge
      have lt := d.numbered i a j b edge
      have p := cl i a j b edge
      cases e : m i <;> cases f : m j <;> simp [e,f] at p ⊢ <;> omega
    intro i a
    have := h i a
    unfold atTime
    cases e : m i <;> simp [e] <;> omega
  rintro ⟨t,k,ord,eq⟩ i a j b edge
  rw [←eq i a,←eq j b]
  simp only [atTime,decide_eq_true_eq]
  exact Nat.lt_trans (ord i a j b edge)

def sortedIds (m : Mask) := d.ids.filter m ++ d.ids.filter (fun i => !(m i))
def line (m : Mask) : HistoryAtCut :=
  ⟨d.prior,(sortedIds d m).map d.part,by
    intro b h
    rw [ChoiceLossBook.mem_append] at h
    rcases h with a|a
    · exact d.priorGood b a
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    apply d.good
    rw [sortedIds,ChoiceLossBook.mem_append] at u
    rcases u with e|e <;> exact (List.mem_filter.mp e).1⟩

def countEarly (m : Mask) := (d.ids.filter m).length
theorem bound (m : Mask) : countEarly d m ≤ (line d m).disputed.length := by
  simp [countEarly,line,sortedIds]; omega

theorem amount (m : Mask) (c : File minorFile) :
    value c (line d m) (countEarly d m) =
      answer c (d.prior ++ (d.ids.filter m).map d.part) := by
  unfold value line countEarly sortedIds
  simp only [List.map_append]
  generalize d.ids.filter m = xs
  generalize (d.ids.filter (fun i => !(m i))).map d.part = ys
  suffices h : (xs.map d.part ++ ys).take xs.length = xs.map d.part by rw [h]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.take,ih]

def masks : List Nat → List Mask
  | [] => [fun _ => false]
  | i::xs => ((masks xs).map (fun f j => if j = i then true else f j)) ++
             ((masks xs).map (fun f j => if j = i then false else f j))

theorem exhaustive (xs : List Nat) (m : Mask) :
    ∃ f ∈ masks xs, ∀ i ∈ xs, f i = m i := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self ..,by simp⟩
  | cons i xs ih =>
    obtain ⟨f,h,e⟩ := ih
    refine ⟨fun j => if j = i then m i else f j,?_,?_⟩
    · rw [masks,ChoiceLossBook.mem_append]
      cases m i
      · exact .inr (List.mem_map.mpr ⟨f,h,rfl⟩)
      exact .inl (List.mem_map.mpr ⟨f,h,rfl⟩)
    intro j a
    rcases List.mem_cons.mp a with rfl|u
    · simp
    simp only
    split
    · subst j; rfl
    exact e j u

def legalMask (m : Mask) :=
  d.ids.all fun i => d.ids.all fun j => !(d.before i j) || !(m j) || m i

theorem legal_exact (m : Mask) : legalMask d m = true ↔ closed d m := by
  unfold legalMask closed
  simp only [List.all_eq_true]
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  apply forall_congr'; intro j
  apply forall_congr'; intro _
  cases d.before i j <;> cases m j <;> cases m i <;> decide

def found (os : List Observation) := (masks d.ids).any fun m =>
  legalMask d m && os.all fun o =>
    let v := value o.file (line d m) (countEarly d m)
    decide (o.lower ≤ v ∧ v ≤ o.upper)

theorem sameFilter (xs : List Nat) (m f : Mask) (e : ∀ i ∈ xs, m i = f i) :
    xs.filter m = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have a := e i (List.mem_cons_self ..)
    have b := ih fun j h => e j (List.mem_cons_of_mem _ h)
    simp [List.filter,a,b]

variable (os : List Observation) (e : Expenses) (xs : List BookShareHistory.Row)
  (zs : List BookBeneficiary.Point) (r : Policy)

def compatible := ∃ core, common e xs zs r minorFile core ∧
  ∃ t cut, respects d t ∧
    (∀ o ∈ os, fits (line d (atTime t cut)) o (countEarly d (atTime t cut))) ∧
    ∀ o, realized (line d (atTime t cut)) e xs zs r core o (countEarly d (atTime t cut))

theorem partial105 (start : View minorFile) :
    compatible d os e xs zs r ↔ background e xs zs ∧ found d os = true := by
  unfold found
  simp only [List.any_eq_true,Bool.and_eq_true,legal_exact,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨core,h,t,cut,ord,ok,_⟩
    obtain ⟨f,m,eq⟩ := exhaustive d.ids (atTime t cut)
    have cl := (possible d (atTime t cut)).mpr ⟨t,cut,ord,fun _ _ => rfl⟩
    refine ⟨(core105 e xs zs r start).mp ⟨core,h⟩,f,m,?_,?_⟩
    · intro i a j b edge
      rw [eq i a,eq j b]
      exact cl i a j b edge
    intro o a
    have v := ok o a
    unfold fits at v
    simp only [amount,sameFilter _ _ _ eq] at v ⊢
    exact v
  rintro ⟨bg,m,_,cl,ok⟩
  obtain ⟨core,h⟩ := (core105 e xs zs r start).mpr bg
  obtain ⟨t,k,ord,eq⟩ := (possible d m).mp cl
  refine ⟨core,h,t,k,ord,?_,fun o => realizedAt _ e xs zs r core h o _ (bound d _)⟩
  intro o a
  unfold fits
  have v := ok o a
  simp only [amount,sameFilter _ _ _ eq] at v ⊢
  exact v

theorem unchanged (m f : Mask) (c : File minorFile) (time : 7 ≤ c.window.last) :
    bottom (view c (line d m)) = bottom (view c (line d f)) ∧
    top (view c (line d m)) = top (view c (line d f)) := by
  have mem (g : Mask) (i : Nat) : i ∈ sortedIds d g ↔ i ∈ d.ids := by
    simp only [sortedIds,ChoiceLossBook.mem_append,List.mem_filter]
    cases g i <;> simp
  have le (a b : Mask) : answer c (d.prior ++ (sortedIds d a).map d.part) ≤
      answer c (d.prior ++ (sortedIds d b).map d.part) := by
    have cov : Surety.Deadline.coveredUnits (unpaid c) (d.prior ++ (sortedIds d a).map d.part) ≤
        Surety.Deadline.coveredUnits (unpaid c) (d.prior ++ (sortedIds d b).map d.part) := by
      apply BookBands.coverage_mono
      rintro i _ ⟨x,h,v⟩
      refine ⟨x,?_,v⟩
      simp only [ChoiceLossBook.mem_append,List.mem_map,mem] at h ⊢
      exact h
    unfold answer
    omega
  rw [(endpoints c _ time).1,(endpoints c _ time).1,(endpoints c _ time).2,(endpoints c _ time).2]
  simp only [value,List.take_length]
  exact ⟨rfl,Nat.le_antisymm (le m f) (le f m)⟩

def caseFile (edge : Bool) : Evidence where
  prior := []
  ids := [0,1]
  part := fun i => if i = 0 then y else BookFilingIntersection.a
  before := fun i j => edge && decide (i < j)
  priorGood := by simp
  good := by
    intro i _
    simp only
    split <;> unfold valid <;> decide
  numbered := fun _ _ _ _ h => of_decide_eq_true ((Bool.and_eq_true ..).mp h).2

theorem evidenceChanges : found (caseFile false) rows = true ∧ found (caseFile true) rows = false :=
  ⟨rfl,rfl⟩

def uniform (core : Core) := ∀ policy : Policy,
  common e xs zs policy minorFile core ∧
  ∀ facts : Evidence, ∀ m, closed facts m →
    (∃ t cut, respects facts t ∧ ∀ i ∈ facts.ids, atTime t cut i = m i) ∧
    ∀ o, realized (line facts m) e xs zs policy core o (countEarly facts m)

theorem uniform105 (start : View minorFile) :
    (∃ core, uniform e xs zs core) ↔ background e xs zs := by
  constructor
  · rintro ⟨core,h⟩
    exact (core105 e xs zs .common start).mp ⟨core,(h .common).1⟩
  intro bg
  obtain ⟨core,h⟩ := (core105 e xs zs .common start).mpr bg
  refine ⟨core,?_⟩
  intro policy
  have same : common e xs zs policy minorFile core := by
    refine ⟨h.1,h.2.1,?_⟩
    intro g totalG ord
    have weak : follows .common g := by
      intro x y _ _ eq
      change x = y at eq
      rw [eq]
      exact Nat.le_refl _
    exact ⟨totalG,ord,(h.2.2 g totalG weak).2.2⟩
  exact ⟨same,fun facts m cl => ⟨(possible facts m).mp cl,fun o =>
    realizedAt _ e xs zs policy core same o _ (bound facts m)⟩⟩

theorem witness105 :
    ∃ core, uniform BookSameData.bill [] BookEditionsTests.points core :=
  (uniform105 _ _ _ BookSameData.firstDay).mpr BookAcrossPayments.bg

end Obligations.Audit.BookCutPartial
