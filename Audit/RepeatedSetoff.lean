import Audit.RepeatedSecurity

namespace Obligations.Audit.Repeated.Posting
open Consistency Composition Discharge Setoff SetoffPostingConsistency

variable {P I : Type}
abbrev Rows (P : Type) := List (Record String P)
abbrev Data (P : Type) := Assessment (Book String P × List (Notice P)) Unit

private theorem base_eq {x y rs : Rows P} {ms : List Match}
    (l : PairedRecords x rs ms) (r : PairedRecords y rs ms) : x = y := by
  have recover {b rows : Rows P} {xs : List Match} (h : PairedRecords b rows xs) :
      rows.drop (xs.length * 2) = b := by
    induction h with
    | initial => rfl
    | post _ _ _ _ _ _ _ ih => rw [List.length_cons,Nat.succ_mul]; exact ih
  exact (recover l).symm.trans (recover r)

private def pick (id : String) (ms : List Match) := ms.filter (·.declaration == id)

/-- К ранее проведённым парам добавляем только пары одного заявления.
При этом сохраняются реквизиты обеих записей каждого сопоставления. -/
private theorem add {base rows old : Rows P} {ms prior : List Match}
    (src : PairedRecords base rows ms) (left : PairedRecords base old prior) (id : String)
    (fresh : pick id prior = []) :
    ∃ rs xs, PairedRecords base rs xs ∧
      ∀ k, pick k xs = if k = id then pick k ms else pick k prior := by
  induction src with
  | initial =>
    refine ⟨_,_,left,fun k => ?_⟩
    by_cases h : k = id
    · subst k; simpa using fresh
    · simp [h]
  | post _ m active passive key known target ih =>
    obtain ⟨rs,xs,paired,keep⟩ := ih
    by_cases belongs : m.declaration = id
    · refine ⟨_,_,.post paired m active passive key known target,fun k => ?_⟩
      by_cases h : k = id
      · subst k
        simpa [pick,List.filter,belongs] using keep id
      · simpa [pick,List.filter,belongs,(beq_eq_false_iff_ne _ _).mpr (Ne.symm h),h] using keep k
    · refine ⟨_,_,paired,fun k => ?_⟩
      rw [keep]
      by_cases h : k = id
      · subst k; simp [pick,List.filter,(beq_eq_false_iff_ne _ _).mpr belongs]
      · simp [h]

private theorem pick_reverse (id : String) (xs : List Match) :
    pick id xs.reverse = (pick id xs).reverse := by
  have join (f : Match → Bool) (l r : List Match) :
      (l ++ r).filter f = l.filter f ++ r.filter f := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases h : f x <;> simp [List.filter,h,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold pick at *
    cases h : x.declaration == id <;> simp [List.filter,List.reverse_cons,join,h,ih]

variable [DecidableEq P]
def ids (a : Data P) := a.history.2.eraseDups.map (·.id)
def base (a : Data P) := (sourceBook a.history.1 (ids a)).records
def frame (a : Data P) := {a.history.1.throughDate a.knownThrough with records := []}

def Supported (a : I → Data P) := ∃ keys : List String,
  ∀ i rule id n, (model P).derives (a i) rule id n → n ≠ 0 → id ∈ keys

theorem necessary (a : I → Data P) (joint : Together (model P) a) : Supported a := by
  obtain ⟨r,w⟩ := joint
  refine ⟨r.entries.map (·.declaration),?_⟩
  intro i rule id n d pos
  have amount : n = 2 * r.applied id := (w i).2 rule id n d
  apply Classical.byContradiction
  intro missing
  have empty : pick id r.entries = [] := by
    cases e : pick id r.entries with
    | nil => rfl
    | cons x xs =>
      obtain ⟨m,h⟩ := List.mem_filter.mp (show x ∈ pick id r.entries by rw [e]; exact .head _)
      exact False.elim (missing (List.mem_map.mpr ⟨x,m,eq_of_beq h⟩))
  apply pos
  rw [amount]
  change 2 * (pick id r.entries).foldl (fun n x => n+x.units) 0 = 0
  rw [empty]
  rfl

private def amount (ms : List Match) (k : String) :=
  2 * (pick k ms.reverse).foldl (fun n x => n+x.units) 0

private theorem eq_amount {ms xs : List Match} {k : String} (h : pick k ms = pick k xs) :
    amount ms k = amount xs k := by simp only [amount,pick_reverse,h]

private theorem construct (a : I → Data P) (i₀ : I)
    (pairs : Pairwise (fun i => Witness (model P) (a i))) (keys : List String) :
    ∃ rs xs, PairedRecords (base (a i₀)) rs xs ∧
      (∀ k, k ∉ keys → pick k xs = []) ∧
      ∀ k ∈ keys, ∀ i rule n, (model P).derives (a i) rule k n → n = amount xs k := by
  induction keys with
  | nil => exact ⟨_,_,.initial,fun _ _ => rfl,by simp⟩
  | cons id keys ih =>
    obtain ⟨rows,prior,left,empty,good⟩ := ih
    by_cases duplicate : id ∈ keys
    · refine ⟨_,_,left,fun k h => empty k (fun m => h (.tail _ m)),fun k mem => good k ?_⟩
      rcases List.mem_cons.mp mem with rfl | m
      · exact duplicate
      · exact m
    by_cases used : ∃ i rule n, (model P).derives (a i) rule id n
    · obtain ⟨i,rule,n,d⟩ := used
      obtain ⟨src,l,r⟩ := pairs i₀ i
      obtain ⟨rs,xs,paired,keep⟩ := add l.1.1 left id (empty id duplicate)
      refine ⟨_,_,paired,?_,?_⟩
      · intro k h
        have ne : k ≠ id := fun e => h (List.mem_cons.mpr (.inl e))
        rw [keep,if_neg ne,empty k (fun m => h (.tail _ m))]
      · intro k mem j rule' v d'
        by_cases same : k = id
        · subst k
          obtain ⟨joint,w,q⟩ := pairs i j
          have eq : v = 2 * src.applied id := (show v = 2 * joint.applied id from q.2 _ _ _ d').trans
            ((show n = 2 * joint.applied id from w.2 _ _ _ d).symm.trans (r.2 _ _ _ d))
          rw [eq_amount ((keep id).trans (if_pos rfl))]
          simpa only [amount,List.reverse_reverse] using eq
        · have m := (List.mem_cons.mp mem).resolve_left same
          exact (good k m j rule' v d').trans (eq_amount ((keep k).trans (if_neg same))).symm
    · refine ⟨_,_,left,fun k h => empty k (fun m => h (.tail _ m)),?_⟩
      intro k mem j rule v d
      rcases List.mem_cons.mp mem with rfl | m
      · exact False.elim (used ⟨j,rule,v,d⟩)
      · exact good k m j rule v d

theorem joint_iff (a : I → Data P) (i₀ : I) :
    Together (model P) a ↔ Pairwise (fun i => Witness (model P) (a i)) ∧ Supported a := by
  constructor
  · rintro ⟨r,w⟩
    exact ⟨fun i j => ⟨r,w i,w j⟩,necessary a ⟨r,w⟩⟩
  rintro ⟨pairs,keys,bound⟩
  obtain ⟨rs,xs,paired,empty,good⟩ := construct a i₀ pairs keys
  let r : Result P := ⟨(a i₀).knownThrough,{frame (a i₀) with records := rs},xs.reverse⟩
  refine ⟨r,fun i => ?_⟩
  obtain ⟨v,l,t⟩ := pairs i₀ i
  have b : base (a i₀) = base (a i) := base_eq l.1.1 t.1.1
  have fr : frame (a i₀) = frame (a i) :=
    congrArg (fun book : Book String P => {book with records := []}) (l.1.2.1.symm.trans t.1.2.1)
  have cert : r.PairedToSource (a i).history.1 (a i).history.2 := by
    change PairedRecords (base (a i)) rs xs.reverse.reverse
    rw [List.reverse_reverse,← b]
    exact paired
  refine ⟨⟨cert,?_,other_records_preserved _ _ _ cert⟩,?_⟩
  · exact congrArg (fun book : Book String P => {book with records := rs}) fr
  · intro rule k n d
    change n = amount xs k
    by_cases h : k ∈ keys
    · exact good k h i rule n d
    · have zero : n = 0 := Classical.byContradiction (fun ne => h (bound i rule k n d ne))
      simp [zero,amount,pick_reverse,empty k h]

end Obligations.Audit.Repeated.Posting
