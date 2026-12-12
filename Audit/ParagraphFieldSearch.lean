import Audit.ParagraphSharedFields

namespace Obligations.Audit.ParagraphFieldSearch
open Consistency Paragraphs ParagraphFields ParagraphSharedFields

local instance : DecidableEq Chapter := by intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    · exact isFalse (by intro eq; cases eq; exact num rfl)
  · exact isFalse (by intro eq; cases eq; exact same rfl)

variable {K : Type} {V : K → Type} [DecidableEq K] [∀ k, DecidableEq (V k)]
abbrev Rows (K : Type) (V : K → Type) := Paragraph → List (Report K V)

def writes (rows : Rows K V) (p : Paragraph) (k : K) := (rows p).any fun r => (r k).isSome

private def multiple : List Paragraph → Bool
  | [] => false
  | p :: rest => rest.any fun q => decide (q ≠ p)

def shared (rows : Rows K V) (k : K) :=
  multiple (ParagraphReview.paragraphs.filter fun p => writes rows p k)

theorem shared_exact (rows : Rows K V) (k : K) : shared rows k = true ↔
    ∃ p q, p ≠ q ∧ writes rows p k = true ∧ writes rows q k = true := by
  let writers := ParagraphReview.paragraphs.filter fun p => writes rows p k
  have membership (p : Paragraph) : p ∈ writers ↔ writes rows p k = true := by simp [writers,List.mem_filter,ParagraphReview.covers]
  simp only [← membership]
  change multiple writers = true ↔ _
  cases writers with
  | nil => simp [multiple]
  | cons p rest =>
    simp only [multiple,List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨q,mem,diff⟩; exact ⟨q,p,diff,.tail _ mem,.head _⟩
    · rintro ⟨x,y,diff,hx,hy⟩
      by_cases xp : x = p
      · subst x; exact ⟨y,(List.mem_cons.mp hy).resolve_left (Ne.symm diff),Ne.symm diff⟩
      · exact ⟨x,(List.mem_cons.mp hx).resolve_left xp,xp⟩

private def unique [DecidableEq α] : List α → List α
  | [] => []
  | v :: vs =>
    let tail := unique vs
    if v ∈ tail then tail else v :: tail

private theorem unique_mem [DecidableEq α] (v : α) (vs : List α) : v ∈ unique vs ↔ v ∈ vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [unique]
    split
    · rename_i mem
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => ih.mp (eq ▸ mem)) id⟩
    · simp [List.mem_cons,ih]

private def values (rows : Rows K V) (k : K) :=
  unique (ParagraphReview.paragraphs.bind fun p => (rows p).bind fun r => (r k).toList)

private theorem values_exact (rows : Rows K V) (k : K) (v : V k) :
    v ∈ values rows k ↔ ∃ p r, r ∈ rows p ∧ r k = some v := by
  unfold values
  simp only [unique_mem,Composition.member_bind,ParagraphReview.covers,true_and]
  apply exists_congr
  intro p
  apply exists_congr
  intro r
  cases r k <;> simp [Option.toList,eq_comm]

/-- Если никакая выбранная строка не называет значение, поле остаётся
свободным даже при бесконечном типе значений. -/
private def options (rows : Rows K V) (base : Report K V) (k : K) : List (Option (V k)) :=
  match base k with
  | some v => [some v]
  | none => if shared rows k then none :: (values rows k).map some else [none]

private def put (r : Report K V) (k : K) (v : Option (V k)) : Report K V :=
  fun j => if eq : k = j then eq ▸ v else r j

private def enumerate (opts : (k : K) → List (Option (V k))) : List K → Report K V → List (Report K V)
  | [],r => [r]
  | k::ks,r =>
    let tails := enumerate opts ks r
    (opts k).bind fun v => tails.map fun out => put out k v

private theorem enumerate_exact (opts : (k : K) → List (Option (V k))) (ks : List K)
    (start out : Report K V) : out ∈ enumerate opts ks start ↔
    (∀ k ∈ ks, out k ∈ opts k) ∧ (∀ k, k ∉ ks → out k = start k) := by
  induction ks generalizing out with
  | nil => simp [enumerate]; exact ⟨fun eq k => congrFun eq k,funext⟩
  | cons k ks ih =>
    rw [enumerate,Composition.member_bind]
    constructor
    · rintro ⟨v,hv,mem⟩
      obtain ⟨r,old,rfl⟩ := List.mem_map.mp mem
      obtain ⟨known,free⟩ := (ih r).mp old
      constructor
      · intro j hj
        by_cases same : k = j
        · subst j; simpa [put] using hv
        · simpa [put,same] using known j ((List.mem_cons.mp hj).resolve_left (Ne.symm same))
      · intro j hj
        simp only [List.mem_cons,not_or] at hj
        simpa [put,Ne.symm hj.1] using free j hj.2
    · rintro ⟨known,free⟩
      let r : Report K V := if k ∈ ks then out else put out k (start k)
      have rest : r ∈ enumerate opts ks start := by
        apply (ih r).mpr
        constructor
        · intro j hj
          by_cases mem : k ∈ ks
          · simpa [r,mem] using known j (.tail _ hj)
          · have diff : k ≠ j := by rintro rfl; exact mem hj
            simpa [r,mem,put,diff] using known j (.tail _ hj)
        · intro j hj
          by_cases eq : k = j
          · subst j; simp [r,hj,put]
          · have outside : j ∉ k::ks := by simp [Ne.symm eq,hj]
            by_cases mem : k ∈ ks <;> simp [r,mem,put,eq,free j outside]
      refine ⟨out k,known k (.head _),List.mem_map.mpr ⟨r,rest,?_⟩⟩
      funext j
      by_cases eq : k = j
      · subst j; simp [put]
      · by_cases mem : k ∈ ks <;> simp [r,mem,put,eq]

private def hasBindings (common : List K) (binding row : Report K V) :=
  common.all fun k => (binding k).isSome || (row k).isNone

private abbrev permitted (keys : List K) (rows : Rows K V) :=
  hasBindings (V := V) (keys.filter (shared rows))

def survivors (keys : List K) (rows : Rows K V) (base : Report K V) : List (Report K V) :=
  let common := keys.filter (shared rows)
  (enumerate (options rows base) keys base).filter fun binding =>
    supported keys (fun p => (rows p).filter (hasBindings common binding)) binding

private theorem automatic (keys : List K) (full : ∀ k, k ∈ keys) (rows : Rows K V) (b : Report K V) :
    separates keys b (fun p => (rows p).filter (permitted keys rows b)) := by
  intro p q diff u hu _ v hv _ k x y hx hy
  obtain ⟨mu,ok⟩ := List.mem_filter.mp hu
  obtain ⟨mv,_⟩ := List.mem_filter.mp hv
  have wu : writes rows p k = true := List.any_eq_true.mpr ⟨u,mu,by simp [hx]⟩
  have wv : writes rows q k = true := List.any_eq_true.mpr ⟨v,mv,by simp [hy]⟩
  have sh := (shared_exact rows k).mpr ⟨p,q,diff,wu,wv⟩
  have test := List.all_eq_true.mp ok k (List.mem_filter.mpr ⟨full k,sh⟩)
  simpa [sh,hx] using test

/-- Любой исход дела с подходящей строкой в каждом параграфе представлен
среди сохранённых ветвей. Пустое поле общей ведомости не предписывает
значение в полном исходе. -/
theorem represents (keys : List K) (full : ∀ k, k ∈ keys) (rows : Rows K V) (base : Report K V)
    (o : Outcome K V) (fits : extendsReport o base) (localOk : ∀ p, ∃ row ∈ rows p, extendsReport o row) :
    ∃ b ∈ survivors keys rows base, extendsReport o b ∧
      ∀ p, ∃ row ∈ (rows p).filter (permitted keys rows b), extendsReport o row := by
  let b : Report K V := fun k => match base k with
    | some v => some v
    | none => if shared rows k && decide (o k ∈ values rows k) then some (o k) else none
  have extendsB : extendsReport o b := by
    intro k v h
    cases orig : base k with
    | some x => simp [b,orig] at h; exact h ▸ fits k x orig
    | none => simp only [b,orig] at h; split at h <;> simp_all
  have listed : b ∈ enumerate (options rows base) keys base := by
    apply (enumerate_exact ..).mpr
    constructor
    · intro k _
      cases orig : base k with
      | some x => simp [b,options,orig]
      | none =>
        by_cases sh : shared rows k = true <;> by_cases has : o k ∈ values rows k <;>
          simp [b,options,orig,sh,has]
    · intro k hk; exact False.elim (hk (full k))
  have pruned (p : Paragraph) : ∃ row ∈ (rows p).filter (permitted keys rows b), extendsReport o row := by
    obtain ⟨r,mem,matchRow⟩ := localOk p
    refine ⟨r,List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩,matchRow⟩
    intro k common
    have sh := (List.mem_filter.mp common).2
    cases hr : r k with
    | none => simp [hr]
    | some x =>
      have inList := (values_exact rows k x).mpr ⟨p,r,mem,hr⟩
      have actual := matchRow k x hr
      cases orig : base k <;> simp [b,orig,sh,actual,inList]
  exact ⟨b,List.mem_filter.mpr ⟨listed,(supported_exact keys full _ b (automatic keys full rows b) o).mpr
    ⟨o,extendsB,pruned⟩⟩,extendsB,pruned⟩

theorem existence_exact (keys : List K) (full : ∀ k, k ∈ keys) (rows : Rows K V) (base : Report K V)
    (fallback : Outcome K V) :
    (∃ b, b ∈ survivors keys rows base) ↔ ∃ o, extendsReport o base ∧ ∀ p, ∃ row ∈ rows p, extendsReport o row := by
  constructor
  · rintro ⟨b,found⟩
    obtain ⟨generated,pass⟩ := List.mem_filter.mp found
    obtain ⟨o,hb,localOk⟩ := (supported_exact keys full _ b (automatic keys full rows b) fallback).mp pass
    refine ⟨o,?_,?_⟩
    · intro k v set
      have one := ((enumerate_exact ..).mp generated).1 k (full k)
      have same : b k = some v := by simpa [options,set] using one
      exact hb k v same
    · intro p
      obtain ⟨r,mem,matchRow⟩ := localOk p
      exact ⟨r,(List.mem_filter.mp mem).1,matchRow⟩
  · rintro ⟨o,fits,localOk⟩
    obtain ⟨b,found,_⟩ := represents keys full rows base o fits localOk
    exact ⟨b,found⟩

theorem registry_exact (keys : List K) (full : ∀ k, k ∈ keys) (rows : Rows K V) (roots : List (Report K V))
    (fallback : Outcome K V) (parts : Paragraph → Family.Part H R (Outcome K V))
    (domain : Assessment H R → Prop) (possible : Assessment H R → Outcome K V → Prop) (a : Assessment H R)
    (legal : ∀ o, possible a o ↔ ∃ base ∈ roots, extendsReport o base)
    (coverage : ∀ p o, (∃ row ∈ rows p, extendsReport o row) ↔
      ((parts p).applies a → Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o))) :
    (∃ base ∈ roots, ∃ b, b ∈ survivors keys rows base) ↔ ∃ o, Composition.Witness (Family.model parts domain possible) a o := by
  constructor
  · rintro ⟨base,mem,b,found⟩
    obtain ⟨o,common,partsOk⟩ := (existence_exact keys full rows base fallback).mp ⟨b,found⟩
    exact ⟨o,(Family.witness_iff ..).mpr ⟨(legal o).mpr ⟨base,mem,common⟩,fun p => (coverage p o).mp (partsOk p)⟩⟩
  · rintro ⟨o,w⟩
    obtain ⟨global,all⟩ := (Family.witness_iff ..).mp w
    obtain ⟨base,mem,common⟩ := (legal o).mp global
    exact ⟨base,mem,(existence_exact keys full rows base fallback).mpr ⟨o,common,fun p => (coverage p o).mpr (all p)⟩⟩

section Examples
open Court CourtAwardHistory.Examples CourtCappedHistory

private def pending : Cut String String :=
  ⟨beforeDecision.cut,beforeDecision.knownThrough,beforeDecision.ledger.file,20⟩

private def courtRows :=
  let a := (pending.view hearing).assessment
  let range := CourtAwardRange.awards a.history.accrued.amount a.history.floor a.reading
  alternatives range (monetaryRows hearing pending (CourtAwardCandidates.amounts range))

private def keys := [Field.award,Field.balances]

#guard shared courtRows .award && !shared courtRows .balances
#guard (survivors keys courtRows (fun _ => none)).map (fun b => b .award) ==
  ([12,13,14,15,16,17,18,19,20] : List Nat).map some

#guard (survivors keys (alternatives (.interval 12 12) [account 16 (16,4)]) (fun _ => none)).isEmpty

/-- При отсутствии записи у каждого параграфа свободное поле остаётся
свободным; явно установленный пробел является самостоятельным значением. -/
private def openRows : Rows Unit (fun _ => Option Nat)
  | ⟨.security,⟨4,_⟩⟩ | ⟨.liability,⟨2,_⟩⟩ => [fun _ => none,fun _ => some none]
  | _ => [fun _ => none]

#guard (survivors [()] openRows (fun _ => none)).map (fun r => r ()) == [none,some none]

end Examples
end Obligations.Audit.ParagraphFieldSearch
