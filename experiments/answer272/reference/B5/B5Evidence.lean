import B5Facts
/-! Предмет проверки — неизменность результата по заданному вопросу
на непустом классе историй. В частности, Option.none не равен some 0. -/
namespace B5.Evidence
variable {H A : Type}

def Answer (scope : H → Prop) (q : H → Option A) (a : A) : Prop :=
  (∃ h, scope h) ∧ ∀ h, scope h → q h = some a

theorem certainUnique {scope : H → Prop} {q : H → Option A} {a b : A}
    (ha : Answer scope q a) (hb : Answer scope q b) : a = b := by
  obtain ⟨h,w⟩ := ha.1
  exact Option.some.inj ((ha.2 h w).symm.trans (hb.2 h w))

theorem refinement {r s : H → Prop} (restrict : ∀ h, s h → r h)
    (live : ∃ h, s h) {q : H → Option A} {a : A} (old : Answer r q a) :
    Answer s q a :=
  ⟨live,fun h u => old.2 h (restrict h u)⟩

theorem expand {r s : H → Prop} (inclusion : ∀ h, r h → s h)
    {q : H → Option A} {a : A} (old : Answer r q a) :
    Answer s q a ↔ ∀ h, s h → ¬ r h → q h = some a := by
  constructor
  · exact fun c h u _ => c.2 h u
  intro agreed
  obtain ⟨h,w⟩ := old.1
  refine ⟨⟨h,inclusion h w⟩,fun t v => ?_⟩
  by_cases present : r t
  · exact old.2 t present
  exact agreed t v present

theorem newWitness {r s : H → Prop} (inclusion : ∀ h, r h → s h)
    {q : H → Option A} {a : A} (old : Answer r q a) :
    (¬ Answer s q a) ↔ ∃ t, s t ∧ ¬ r t ∧
       (q t = none ∨ ∃ b, q t = some b ∧ b ≠ a) := by
  rw [expand inclusion old]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro t present added
    cases eq : q t with
    | none => exact False.elim (no ⟨t,present,added,.inl eq⟩)
    | some b =>
      by_cases e : b = a
      · rw [e]
      exact False.elim (no ⟨t,present,added,.inr ⟨b,eq,e⟩⟩)
  rintro ⟨t,p,u,k|⟨b,k,h⟩⟩ yes
  · rw [yes t p u] at k; contradiction
  exact h (Option.some.inj (k.symm.trans (yes t p u)))

theorem stopped {r : H → Prop} {q : H → Option A} {t : H} (h : r t)
    (stop : q t = none) (a : A) : ¬ Answer r q a := by
  intro yes
  rw [yes.2 t h] at stop
  contradiction

theorem filterExact {r : H → Prop} {q : H → Option A} {a : A}
    (admissible : H → Prop) (live : ∃ h, r h ∧ admissible h) :
    Answer (fun h => r h ∧ admissible h) q a ↔
    ∀ h, r h → q h ≠ some a → ¬ admissible h := by
  constructor
  · exact fun h t u no v => no (h.2 t ⟨u,v⟩)
  intro all
  exact ⟨live, fun t h => Classical.byContradiction fun no => all t h.1 no h.2⟩

/-- Открытая полная ведомость не мешает частичному выводу, если ответ
подтверждён отдельно и для остановившейся ветви. -/
theorem twoChecks (left right : H → Option A) {scope : H → Prop} {a : A} :
    Answer scope left a ∧ Answer scope right a ↔
    Answer (fun w : H × Bool => scope w.1)
      (fun w => if w.2 then right w.1 else left w.1) a := by
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨t,h⟩ := l.1
    refine ⟨⟨(t,false),h⟩,?_⟩
    rintro ⟨h,b⟩ e
    cases b
    · exact l.2 h e
    · exact r.2 h e
  intro both
  obtain ⟨⟨h,_⟩,u⟩ := both.1
  exact ⟨⟨⟨h,u⟩,fun t v => both.2 (t,false) v⟩,⟨⟨h,u⟩,fun t v => both.2 (t,true) v⟩⟩

theorem notByOmission :
    let q := fun h : Bool => if h then none else some 0
    Answer (· = false) q 0 ∧ ¬ Answer (fun _ => True) q 0 := by
  refine ⟨⟨⟨false,rfl⟩,?_⟩, stopped (t := true) trivial rfl 0⟩
  intro h e
  rw [e]
  rfl
end B5.Evidence
