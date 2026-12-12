import Audit.NoticeCopies

namespace Obligations.Audit.NoticeRestriction
open ClaimTransfer NoticeScenarios
open Surety (Moment)
variable {K P : Type}

def hide (t : Moment) (original chosen : Notice K P) : Notice K P :=
  if original.delivery = .unproved then
    match chosen.delivery with
    | .received d => if t.before d then {chosen with delivery := .notDelivered} else chosen
    | _ => chosen
  else chosen

def restrict (t : Moment) : List (Notice K P) → List (Notice K P) → List (Notice K P)
  | n::ns,m::ms => hide t n m :: restrict t ns ms
  | _,_ => []

variable (t u : Moment) (days : List Moment)

theorem trans (v : Moment) (a : u.before t = false) (b : v.before u = false) :
    v.before t = false := by
  simp [Moment.before] at *
  omega

theorem earlier (v : Moment) (a : u.before t = false) (b : u.before v = true) :
    t.before v = true := by
  simp [Moment.before] at *
  omega

theorem compose (ns ms : List (Notice K P)) (le : u.before t = false) :
    restrict t ns (restrict u ns ms) = restrict t ns ms := by
  induction ns generalizing ms with
  | nil => rfl
  | cons n ns ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      rw [restrict,restrict,restrict,ih]
      by_cases unknown : n.delivery = .unproved
      · cases d : m.delivery <;> try simp [hide,unknown,d]
        rename_i stamp
        cases e : u.before stamp with
        | false => simp [hide,unknown,d,e]
        | true => simp [hide,unknown,d,e,earlier t u stamp le e]
      · simp [hide,unknown]

theorem projected (ns ms : List (Notice K P)) (h : Resolves u days ns ms) :
    Resolves t days ns (restrict t ns ms) := by
  induction h with
  | nil => exact .nil
  | @cons n m ns ms r _ ih =>
    rw [restrict]
    refine .cons ?_ ih
    unfold Resolution at r ⊢
    split at r
    · rename_i unknown
      rw [if_pos unknown]
      rcases r with rfl|⟨d,mem,lo,_,rfl⟩
      · left; simp [hide,unknown]
      · cases seen : t.before d with
        | true => left; simp [hide,unknown,seen]
        | false => exact .inr ⟨d,mem,lo,seen,by simp [hide,unknown,seen]⟩
    · rename_i known
      simp [hide,known,r]

theorem fixed (ns ms : List (Notice K P)) (h : Resolves t days ns ms) :
    restrict t ns ms = ms := by
  induction h with
  | nil => rfl
  | cons r _ ih =>
    rw [restrict,ih]
    unfold Resolution at r
    split at r
    · rename_i unknown
      rcases r with rfl|⟨_,_,_,seen,rfl⟩
      · simp [hide,unknown]
      · simp [hide,unknown,seen]
    · rename_i known
      simp [hide,known]

theorem extend (ns ms : List (Notice K P)) (h : Resolves t days ns ms)
    (le : u.before t = false) : Resolves u days ns ms := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    refine .cons ?_ ih
    unfold Resolution at r ⊢
    split at r
    · rw [if_pos (by assumption)]
      rcases r with e|⟨d,m,lo,hi,e⟩
      · exact .inl e
      · exact .inr ⟨d,m,lo,trans d t u hi le,e⟩
    · rw [if_neg (by assumption)]; exact r

theorem full_projection (ns ms : List (Notice K P)) (le : u.before t = false) :
    ms ∈ scenarios t days ns ↔
      ∃ last ∈ scenarios u days ns, restrict t ns last = ms := by
  rw [NoticeScenarios.exact]
  constructor
  · intro h
    exact ⟨ms,(NoticeScenarios.exact ..).mpr (extend t u days _ _ h le),fixed t days _ _ h⟩
  · rintro ⟨last,h,rfl⟩
    exact projected t u days _ _ ((NoticeScenarios.exact ..).mp h)

theorem lookup (key : D) [DecidableEq D] (ys : List (NoticeCopies.Item D K P))
    (ms : List (Notice K P)) (h : Resolves u days (ys.map NoticeCopies.letter) ms)
    (distinct : EvidenceCopies.Separate ys) (y : NoticeCopies.Item D K P)
    (mem : y ∈ ys) (id : y.key = key) :
    NoticeCopies.assigned key ys (restrict t (ys.map NoticeCopies.letter) ms) =
      (NoticeCopies.assigned key ys ms).map (hide t (NoticeCopies.letter y)) := by
  subst key
  induction ys generalizing ms with
  | nil => cases mem
  | cons x xs ih =>
    cases h with
    | cons _ rest =>
      cases mem with
      | head => simp [NoticeCopies.assigned,restrict]
      | tail _ hy =>
        simp [NoticeCopies.assigned,restrict,Ne.symm (distinct.1 y hy),ih _ rest distinct.2 hy]

theorem state [DecidableEq K] [DecidableEq P]
    (n m : Notice K P) (h : Resolution u days n m) (p : Proposal K P)
    (cut : Moment) (le : t.before cut = false) :
    (hide t n m).state p cut = m.state p cut := by
  unfold Resolution at h
  split at h
  · rename_i unknown
    rcases h with rfl|⟨d,_,lo,_,rfl⟩
    · simp [hide,unknown]
    · cases e : t.before d with
      | false => simp [hide,unknown,e]
      | true =>
        have later := earlier cut t d le e
        simp [hide,unknown,e,Notice.state,later,lo,bind,Except.bind,pure,Except.pure]
  · rename_i known
    simp [hide,known]

theorem states [DecidableEq K] [DecidableEq P]
    (ns ms : List (Notice K P)) (h : Resolves u days ns ms) (p : Proposal K P)
    (cut : Moment) (le : t.before cut = false) :
    (restrict t ns ms).map (fun n => n.state p cut) = ms.map (fun n => n.state p cut) := by
  induction h with
  | nil => rfl
  | cons choice _ ih => simp only [restrict,List.map_cons,state t u days _ _ choice p cut le,ih]

theorem persists (n m : Notice K P) (le : u.before t = false)
    (d : Moment) (seen : (hide t n m).delivery = .received d) :
    (hide u n m).delivery = .received d := by
  by_cases h : n.delivery = .unproved
  · cases e : m.delivery <;> simp [hide,h,e] at seen ⊢
    rename_i stamp
    cases early : t.before stamp <;> simp [early,e] at seen
    subst d; simp [trans stamp t u early le,e]
  · simpa [hide,h] using seen

end Obligations.Audit.NoticeRestriction
