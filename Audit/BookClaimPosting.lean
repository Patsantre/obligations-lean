import Audit.BookClaimOpening
namespace Obligations.Audit.BookClaimPosting
open BookClaimOpening BookPointLinks
open BookUnified (ledger105)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Slip where
  transfer : Receipt
  labels : List String

abbrev Posting := Key × Receipt
def target (r : Receipt) (label : String) : Key := ⟨r.debt,label,r.payer,r.recipient⟩
def eligible (fs : List Key) (r : Slip) (k : Key) :=
  (∃ label ∈ r.labels, target r.transfer label = k) ∧ k ∈ fs

variable (fs : List Key)
def choices (r : Slip) :=
  (r.labels.map (target r.transfer)).filter fun k => decide (k ∈ fs)

theorem choice_iff (r : Slip) (k : Key) : k ∈ choices fs r ↔ eligible fs r k := by
  simp [choices,List.mem_filter,List.mem_map,List.any_eq_true,eligible]

def versions : List Slip → List (List Posting)
  | [] => [[]]
  | r::rs => (choices fs r).bind fun k => (versions rs).map fun ps => (k,r.transfer)::ps

def explains : List Slip → List Posting → Prop
  | [],[] => True
  | r::rs,(k,p)::ps => eligible fs r k ∧ p = r.transfer ∧ explains rs ps
  | _,_ => False

theorem exact_versions (rs : List Slip) (ps : List Posting) :
    ps ∈ versions fs rs ↔ explains fs rs ps := by
  induction rs generalizing ps with
  | nil => cases ps <;> simp [versions,explains]
  | cons r rs ih =>
    rw [versions,Consistency.Composition.member_bind]
    cases ps with
    | nil => simp [List.mem_map,explains]
    | cons z ps =>
      obtain ⟨k,p⟩ := z
      simp only [List.mem_map,List.cons.injEq,Prod.mk.injEq,choice_iff,ih,explains]
      constructor
      · rintro ⟨_,a,_,b,⟨rfl,rfl⟩,rfl⟩
        exact ⟨a,rfl,b⟩
      rintro ⟨a,rfl,b⟩
      exact ⟨_,a,_,b,⟨rfl,rfl⟩,rfl⟩

def path (k : Key) : List Posting → List Receipt
  | [] => []
  | (j,p)::ps => if j = k then p::path k ps else path k ps

variable (rs : List Slip) (ps : List Posting)
theorem conserved (e : explains fs rs ps) : ps.map Prod.snd = rs.map Slip.transfer := by
  induction rs generalizing ps with
  | nil => cases ps <;> first | rfl | contradiction
  | cons r rs ih =>
    cases ps with
    | nil => contradiction
    | cons z ps =>
      obtain ⟨k,p⟩ := z
      rw [explains] at e
      simp [e.2.1,ih _ e.2.2]

theorem projected (k : Key) : ∀ p ∈ path k ps, p ∈ ps.map Prod.snd := by
  induction ps with
  | nil => simp [path]
  | cons z ps ih =>
    obtain ⟨j,r⟩ := z
    intro p m
    rw [path] at m
    simp only [List.map,List.mem_cons]
    split at m
    · exact (List.mem_cons.mp m).imp_right (ih p)
    exact .inr (ih p m)

theorem separate_path (k : Key) (h : separate (ps.map Prod.snd)) : separate (path k ps) := by
  induction ps with
  | nil => trivial
  | cons z ps ih =>
    obtain ⟨j,r⟩ := z
    simp only [List.map,separate] at h
    rw [path]
    split
    · exact ⟨fun p m => h.1 p (projected ps k p m),ih h.2⟩
    exact ih h.2

theorem no_double (k j : Key) (ne : k ≠ j) (f g : Pick) :
    paid f (path k ps) + paid g (path j ps) ≤ paid (fun _ => true) (ps.map Prod.snd) := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons z ps ih =>
    obtain ⟨u,p⟩ := z
    simp only [List.map,paid,if_true,path]
    by_cases a : u = k
    · subst u
      simp only [if_true,if_neg ne,paid]
      split <;> omega
    rw [if_neg a]
    split
    · rw [paid]
      split <;> omega
    omega

theorem simultaneous (k j : Key) (ne : k ≠ j) (f g : Pick)
    (h : ps ∈ versions fs rs) :
    paid f (path k ps) + paid g (path j ps) ≤ paid (fun _ => true) (rs.map Slip.transfer) := by
  rw [←conserved fs rs ps ((exact_versions ..).mp h)]
  exact no_double ps k j ne f g

def booked (ps : List Posting) (k : Key) := paid (fun _ => true) (path k ps)
structure Limit where
  key : Key
  low : Nat
  high : Nat

def fits (qs : List Limit) (ps : List Posting) :=
  ∀ q ∈ qs, q.low ≤ booked ps q.key ∧ booked ps q.key ≤ q.high

def test (qs : List Limit) (ps : List Posting) :=
  qs.all fun q => decide (q.low ≤ booked ps q.key ∧ booked ps q.key ≤ q.high)

theorem test_iff (qs : List Limit) : test qs ps = true ↔ fits qs ps := by
  simp [test,List.all_eq_true,fits]

theorem item (p : Posting) (e : explains fs rs ps) (h : p ∈ ps) :
    p.1 = target p.2 p.1.duty ∧ p.1 ∈ fs := by
  induction rs generalizing ps with
  | nil =>
    cases ps <;> contradiction
  | cons r rs ih =>
    cases ps with
    | nil => contradiction
    | cons z tail =>
      obtain ⟨k,t⟩ := z
      rw [explains] at e
      rcases List.mem_cons.mp h with same|m
      · subst p
        obtain ⟨⟨⟨l,_,rfl⟩,a⟩,rfl,_⟩ := e
        exact ⟨rfl,a⟩
      exact ih _ e.2.2 m


end Obligations.Audit.BookClaimPosting
