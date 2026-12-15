import Audit.BookLettersTests
import Obligations.TransferredDefences
namespace Obligations.Audit.BookBoundary
open ClaimTransfer
variable {K P : Type}
open Defences
open Surety (Moment)

theorem member (t : Moment) (xs ys : List Moment) :
    t ∈ xs ++ ys ↔ t ∈ xs ∨ t ∈ ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,or_assoc]

def safe (yes : List Moment) (x : Moment) := yes.all fun g => !x.before g

def explains (yes no dates : List Moment) :=
  (∀ a ∈ yes, survives a (firstNotice dates) = true) ∧
  (∀ b ∈ no, survives b (firstNotice dates) = false)

def check (yes no dates : List Moment) :=
  (yes.all fun a => survives a (firstNotice dates)) &&
  (no.all fun b => !survives b (firstNotice dates))

theorem check_iff (yes no dates : List Moment) :
    check yes no dates = true ↔ explains yes no dates := by
  simp [check,explains,List.all_eq_true]

theorem extend (yes no known opts chosen : List Moment)
    (allowed : ∀ t ∈ chosen, t ∈ opts)
    (h : explains yes no (known ++ chosen)) :
    explains yes no (known ++ opts.filter (safe yes)) := by
  have keep : ∀ t ∈ chosen, t ∈ opts.filter (safe yes) := by
    intro t m
    refine List.mem_filter.mpr ⟨allowed t m, List.all_eq_true.mpr ?_⟩
    intro g a
    have := (survivesFirstNotice ..).mp (h.1 g a) t (by simp [member,m])
    simp [this]
  constructor
  · intro g a
    rw [survivesFirstNotice]
    intro t m
    rcases (member ..).mp m with l|r
    · exact (survivesFirstNotice ..).mp (h.1 g a) t (by simp [member,l])
    have := List.all_eq_true.mp (List.mem_filter.mp r).2 g a
    simpa using this
  intro g a
  rw [← Bool.not_eq_true,survivesFirstNotice]
  intro all
  have z := h.2 g a
  rw [← Bool.not_eq_true,survivesFirstNotice] at z
  apply z
  intro t m
  apply all
  rcases (member ..).mp m with l|r
  · simp [member,l]
  simp [member,keep t r]

theorem exact (yes no known opts : List Moment) :
    check yes no (known ++ opts.filter (safe yes)) = true ↔
      ∃ chosen, (∀ t ∈ chosen, t ∈ opts) ∧ explains yes no (known ++ chosen) := by
  rw [check_iff]
  exact ⟨fun h => ⟨_,fun _ m => (List.mem_filter.mp m).1,h⟩,
    fun ⟨chosen,a,h⟩ => extend yes no known opts chosen a h⟩

end Obligations.Audit.BookBoundary
