import Audit.BookRecourseTests
import Audit.BookOrderCompactDates
namespace Obligations.Audit.BookEarnest
open EarnestMoney
open Surety (Moment)
variable {K P : Type}

abbrev Source := Option (Moment × Meaning)
def view (e : Source) (t : Moment) := (e.filter (fun x => !t.before x.1)).map Prod.snd
def pool (ts : List Moment) : List Source :=
  none :: (ts.bind fun t => [some (t,.earnest),some (t,.advance),some (t,.unclear)])

theorem in_pool (ts : List Moment) (t : Moment) (m : Meaning) (h : t ∈ ts) :
    some (t,m) ∈ pool ts := by
  induction ts with
  | nil => cases h
  | cons u us ih =>
    rcases List.mem_cons.mp h with e|v
    · subst u; cases m <;> simp [pool,List.bind]
    have := ih v
    simp [pool,List.bind] at *
    simp_all

theorem finite (ts : List Moment) (e : Source) :
    ∃ a ∈ pool ts, ∀ t ∈ ts, view a t = view e t := by
  cases e with
  | none => exact ⟨none,by simp [pool],fun _ _ => rfl⟩
  | some z =>
    obtain ⟨u,m⟩ := z
    by_cases h : ∃ t ∈ ts, t.before u = false
    · obtain ⟨w,⟨mw,l⟩,first⟩ := FiniteConsistency.History.firstMoment
        (fun t => t ∈ ts ∧ t.before u = false) h
      refine ⟨_,in_pool ts w m mw,?_⟩
      intro t ht
      cases a : t.before u
      · simp [view,Option.filter,first t ⟨ht,a⟩,a]
      have prior : t.before w = true := by
        simp [Surety.Moment.before] at a l ⊢
        omega
      simp [view,Option.filter,a,prior]
    refine ⟨none,by simp [pool],?_⟩
    intro t ht
    have later : t.before u = true := by
      cases a : t.before u
      · exact False.elim (h ⟨t,ht,a⟩)
      rfl
    simp [view,Option.filter,later]

end Obligations.Audit.BookEarnest
