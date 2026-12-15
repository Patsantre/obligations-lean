import Audit.BookVersionsContextReply
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment


abbrev Law := Context → Question → Reply
def applyContext (law : Law) (rule : PolicyByFacts) (q : Question) :=
  law (contextOf rule q) q

def common (P : Type) [DecidableEq P] (r : Profile) (law : Law) :=
  (∀ a, sound (law a)) ∧ ∀ rule, servesPolicy P r rule (applyContext law rule)

structure Visit (P : Type) [DecidableEq P] (r : Profile) where
  rule : PolicyByFacts
  event : Occurrence P r rule

namespace Visit
variable (v : Visit P r)
def ask := query (revise v.event.s.book v.event.c) v.event.xs v.event.q
noncomputable def give := reply (revise v.event.s.book v.event.c)
  (answer v.event.s (byFacts v.rule) v.event.c v.event.h v.event.xs) v.event.q
def tag := contextOf v.rule v.ask

theorem same (u : Visit P r) (ctx : v.tag = u.tag) (e : v.ask = u.ask) : v.give = u.give :=
  context_reply v.rule u.rule v.event.s u.event.s v.event.c u.event.c v.event.h u.event.h
    v.event.xs u.event.xs v.event.q u.event.q ctx e

theorem valid : Sales.Timed.accepted v.ask v.give :=
  complete v.event.s (byFacts v.rule) v.event.c v.event.h v.event.xs v.event.q
end Visit

theorem common_law (P : Type) [DecidableEq P] (r : Profile) : ∃ law, common P r law := by
  let hit (a : Context) (q : Question) := ∃ v : Visit P r, v.tag = a ∧ v.ask = q
  letI : ∀ a q, Decidable (hit a q) := fun _ _ => Classical.propDecidable _
  let law : Law := fun a q => if h : hit a q then h.choose.give else Identity.answer q
  have good (a) : sound (law a) := by
    intro q ok
    dsimp only [law]
    split
    · next h => exact (congrArg (fun b => Sales.Timed.accepted b h.choose.give)
        h.choose_spec.2).mp h.choose.valid
    exact standard_sound q ok
  refine ⟨law,good,?_⟩
  intro rule
  refine ⟨fun q => good (contextOf rule q) q,?_⟩
  intro s c h xs q
  let v : Visit P r := ⟨rule,s,c,h,xs,q⟩
  have existsVisit : hit v.tag v.ask := ⟨v,rfl,rfl⟩
  change law v.tag v.ask = v.give
  simp only [law,dif_pos existsVisit]
  exact Visit.same _ _ existsVisit.choose_spec.1 existsVisit.choose_spec.2

end Obligations.Audit.BookFill.Versions
