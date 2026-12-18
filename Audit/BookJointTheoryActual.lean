import Audit.BookJointTheory
namespace Obligations.Audit.BookJointTheory
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
open BookGround BookLocalGlobal
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def result {I C E H K T : Type} {V : K → Type}
    {refs : I → Reference C E} {p : Plan refs H K V}
    {tag : Assessment H Unit → K → T} {scope : Assessment H Unit → Prop}
    (theory : Prop) (_ : localTests refs p tag sarbash scope) :=
  closed refs p tag sarbash scope theory

theorem checked {I C E H K T : Type} {V : K → Type}
    {refs : I → Reference C E} {p : Plan refs H K V}
    {tag : Assessment H Unit → K → T} {scope : Assessment H Unit → Prop}
    {theory : Prop} (proof : theory) (h : localTests refs p tag sarbash scope) :
    result theory h :=
  close _ _ _ _ _ proof ((BookLocalGlobal.equivalent ..).mp h)

def all105 (theory : Prop) :=
  ∀ (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
    (lo : 0 ≤ delta) (hi : delta ≤ 30),
    result theory (author part objected intact yes seq delta lo hi)

theorem author105 {theory : Prop} (proof : theory) : all105 theory :=
  fun part objected intact yes seq delta lo hi =>
    checked proof (author part objected intact yes seq delta lo hi)

end Obligations.Audit.BookJointTheory
