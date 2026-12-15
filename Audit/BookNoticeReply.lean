import Audit.BookNoticeRow
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment ParagraphFields
set_option maxHeartbeats 2000000

def accepted (q : Question) (msg : Identity.Reply) :=
  ∃ x, Witness (instanceAt q.q q.args).model q.facts x ∧
    msg = ⟨q.q,q.args,some x⟩

variable {r : Profile} (d : Identity.Case Id P r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W

theorem answers (xs : Lawsuits Id P) (y : (planOf d).Result)
    (w : Witness (planOf d).model ((planOf d).view xs) y) (q : Paragraph) :
    accepted (query d xs q) (reply d y q) := by
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day xs)
  obtain ⟨x,hit,wx,_⟩ := RegistryModel.projection (row R F) (domain (histories d.cut d.day) r)
    (assess (stamp d.cut d.day xs) r) y ((RegistryIdentity.witness R F _ _ y).mp w).1 (q,()) on
  exact ⟨x,wx,congrArg (fun z => (⟨_,(F).args (index R (q,())),z⟩ : Identity.Reply)) hit⟩

def transferArgs (Id P : Type) [DecidableEq Id] [DecidableEq P] :
    (entry resaleRoot).schema.Parameters :=
  ⟨Id,P,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩

variable (a : Record Id P)
local notation "B" => Summary.pool a.source.p a.data
local notation "E" => initial a.source.p a.deal a.order a.data

def authentic :=
  query a.source [] resaleRoot =
    ⟨resaleRoot,transferArgs Id P,assigned a.source.p E a.deal⟩

theorem actual_reply (h : authentic a) (xs : Lawsuits Id P) (y : (planOf (updated a)).Result)
    (w : Witness (planOf (updated a)).model ((planOf (updated a)).view xs) y) :
    reply (updated a) y resaleRoot =
      ⟨resaleRoot,transferArgs Id P,some (assignedValue E a.deal)⟩ := by
  have off : resaleRoot ≠ paragraph .suit := by intro bad; cases bad
  have old : query (updated a) [] resaleRoot = query a.source [] resaleRoot :=
    (same_query a.source (change a) _ off).symm
  have ok := answers (updated a) xs y w resaleRoot
  unfold authentic at h
  rw [query_stable _ _ _ off,old,h] at ok
  obtain ⟨x,hx,eq⟩ := ok
  have det := (assignment_exact _ _ _ _ _ a.valid x).mp hx
  exact eq.trans (congrArg (fun z => (⟨resaleRoot,transferArgs Id P,some z⟩ : Identity.Reply)) det)

end Obligations.Audit.BookFill.Sales.Timed
