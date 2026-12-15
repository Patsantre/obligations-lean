import Audit.BookCarry
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment ParagraphFields
set_option maxHeartbeats 2000000

variable {r : Profile} (d : Identity.Case Id P r)

structure Revision where
  out : PostedPayments Id P
  amount : Nat
  journal : out.file.journal = d.out.file.journal
  debt : out.file.loan.id = d.out.file.loan.id
  bond : out.file.terms.id = d.out.file.terms.id
  collect : out.file.collectiblePrincipal d.day d.p.demand none d.p.imputation = .ok amount

def revise (e : Revision d) := detail d e.out e.amount e.journal e.debt e.bond e.collect

variable (e : Revision d)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "Z" => whole d.p e.out d.a d.b d.other d.cut d.day e.amount D
local notation "F" => BookColumns.book R W
local notation "G" => BookColumns.book R Z
local notation "A" => assess (stamp d.cut d.day ([] : Lawsuits Id P)) r
local notation "U" => index R (paragraph Tag.suit,())
local notation "N" => lo e.amount (summaryOf e.out d.cut d.day [])
local notation "E" => revise d e

def reverseChange : Revision E :=
  ⟨d.out,d.amount,e.journal.symm,e.debt.symm,e.bond.symm,d.now⟩

theorem same_query (q : Paragraph) (h : q ≠ paragraph .suit) :
    query d [] q = query E [] q := by
  let k := index R (q,())
  have eq := same_row d.p d.out e.out d.a d.b d.other d.cut d.day d.amount e.amount
    d.terms d.rows k (off_suit d q h)
  exact congrArg (fun s => localQuestion d.terms s [] k.val.2.2.2.1 k.val.2.2.2.2 r) eq

theorem revise_sheet (o : Full d.V) (h : common R F A o) :
    common R G A (setSurviving o N) := by
  have accept := (BookColumns.joint R W (stamp d.cut d.day []) r _).mp h
  obtain ⟨core,extra⟩ := (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D [] r o).mp accept
  obtain ⟨matched,_,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mp core
  have fit := (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms [] r d.rows o).mp extra
  apply (BookColumns.joint R Z (stamp d.cut d.day []) r _).mpr
  apply (whole_exact d.p e.out d.a d.b d.other d.cut d.day e.amount D [] r _).mpr
  refine ⟨(exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mpr
    ⟨?_,N,(endpoints d.cut d.day e.amount _ (summary_ok e.out d.cut d.day []).2).1,?_⟩,
    (fits_iff d.p e.out d.a d.b d.other d.cut d.day e.amount d.terms [] r d.rows _).mpr
      (static_move d.fixed d.terms [] [] r o _ fit)⟩
  · unfold matchesLast
    rw [e.journal]
    exact matched
  funext k
  cases k <;> first | rfl | exact congrFun eq _

end Obligations.Audit.BookFill.Sales.Timed
