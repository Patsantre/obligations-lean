import Audit.BookVersionsRepresentation
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events Sales.Timed Paragraphs BookSuretyPayment
variable (s : Source P r)
variable (reg : Register P) (ok : reflects s reg) (c : Revision s.book)
local notation "D" => revise s.book c
local notation "Y" => fromChoice (docs s) (pick s reg)

def solution (xs : Lawsuits String P) (z : (planOf D).Result) :=
  runAt D xs z ∧ (∀ k, (planOf D).ledger z k = some ((planOf D).low xs k)) ∧
  ∀ k, triple D z k = some ((Y) k)

theorem found (h : reflects s reg) (xs : Lawsuits String P) :
    ∃ z, solution s reg c xs z := by
  have mem := (s.describes.exact _).mpr (construct _ _ (legal s reg h)).1
  obtain ⟨y,w,e⟩ := (menu_exact ..).mp (retain s.book c _ mem)
  obtain ⟨z,run,balance,keep⟩ := replay D xs y w
  exact ⟨z,run,balance,fun k =>
    ((triple_eq ..).mp (keep _ (distinct_suit k))).trans (e k)⟩

noncomputable def answer (h : reflects s reg) (xs : Lawsuits String P) :=
  (found s reg c h xs).choose

theorem correct (h : reflects s reg) (xs : Lawsuits String P) :
    solution s reg c xs (answer s reg c h xs) := (found s reg c h xs).choose_spec

theorem complete (h : reflects s reg) (xs : Lawsuits String P) (q : Paragraph) :
    Sales.Timed.accepted (query D xs q) (reply D (answer s reg c h xs) q) :=
  answers D xs _ (correct s reg c h xs).1.1 q

variable (src : I → Source P r)

theorem aligned (hs : ∀ i, reflects (src i) reg) (i j : I) (k : Topic)
    (link : linkedTopic (books src) (ties src) i j k) :
    fromChoice (docs (src i)) (pick (src i) reg) k =
      fromChoice (docs (src j)) (pick (src j) reg) k := by
  have eq := (shared reg src hs).2 i j
  cases k with
  | penalty => exact eq.1 link
  | liability => exact eq.2.2 link
  | distribution =>
    have h : query (src i).book [] bank20 = query (src j).book [] bank20 := link.2
    rw [(src i).describes.source,(src j).describes.source] at h
    have inj (a b : Assessment GuaranteeLossConsistency.History Unit)
        (e : (⟨bank20,PUnit.unit,a⟩ : Question) = ⟨bank20,PUnit.unit,b⟩) : a = b := by
      injection e
    have same : (inputs src i).bank.loss = (inputs src j).bank.loss :=
      congrArg Assessment.history (inj _ _ h)
    change BookBankGap.distribute (inputs src i).bank (pick (src i) reg).bankPart =
      BookBankGap.distribute (inputs src j).bank (pick (src j) reg).bankPart
    unfold BookBankGap.distribute
    rw [same,eq.2.1 link]

end Obligations.Audit.BookFill.Versions
