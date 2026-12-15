import Audit.BookUniversal
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}

structure File (a : Archive P) (r : Profile) where
  src : Source P r
  origin : FromArchive a src
  revision : Revision src.book

variable {a : Archive P} (d : File a r)


def book := revise d.src.book d.revision

theorem feasible_choice :
    feasible (book d) (picksFor a d.src) :=
  (menu_exact ..).mp (retain _ d.revision _ (chosen a d.src d.origin))

variable (xs : Lawsuits String P)
def realizes (z : (planOf (book d)).Result) :=
  runAt (book d) xs z ∧
  (∀ k, (planOf (book d)).ledger z k = some ((planOf (book d)).low xs k)) ∧
  ∀ k, triple (book d) z k = some (picksFor a d.src k)

theorem exists_result : ∃ z, realizes d xs z := by
  obtain ⟨y,h,eq⟩ := feasible_choice d
  obtain ⟨z,w,l,rep⟩ := replay (book d) xs y h
  exact ⟨z,w,l,fun k => ((triple_eq ..).mp (rep _ (distinct_suit k))).trans (eq k)⟩

noncomputable def answerFor := Classical.choose (exists_result d xs)

theorem answer_ok : realizes d xs (answerFor d xs) :=
  Classical.choose_spec (exists_result d xs)

variable (e : File a r) (ys : Lawsuits String P)

def linked : Topic → Prop
  | .penalty => courtKey d.src = courtKey e.src
  | .distribution | .liability => bankKey d.src.bank = bankKey e.src.bank

theorem picks_agree (k : Topic) (same : linked d e k)
    (penalty : k = .penalty → d.src.penalty = e.src.penalty) :
    picksFor a d.src k = picksFor a e.src k := by
  cases k with
  | penalty => exact penalty rfl
  | distribution =>
    change bankKey d.src.bank = bankKey e.src.bank at same
    have bank := one_bank a d.origin e.origin same
    simp only [picksFor,fromChoice,docs,picks,bank,same]
  | liability =>
    exact congrArg (fun key => (bankAnswer a r key).fee)
      (show bankKey d.src.bank = bankKey e.src.bank from same)

theorem response (q : Paragraph) (rel : related (fun _ _ : Unit => linked d e) () () q)
    (same : query (book d) xs q = query (book e) ys q)
    (penalty : q = relief → d.src.penalty = e.src.penalty) :
    reply (book d) (answerFor d xs) q = reply (book e) (answerFor e ys) q := by
  have l := answer_ok d xs
  have u := answer_ok e ys
  rcases split_rows q with fix | rfl | ⟨k,rfl⟩
  · rw [l.1.2 _ fix,u.1.2 _ fix,same]
  · rw [suit_reply _ _ _ l.1.1,suit_reply _ _ _ u.1.1,l.2.1,u.2.1,same_lower _ _ _ _ same]
  apply (triple_eq ..).mpr
  rw [l.2.2,u.2.2,picks_agree d e k (rel k rfl) (by rintro rfl; exact penalty rfl)]

end Obligations.Audit.BookFill.Universal
