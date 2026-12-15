import Audit.BookFixedConflict
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}

variable (a : Archive P)

theorem one_bank {s t : Source P r} (hs : FromArchive a s) (ht : FromArchive a t)
    (key : bankKey s.bank = bankKey t.bank) : bankData s.bank = bankData t.bank := by
  have x := hs.bank
  rw [key,ht.bank] at x
  exact data_eq (BankEntry.mk.inj (Option.some.inj x).symm)

theorem viable (s : Source P r) : ∃ t, Documents.allowed (docs s) t := by
  obtain ⟨x,h⟩ := nonempty_menu s.book
  exact ⟨project x,project_ok _ _ ((s.describes.exact x).mp h)⟩

def commonChoice (r : Profile) (k : BankId P) (t : Choice) :=
  ∀ s : Source P r, FromArchive a s → bankKey s.bank = k → Documents.allowed (docs s) t

theorem bank_choice (r : Profile) (k : BankId P) : ∃ t, commonChoice a r k t := by
  by_cases seen : ∃ (s : Source P r) (n : Int), FromArchive a s ∧ bankKey s.bank = k ∧ s.difference = some n
  · obtain ⟨s,n,hs,eq,hn⟩ := seen
    obtain ⟨t,l,u,fee,exactN⟩ := viable s
    refine ⟨t,?_⟩
    intro b hb id
    have same := one_bank a hb hs (id.trans eq.symm)
    unfold Documents.allowed docs
    simp only [same]
    refine ⟨l,u,fee,?_⟩
    intro m hm
    have amt := hs.observed n hn
    rw [eq,← id,hb.observed m hm] at amt
    exact (exactN n hn).trans (Option.some.inj amt).symm
  by_cases used : ∃ s : Source P r, FromArchive a s ∧ bankKey s.bank = k
  · obtain ⟨s,hs,eq⟩ := used
    obtain ⟨t,l,u,fee,_⟩ := viable s
    refine ⟨t,?_⟩
    intro b hb id
    unfold Documents.allowed docs
    simp only [one_bank a hb hs (id.trans eq.symm)]
    exact ⟨l,u,fee,fun m hm => False.elim (seen ⟨b,m,hb,id,hm⟩)⟩
  exact ⟨⟨0,0,0⟩,fun b hb id => False.elim (used ⟨b,hb,id⟩)⟩

noncomputable def bankAnswer (r : Profile) (k : BankId P) :=
  Classical.choose (bank_choice a r k)

noncomputable def picksFor (s : Source P r) :=
  fromChoice (docs s) (bankAnswer a r (bankKey s.bank))

theorem chosen (s : Source P r) (read : FromArchive a s) : picksFor a s ∈ menu s.book :=
  (s.describes.exact _).mpr (construct _ _
    (Classical.choose_spec (bank_choice a r (bankKey s.bank)) s read rfl)).1

end Obligations.Audit.BookFill.Universal
