import Audit.BookOriginGroups
namespace Obligations.Audit.BookFill.Origin
open Consistency Composition BookReadings BookChronology Identity Documents
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable {P I : Type} [DecidableEq P] {r : Profile}

open BookBankGap (sheet)
variable (s : Source P r) {delta : Int}

theorem unique_answers (read : s.difference = some delta) :
    ∃ x ∈ menu s.book, ∀ y ∈ menu s.book, x = y := by
  obtain ⟨x,hx⟩ := nonempty_menu s.book
  refine ⟨x,hx,?_⟩
  intro y hy
  have book (z : Picks) (hz : z ∈ menu s.book) :
      BookBankGap.possible (bankData s.bank) (some delta) r (sheet (z .distribution) (z .liability)) := by
    rw [← read,BookBankGap.range_exact]
    exact ⟨_,_,((s.describes.exact z).mp hz).2,rfl⟩
  have eq := BookBankGap.ledger_unique s.bank.ledger s.bank.award s.bank.loss s.bank.established
    s.bank.checked.2.2.2.2.2.2.2 delta r s.bank.bound s.bank.verified _ _ (book x hx) (book y hy)
  funext k
  cases k with
  | penalty => exact ((s.describes.exact x).mp hx).1.trans ((s.describes.exact y).mp hy).1.symm
  | distribution =>
    have inj (a b : Shares) (h : a.bank = b.bank) (i : a.principal = b.principal)
        (j : a.surety = b.surety) : a = b := by
      cases a; cases b; simp_all only [Shares.mk.injEq, and_self]
    exact inj _ _ (Int.ofNat_inj.mp (congrFun eq .bank))
      (Int.ofNat_inj.mp (congrFun eq .principal)) (Int.ofNat_inj.mp (congrFun eq .surety))
  | liability =>
    exact Prod.ext (Int.ofNat_inj.mp (congrFun eq .gross)) (Int.ofNat_inj.mp (congrFun eq .balance))

variable (src : I → Source P r)

theorem one_file (payment : Surety.ConsecutivePayments String P)
    (out : Surety.PostedPayments String P) (bank : BankSource P) (penalty : Option Nat)
    (amounts : I → Int)
    (hp : ∀ i, (src i).book.p = payment) (ho : ∀ i, (src i).book.out = out)
    (hb : ∀ i, (src i).bank = bank) (hc : ∀ i, (src i).penalty = penalty)
    (hd : ∀ i, (src i).difference = some (amounts i)) :
    JointlyRealizable (together105 (books src) (ties src)) ↔ ∀ i j, amounts i = amounts j := by
  have pay i j := (hp i).trans (hp j).symm
  have facts : consistentFacts (books src) (fun _ => []) :=
    ⟨fun i j _ => pay i j,fun i j _ => ⟨congrArg (·.file) ((ho i).trans (ho j).symm),
      congrArg (·.demand) (pay i j),congrArg (·.imputation) (pay i j),rfl⟩⟩
  have same : sameLedgers src := by
    intro i j _
    rw [hb i,hb j]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [records_exact src facts same]
  constructor
  · intro h i j
    exact h.2 i j _ _ (congrArg bankKey ((hb i).trans (hb j).symm)) (hd i) (hd j)
  intro h
  refine ⟨fun i j _ => (hc i).trans (hc j).symm,?_⟩
  intro i j n m _ hn hm
  exact (Option.some.inj (hn.symm.trans (hd i))).trans
    ((h i j).trans (Option.some.inj ((hd j).symm.trans hm)))

end Obligations.Audit.BookFill.Origin
