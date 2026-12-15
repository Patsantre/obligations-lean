import Audit.BookDocumentExact
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition BookReadings BookChronology Identity
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookBankGap (result lo hi bounds realize distribute endpoints)

structure Inputs where
  penalty : Option Nat
  bank : BookBankGap.Case
  difference : Option Int

structure Choice where
  bankPart : Nat
  fee : Nat × Nat
  deriving DecidableEq, Repr

variable (b : Inputs) (t : Choice)

def allowed :=
  BookBankGap.lo b.bank ≤ t.bankPart ∧ t.bankPart ≤ BookBankGap.hi b.bank ∧
  (∃ u, t.fee = result b.bank u) ∧
  ∀ n, b.difference = some n → (t.bankPart : Int) - t.fee.2 = n

def fromChoice : Picks := picks b.penalty (distribute b.bank t.bankPart) t.fee

def project (x : Picks) : Choice := ⟨(x .distribution).bank,x .liability⟩

def fitsDoc (x : Picks) :=
  x .penalty = b.penalty ∧ BookBankGap.fits b.bank b.difference (x .distribution) (x .liability)

theorem project_ok (x : Picks) (h : fitsDoc b x) : allowed b (project x) := by
  obtain ⟨_,hs,hv,eq⟩ := h
  have limits := bounds b.bank _ hs
  exact ⟨limits.1,limits.2,(endpoints b.bank _).mp hv,eq⟩

theorem construct (h : allowed b t) :
    fitsDoc b (fromChoice b t) ∧ project (fromChoice b t) = t := by
  obtain ⟨ok,eq⟩ := realize b.bank t.bankPart h.1 h.2.1
  refine ⟨⟨rfl,ok,(endpoints b.bank _).mpr h.2.2.1,?_⟩,?_⟩
  · intro n hit
    change ((distribute b.bank t.bankPart).bank : Int) - t.fee.2 = n
    rw [eq]
    exact h.2.2.2 n hit
  change Choice.mk (distribute b.bank t.bankPart).bank t.fee = t
  rw [eq]

private def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

private theorem covers (n m : Nat) (ok : n ≤ m) : n ∈ through m := by
  induction m with
  | zero => simp [through,show n = 0 by omega]
  | succ m ih =>
    rw [through,List.mem_cons]
    by_cases ne : n = m+1
    · exact .inl ne
    exact .inr (ih (by omega))

def amounts (v : Nat × Nat) :=
  match b.difference with
  | none => through (BookBankGap.hi b.bank)
  | some n => [(n + (v.2 : Int)).toNat]

def check : Bool :=
  decide (BookBankGap.lo b.bank ≤ t.bankPart ∧ t.bankPart ≤ BookBankGap.hi b.bank) &&
    match b.difference with
    | none => true
    | some n => decide ((t.bankPart : Int) - t.fee.2 = n)

def options : List Choice :=
  [false,true].bind fun u =>
    let v := result b.bank u
    ((amounts b v).map fun n => Choice.mk n v).filter (check b)

theorem options_exact : t ∈ options b ↔ allowed b t := by
  unfold options
  rw [member_bind]
  constructor
  · rintro ⟨u,_,mem⟩
    obtain ⟨src,valid⟩ := List.mem_filter.mp mem
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp src
    obtain ⟨limits,eq⟩ := Bool.and_eq_true _ _ |>.mp valid
    obtain ⟨l,h⟩ := of_decide_eq_true limits
    refine ⟨l,h,⟨u,rfl⟩,?_⟩
    intro m hit
    simp [hit] at eq
    exact eq
  rintro ⟨l,h,⟨u,eq⟩,matchDoc⟩
  refine ⟨u,by cases u <;> simp,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · refine List.mem_map.mpr ⟨t.bankPart,?_,by rw [← eq]⟩
    rw [← eq]
    unfold amounts
    cases hit : b.difference with
    | none => exact covers _ _ h
    | some m =>
      have e : m + (t.fee.2 : Int) = t.bankPart := by have := matchDoc m hit; omega
      change t.bankPart ∈ [(m + (t.fee.2 : Int)).toNat]
      rw [e]
      exact List.Mem.head _
  unfold check
  cases hit : b.difference with
  | none => simp [l,h]
  | some m => simp [l,h,matchDoc m hit]

end Obligations.Audit.BookFill.Documents
