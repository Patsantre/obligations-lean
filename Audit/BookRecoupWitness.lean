import Audit.BookRecoupContrast
namespace Obligations.Audit.BookRecoup
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

def curve (xs : List Point) (d : Int) (cs : List Credit) :=
  largest 50 (bands xs d cs)

theorem realize (xs : List Point) (d : Int) (cs : List Credit) (e : Nat)
    (pass : test xs d cs e = true) :
    let f := curve xs d cs
    consistent 450 50 xs f ∧ f 420 = burden d ∧ (∀ a ∈ cs, covers f e a) ∧
    ∀ g, consistent 450 50 xs g → g 420 = burden d → (∀ a ∈ cs, covers g e a) →
      ∀ n ≤ 450, g n ≤ f n := by
  simp only [test,checkBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let f := curve xs d cs
  have good : ∀ r ∈ bands xs d cs, obey f r := fun r mem =>
    ⟨pass.2.2 r mem,upperBound 50 _ r mem⟩
  obtain ⟨⟨eq,final⟩,paid⟩ := (exact_rows ..).mp good
  have law : allowed f := regular 50 _
  refine ⟨⟨law,eq,admissible _ _ _ _ law eq⟩,final,?_,?_⟩
  · intro a mem
    have := pass.2.1 a mem
    have := paid a mem
    change covers f e a
    unfold covers
    omega
  intro g cg endAt payments n limit
  have most : g n ≤ 50 := by
    have := cg.1 n 450
    have lastValue : g 450 = 50 := cg.2.1 _ (.tail _ (.head _))
    omega
  have respects : ∀ r ∈ bands xs d cs, obey g r := by
    refine (exact_rows ..).mpr ⟨⟨cg.2.1,endAt⟩,?_⟩
    intro a mem
    have := payments a mem
    unfold covers at this
    omega
  apply (atMost 50 (bands xs d cs) n _).mpr
  exact ⟨most,fun r m => Nat.le_trans (cg.1 n r.n) (Nat.add_le_add_right (respects r m).2 _)⟩

theorem no_excess (xs : List Point) (d : Int) (cs : List Credit) (e : Nat)
    (h : viable xs d cs e) (a : Credit) (m : a ∈ cs) :
    a.bank ≤ d.toNat ∧ a.principal ≤ burden d ∧ a.expense ≤ e := by
  have prev := monotone start cs h.1 a (.tail _ m)
  have := final_limits xs d cs e h
  unfold follows at prev
  omega

end Obligations.Audit.BookRecoup
