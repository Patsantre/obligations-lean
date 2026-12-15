import Audit.BookClaimRevisedArchive
namespace Obligations.Audit.BookClaimRevisedEvidence
open IndependentGuarantee.BeneficiaryLiability BookFinding
open BookClaimRevisedCosts
open BookSameData (Expenses)
open BookAnnex (file grounds dossier reason)
open BookExpenseLink (recourse)
open BookClaimCausation (distribution)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def edit (n : Nat) (a : Finding) : Finding := {a with payableAnyway := some n}
def reports (e : Expenses) (n : Nat) := e.reports.map (edit n)

theorem preserve (n : Nat) {xs ys : List Finding} (h : covers xs ys) :
    covers (xs.map (edit n)) (ys.map (edit n)) := by
  intro a ha
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp ha
  obtain ⟨c,k,t,s⟩ := h b m
  exact ⟨edit n c,List.mem_map.mpr ⟨c,k,rfl⟩,t,rfl,s.2⟩

variable (e : Expenses) (n m : Nat)
theorem mapped : equivalent [finding e.g n] (reports e n) :=
  ⟨preserve n e.eq.1,preserve n e.eq.2⟩

theorem append {xs ys us vs : List Finding} (a : covers xs ys) (b : covers us vs) :
    covers (xs ++ us) (ys ++ vs) := by
  intro f hf
  have disj : f ∈ xs ∨ f ∈ us := by
    clear a
    induction xs with
    | nil => exact .inr hf
    | cons x xs ih =>
      rcases List.mem_cons.mp hf with e|m
      · exact .inl (List.mem_cons.mpr (.inl e))
      exact (ih m).imp_left (List.mem_cons.mpr ∘ Or.inr)
  rcases disj with h|h
  · obtain ⟨g,k,t,s⟩ := a f h
    exact ⟨g,List.mem_append_of_mem_left _ k,t,s⟩
  obtain ⟨g,k,t,s⟩ := b f h
  exact ⟨g,List.mem_append_of_mem_right _ k,t,s⟩

local notation "End" => BookBankGap.actual.cut

theorem collision :
    actual (reports e n ++ reports e m) End = .error .conflictingEvidence ↔ n ≠ m := by
  have eq : equivalent [finding e.g n,finding e.g m] (reports e n ++ reports e m) :=
    ⟨append (mapped e n).1 (mapped e m).1,append (mapped e n).2 (mapped e m).2⟩
  have filtered : equivalent [finding e.g n,finding e.g m]
      (visible (reports e n ++ reports e m) End) := ⟨filterCovers eq.1 End,filterCovers eq.2 End⟩
  rw [clash_iff]
  constructor
  · intro bad h
    subst m
    obtain ⟨a,b,ma,mb,ne⟩ := liftClash ⟨filtered.2,filtered.1⟩ bad
    have u := ma.1
    have v := mb.1
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at u v
    subst a; subst b
    exact ne (reflexive _)
  intro ne
  apply liftClash filtered
  refine ⟨finding e.g n,finding e.g m,⟨by simp,?_⟩,⟨by simp,?_⟩,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> rfl
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> rfl
  intro h
  exact ne (Option.some.inj h.1)

variable (f : BookShareHistory.Schedule) (u v : Nat)
local notation "S" => distribution f n
local notation "D" => dossier (grounds e.g) (some S) e.x e.y (reason e.a) (reason e.b)

def matchesAt :=
  ∃ z, assess file recourse {D with findings := reports e n} End = .ok z ∧
    (z.paymentLoss,z.bankCapitalCeiling,z.bankBalance,z.principalBalance) =
      (S,some 30,u,v)

theorem match_iff : matchesAt e n f u v ↔ accepted f n e u v := by
  simp only [matchesAt,accepted,assessAt]
  simp only [←award_iff file recourse D End (mapped e n)]
  cases assess file recourse {D with findings := [finding e.g n]} End <;> simp [Except.map]

end Obligations.Audit.BookClaimRevisedEvidence
