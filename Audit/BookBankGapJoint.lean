import Audit.BookBankGap
namespace Obligations.Audit.BookBankGap
open Consistency Composition Paragraphs RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
open Surety (Moment)

variable (c : Case) (observed : Option Int) (r : Profile)

theorem charge_witness (v : Nat × Nat) :
    Witness chargeModel (charges c) v ↔ chargeModel.possible (charges c) v := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro _ _ f rule
  cases f with
  | assessed n => exact ((charge_exact _ _).mp rule).2 _ h.1
  | balance n =>
    obtain ⟨x,hx,rfl⟩ := rule
    exact h.2.trans (congrArg (fun m => m - c.charge.credited)
      (((charge_exact _ _).mp hx).2 _ h.1))
  | lowerBound n | upperBound n => exact rule _ h.1

def fits (s : Shares) (v : Nat × Nat) :=
  GuaranteeLossConsistency.model.possible (losses c) s ∧
  chargeModel.possible (charges c) v ∧ matchesReport observed s v

theorem range_exact (o : Field → Int) :
    possible c observed r o ↔ ∃ s v, fits c observed s v ∧ o = sheet s v := by
  constructor
  · rintro ⟨x,w⟩
    have all := RegistryIdentity.extract (refs c) (book c observed) _ _ (o,x) w
    obtain ⟨s,a,read⟩ := all (index (refs c) false) ⟨_,rfl,rfl⟩
    obtain ⟨v,b,charge⟩ := all (index (refs c) true) ⟨_,rfl,rfl⟩
    change Shares at s
    change Nat × Nat at v
    have left := read false rfl rfl
    have right := charge true rfl rfl
    have bank : o .bank = s.bank := left .bank _ rfl
    refine ⟨s,v,⟨a.1,b.1,?_⟩,?_⟩
    · intro delta eq
      have pay : o .bank = delta + v.2 := right .bank _ (show liability observed v .bank = _
        from by simp [liability,eq])
      omega
    · funext k
      cases k
      · exact bank
      · exact left .principal _ rfl
      · exact left .surety _ rfl
      · exact right .gross _ rfl
      · exact right .balance _ rfl
  · rintro ⟨s,v,⟨a,b,eq⟩,rfl⟩
    have left : ParagraphFields.extendsReport (sheet s v) (allocation s) := by
      rintro (_|_|_|_|_) z h <;> first | exact Option.some.inj h | cases h
    have right : ParagraphFields.extendsReport (sheet s v) (liability observed v) := by
      rintro (_|_|_|_|_) z h
      · cases t : observed with
        | none => simp [liability,t] at h
        | some delta =>
          have yes := eq delta t
          simp [liability,t] at h
          simp [sheet]
          omega
      all_goals first | exact Option.some.inj h | cases h
    apply (RegistryIdentity.exact (refs c) (book c observed) _ _ _).mpr
    rintro _ ⟨i,rfl,_⟩
    cases i
    · refine ⟨s,GuaranteeLossConsistency.loss_witness _ c.admissible _ a,?_⟩
      rintro (_|_) same _
      · exact left
      · have bad : (21 : Nat) = 19 := congrArg (fun u => (number (refs c) u).2.val) same
        contradiction
    · refine ⟨v,(charge_witness c v).mpr b,?_⟩
      rintro (_|_) same _
      · have bad : (19 : Nat) = 21 := congrArg (fun u => (number (refs c) u).2.val) same
        contradiction
      · exact right

theorem works_exact :
    works (refs c) (plan c observed) (fun b => b = input c) r ↔ ∃ s v, fits c observed s v := by
  rw [BookPins.works_exact _ _ _ _ (fun _ => 0)]
  have check := BookPins.certificate_iff _ _ _ (fun _ => True) (fun _ => 0) (valid c observed r)
  constructor
  · intro test
    obtain ⟨⟨o,x⟩,w⟩ := check.mp (test _ rfl).2
    obtain ⟨s,v,h,_⟩ := (range_exact c observed r o).mp ⟨x,w⟩
    exact ⟨s,v,h⟩
  · rintro ⟨s,v,h⟩ b rfl
    obtain ⟨x,w⟩ := (range_exact c observed r _).mpr ⟨s,v,h,rfl⟩
    exact ⟨valid c observed r,check.mpr ⟨(_,x),w⟩⟩

theorem separate : works (refs c) (plan c none) (fun b => b = input c) r := by
  obtain ⟨s,w⟩ := GuaranteeLossConsistency.loss_realizable (losses c) c.admissible
  obtain ⟨v,h⟩ := charge_realizable (charges c) trivial
  exact (works_exact ..).mpr ⟨s,v,w.1,h.1,by intro _ bad; contradiction⟩

end Obligations.Audit.BookBankGap
