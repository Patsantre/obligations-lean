import Audit.BookChronologyPlan
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
open Paragraphs RegistryIdentity BookReadings

variable (s : Stages) (r : Profile)
theorem range_exact (o : Sheet) :
    possible s r o ↔ ∃ x n, Witness repeatModel s.payment x ∧ Witness filingModel s.filing n ∧
      s.last = some x.creditedFromSurety ∧ o = sheet x n := by
  constructor
  · rintro ⟨rows,w⟩
    have all := RegistryIdentity.extract (refs s) (data _ (plan s)) _ _ (o,rows) w
    obtain ⟨x,wx,fit⟩ := all (index (refs s) false) ⟨_,rfl,rfl⟩
    obtain ⟨n,wn,fit'⟩ := all (index (refs s) true) ⟨_,rfl,rfl⟩
    change PaymentSplit at x
    change Nat at n
    have left := fit false rfl rfl
    have right := fit' true rfl rfl
    have credit : o .credit = some x.creditedFromSurety := left .credit _ rfl
    have last : o .credit = s.last := right .credit _ rfl
    refine ⟨x,n,wx,wn,last.symm.trans credit,?_⟩
    funext k
    cases k
    · exact credit
    · exact left .excess _ rfl
    · exact left .repeated _ rfl
    · exact right .surviving _ rfl
  rintro ⟨x,n,wx,wn,eq,rfl⟩
  apply (RegistryIdentity.exact (refs s) (data _ (plan s)) _ _ _).mpr
  rintro _ ⟨i,rfl,_⟩
  cases i
  · refine ⟨x,wx,?_⟩
    rintro (_|_) e _
    · change ParagraphFields.extendsReport _ (earlier x)
      rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
    · have bad : (11 : Nat) = 10 := congrArg (fun u => (number (refs s) u).2.val) e
      contradiction
  · refine ⟨n,wn,?_⟩
    rintro (_|_) e _
    · have bad : (10 : Nat) = 11 := congrArg (fun u => (number (refs s) u).2.val) e
      contradiction
    change ParagraphFields.extendsReport _ (later s n)
    rintro (_|_|_|_) v h
    · exact eq.symm.trans (Option.some.inj h)
    all_goals first | exact Option.some.inj h | cases h

def split :=
  let h := s.payment.history
  splitPayment h.cash h.beforeDebtor h.afterDebtor

theorem certified (h : repeatModel.admissible s.payment) (g : filingModel.admissible s.filing) :
    works (refs s) (plan s) (fun b => b = input s) r ↔
      s.last = some (split s).creditedFromSurety := by
  constructor
  · rintro ⟨_,all⟩
    obtain ⟨⟨o,rows⟩,w⟩ := all (assess (input s) r) ⟨rfl,rfl⟩
    obtain ⟨x,_,wx,_,last,_⟩ := (range_exact s r o).mp ⟨rows,w⟩
    exact (show x = split s from (repeat_iff _ h x).mp wx.1) ▸ last
  intro last
  obtain ⟨x,wx⟩ := repeat_realizable _ h
  obtain ⟨n,wn⟩ := filing_realizable _ g
  have eq : x = split s := (repeat_iff _ h x).mp wx.1
  obtain ⟨rows,w⟩ := (range_exact s r (sheet x n)).mpr ⟨x,n,wx,wn,eq.symm ▸ last,rfl⟩
  refine ⟨fun _ e => e.symm ▸ valid s r h g,?_⟩
  rintro ⟨history,cut,known,reading⟩ ⟨e,eqr⟩
  change reading = r at eqr
  subst reading
  change Assessment.mk history cut known () = input s at e
  unfold registry at w
  rw [← e] at w
  exact ⟨(_,rows),w⟩

end Obligations.Audit.BookChronology
