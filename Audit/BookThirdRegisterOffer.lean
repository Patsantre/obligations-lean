import Audit.BookPayerTests
namespace Obligations.Audit.BookThirdRegister
open ThirdPartyPayment BookPayer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Proposal where
  late : Bool
  assigned : Circumstance
  risk : Circumstance
  inPerson : Bool
  proper : Bool
  neighbour : Bool

def offer (p : Proposal) : Offer313 :=
  ⟨.money p.late,p.assigned,p.risk,p.inPerson,p.proper⟩

structure Grounds where
  required : Bool
  listed : Bool
  refusalDefault : Bool
  additional : Bool
  deriving DecidableEq

def extra (p : Proposal) :=
  p.neighbour && !p.late && p.proper && !p.inPerson && p.assigned == .absent && p.risk == .absent

theorem extraExact (p : Proposal) :
    extra p = true ↔ author (offer p) p.neighbour ≠ (offer p).mustAccept := by
  rw [extension]
  simp [extra,offer,and_assoc]

def grounds (p : Proposal) : Grounds :=
  if p.inPerson then ⟨false,false,false,false⟩
  else if p.neighbour && decide (offer p = garden p.late) then
    ⟨true,p.late,p.late,!p.late⟩
  else ⟨author (offer p) p.neighbour,(offer p).mustAccept,(offer p).creditorInDefault true,extra p⟩

def legal (p : Proposal) (g : Grounds) :=
  g.required = author (offer p) p.neighbour ∧ g.listed = (offer p).mustAccept ∧
  g.refusalDefault = (offer p).creditorInDefault true ∧
  (g.additional = true ↔ author (offer p) p.neighbour ≠ (offer p).mustAccept)

theorem correct (p : Proposal) : legal p (grounds p) := by
  unfold grounds
  split
  · next h =>
    have one := personal (offer p) p.neighbour h
    have two := (personalPerformanceException (offer p) h true).1
    simp [legal,one,two]
  split
  · next h =>
    obtain ⟨n,e⟩ := (show p.neighbour = true ∧ decide (offer p = garden p.late) = true by simpa only [Bool.and_eq_true] using h)
    have k := of_decide_eq_true e
    obtain ⟨a,b,c,d,f⟩ := garden_cases
    have l : (garden true).creditorInDefault true = true := rfl
    cases t : p.late <;> rw [t] at k <;> simp [legal,k,n,a,b,c,d,f,l]
  exact ⟨rfl,rfl,rfl,extraExact p⟩

theorem legalExact (p : Proposal) (g : Grounds) : legal p g ↔ g = grounds p := by
  refine ⟨?_,by rintro rfl; exact correct p⟩
  intro h
  have k := correct p
  have a := h.1.trans k.1.symm
  have b := h.2.1.trans k.2.1.symm
  have c := h.2.2.1.trans k.2.2.1.symm
  have d := Bool.eq_iff_iff.mpr (h.2.2.2.trans k.2.2.2.symm)
  exact (show ∀ u v : Grounds, u.required = v.required → u.listed = v.listed →
    u.refusalDefault = v.refusalDefault → u.additional = v.additional → u = v by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e f i j
      simp_all only [Grounds.mk.injEq,and_self]) _ _ a b c d

end Obligations.Audit.BookThirdRegister
