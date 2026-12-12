import Audit.RedressAward
import Audit.Paragraphs

namespace Obligations.Audit.RedressCharge
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressPostings RedressAward Consistency Composition
open GuaranteeResponseConsistency.Liability
open ReturnCapacity (sum)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (p : Proceedings K P) (e : Evidence K P) (t : Moment)
    (s : State K P) (a : Award K P) (lim : LiabilityLimit) (spent above : Nat)

abbrev registered := (Paragraphs.instanceAt ⟨.security,21⟩ PUnit.unit).model

def input : Assessment Account Unit :=
  ⟨⟨a.interest,if e.penalty.isSome then above else a.sameDelayLoss,
    a.otherLoss + a.penalty,room f e t a.performance lim spent,e.conduct,a.satisfied⟩,t,t,()⟩

theorem charged (xs : List (Row K P)) (perf : Duty K P) (i n d other : Nat)
    (b : Booked f p e t s perf i n d above other lim a xs spent)
    (plain : e.penalty = none → n = 0 ∧ above = excessLoss i d)
    (special : e.penalty ≠ none → i = 0) :
    Witness registered (input f e t a lim spent above)
      (a.grossLiability,a.grossLiability - a.satisfied) := by
  let c := input f e t a lim spent above
  have r : chargeModel.derives c () () (.assessed a.grossLiability) := by
    change applyLimit (a.interest + excessLoss a.interest
      (if e.penalty.isSome then above else a.sameDelayLoss) + (a.otherLoss + a.penalty))
      (room f e t a.performance lim spent) e.conduct = .ok a.grossLiability
    obtain ⟨ep,ei,en,ed,eo⟩ := b.facts
    rw [ep,ei,en,ed,eo]
    have eq : i + excessLoss i (if e.penalty.isSome then above else d) + (other+n) =
        i+n+above+other := by
      cases h : e.penalty with
      | none => simp [plain h]
      | some x =>
        have z := special (by simp [h])
        simp [z,excessLoss]; omega
    rw [eq]
    exact b.charge
  obtain ⟨⟨x,y⟩,w⟩ := charge_realizable c trivial
  have eq : x = a.grossLiability := w.2 _ _ _ r
  have bal : y = x - a.satisfied := w.1.2
  subst y
  subst x
  exact w

structure External (xs : List (Row K P)) : Prop where
  ordinary : e.penalty = none → a.penalty = 0 ∧ above = excessLoss a.interest a.sameDelayLoss
  penalty : e.penalty ≠ none → a.interest = 0
  rows : OwnCopies.Copy (raw e s.initial t) xs
  credited : a.satisfied = sum (here s p.demand t) xs
  allocation : spent + a.satisfied = sum (included p.demand lim) xs
  witness : Witness registered (input f e t a lim spent above)
    (a.grossLiability,a.grossLiability - a.satisfied)
  duty : a.additional = Money.paymentDuty s.initial.guarantor (s.holderAt t)
    (Transfer.mk (.money e.cash)) (a.grossLiability - a.satisfied)

theorem external (rates : Interest) (c : K) (state : f.stateAt t = .ok s)
    (currency : s.initial.subject = .money c) (ok : assess f p e rates t = .ok a) :
    e.cash = c ∧ e.guarantee = s.initial.id ∧ e.guarantee = p.guarantee ∧ e.demand = p.demand ∧
      ∃ l used extra xs, External f p e t s a l used extra xs := by
  have money : ∀ v, f.stateAt t = .ok v → ∃ k, v.initial.subject = .money k := by
    intro v h
    rw [state] at h
    cases h
    exact ⟨_,currency⟩
  obtain ⟨v,h,id,matchId,key,cur,perf,i,n,d,x,o,l,plain,special,run⟩ :=
    extract f p e t a rates money ok
  rw [state] at h
  cases h
  obtain ⟨xs,u,b⟩ := booked _ _ _ _ _ _ _ _ _ _ _ _ _ run
  obtain ⟨_,ei,en,ed,_⟩ := b.facts
  refine ⟨cur c currency,id.symm,matchId,key,l,u,x,xs,?_,?_,copy _ _ _ _ b.rows,b.credited,b.allocation,
    charged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b plain special,b.duty⟩
  · rwa [ei,en,ed]
  · rwa [ei]

end Obligations.Audit.RedressCharge
