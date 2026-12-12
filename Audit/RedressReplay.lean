import Audit.RedressRerun

namespace Obligations.Audit.RedressReplay
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressAward RedressPool
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (p : Proceedings K P) (e : Evidence K P) (t : Moment)
    (rates : Interest) (a : Award K P)


def reaches (run : Nat → Except RedressRecords.Error (Award K P)) :=
  ∃ (s : State K P) (d : Duty K P) (i n delay x o : Nat) (lim : LiabilityLimit),
    f.stateAt t = .ok s ∧ run = fun r => settle f p (reserve e r) t s d i n delay x o lim

private theorem nextStep {α : Type} {v : Except RedressRecords.Error α}
    {k : Nat → α → Except RedressRecords.Error (Award K P)}
    (h : (v >>= k 0) = .ok a)
    (follow : ∀ b, k 0 b = .ok a → reaches f p e t (fun r => k r b)) :
    reaches f p e t (fun r => v >>= k r) := by
  cases v with
  | error => contradiction
  | ok b => exact follow b h

private theorem branch {q : Prop} [Decidable q]
    {x y : Nat → Except RedressRecords.Error (Award K P)}
    (h : (if q then x 0 else y 0) = .ok a)
    (yes : x 0 = .ok a → reaches f p e t x)
    (no : y 0 = .ok a → reaches f p e t y) :
    reaches f p e t (fun r => if q then x r else y r) := by
  by_cases b : q
  · simp only [if_pos b] at h ⊢
    exact yes h
  · simp only [if_neg b] at h ⊢
    exact no h

private theorem start (s : State K P)
    {k : Nat → State K P → Except RedressRecords.Error (Award K P)}
    (h : (Except.ok s >>= k 0) = .ok a)
    (follow : k 0 s = .ok a → reaches f p e t (fun r => k r s)) :
    reaches f p e t (fun r => Except.ok s >>= k r) := follow h

private theorem projcash (r : Nat) : (reserve e r).cash = e.cash := rfl
private theorem projconduct (r : Nat) : (reserve e r).conduct = e.conduct := rfl
private theorem projdemand (r : Nat) : (reserve e r).demand = e.demand := rfl
private theorem projguarantee (r : Nat) : (reserve e r).guarantee = e.guarantee := rfl
private theorem projlossOwner (r : Nat) : (reserve e r).lossOwner = e.lossOwner := rfl
private theorem projlosses (r : Nat) : (reserve e r).losses = e.losses := rfl
private theorem projtiming (r : Nat) : (reserve e r).timing = e.timing := rfl
private theorem pen (r : Nat) : (reserve e r).penalty = e.penalty := rfl
set_option maxHeartbeats 1400000 in
theorem path (s : State K P) (c : K) (state : f.stateAt t = .ok s)
    (money : s.initial.subject = .money c) (h : assess f p (reserve e 0) rates t = .ok a) :
    reaches f p e t (fun r => assess f p (reserve e r) rates t) := by
  unfold assess at h ⊢
  rw [state] at h ⊢
  apply start f p e t a s
  · exact h
  intro h
  simp only [money,pen,projcash,projconduct,projdemand,projguarantee,projlossOwner,projlosses,projtiming] at h ⊢
  all_goals
    repeat' first
      | (change Except.error _ = Except.ok _ at h; cases h)
      | (exact ⟨s,_,_,_,_,_,_,_,state,rfl⟩)
      | (apply nextStep _ _ _ _ _ h; clear h; intro b h; try first | (change MProd _ _ at b; cases b) | (change Prod _ _ at b; cases b))
      | (apply branch _ _ _ _ _ h <;> clear h <;> intro h)
  all_goals
    have options : e.penalty = none ∨ ∃ v, e.penalty = some v := by
      cases e.penalty with
      | none => exact Or.inl rfl
      | some v => exact Or.inr ⟨v,rfl⟩
    rcases options with ep | ⟨v,ep⟩ <;> simp only [ep] at h ⊢
  all_goals
    repeat' first
      | (change Except.error _ = Except.ok _ at h; cases h)
      | (exact ⟨s,_,_,_,_,_,_,_,state,rfl⟩)
      | (apply nextStep _ _ _ _ _ h; clear h; intro b h; try first | (change MProd _ _ at b; cases b) | (change Prod _ _ at b; cases b))
      | (apply branch _ _ _ _ _ h <;> clear h <;> intro h)

  all_goals
    split at h <;> rename_i cond <;> simp only [cond,if_true,if_false]
  all_goals
    apply nextStep f p e t a
    · exact h
    intro lim _
    exact ⟨s,_,_,_,_,_,_,lim,state,rfl⟩

/-- При доказанном отсутствии умысла изменение заданного резерва сохраняет
успех расчёта, основание начислений и сумму зачтённых платежей. -/
theorem stable (s : State K P) (c : K) (state : f.stateAt t = .ok s)
    (money : s.initial.subject = .money c) (h : assess f p (reserve e 0) rates t = .ok a)
    (fault : e.conduct = .absenceOfIntentProved) (r : Nat) :
    ∃ z, assess f p (reserve e r) rates t = .ok z ∧
      z.performance = a.performance ∧ z.interest = a.interest ∧
      z.penalty = a.penalty ∧ z.sameDelayLoss = a.sameDelayLoss ∧
      z.otherLoss = a.otherLoss ∧ z.satisfied = a.satisfied := by
  obtain ⟨v,d,i,n,delay,x,o,lim,_,eq⟩ := path f p e t rates a s c state money h
  have zero := (congrFun eq 0).symm.trans h
  obtain ⟨z,ok⟩ := rerun f p e t a v d i n delay x o lim r fault zero
  obtain ⟨xs,_,old⟩ := booked _ _ _ _ _ _ _ _ _ _ _ _ _ zero
  obtain ⟨ys,_,new⟩ := booked _ _ _ _ _ _ _ _ _ _ _ _ _ ok
  have same : e.posted v.initial t = .ok xs := old.rows
  have rows : e.posted v.initial t = .ok ys := new.rows
  rw [same] at rows
  cases rows
  obtain ⟨p₁,i₁,n₁,d₁,o₁⟩ := old.facts
  obtain ⟨p₂,i₂,n₂,d₂,o₂⟩ := new.facts
  exact ⟨z,(congrFun eq r).trans ok,p₂.trans p₁.symm,i₂.trans i₁.symm,
    n₂.trans n₁.symm,d₂.trans d₁.symm,o₂.trans o₁.symm,new.credited.trans old.credited.symm⟩

end Obligations.Audit.RedressReplay
