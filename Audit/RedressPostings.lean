import Audit.RedressRecords

namespace Obligations.Audit.RedressPostings
open IndependentGuarantee Variation GuarantorLiability RedressRecords
open ReturnCapacity (sum)
variable {K P : Type} [DecidableEq K]

variable (s : State K P) (k : K) (t : Moment) (lim : LiabilityLimit)
def counts (r : ReceiptOfRedress K P) :=
  decide (r.discharges = some true) && decide (r.demand = k) &&
    decide ((s.releases.keepsAccrued r.atTime t).toOption = some true)

def here (x : Row K P) := if counts s k t x.2 then x.2.amount else 0
def included (x : Row K P) :=
  if x.2.discharges = some true ∧ (x.2.demand = k ∨ lim ≠ .ordinary) then x.2.amount else 0

def post (x : Row K P) (z : MProd Nat Nat) : Except RedressRecords.Error (ForInStep (MProd Nat Nat)) :=
  match x with
  | (_,r) =>
    if r.amount = 0 || r.discharges = some false then pure (.yield z) else do
      pure PUnit.unit
      if r.demand != k && lim = .ordinary then pure (.yield z) else do
        pure PUnit.unit
        if r.discharges.isNone then throw .title
        if r.demand = k && (← (s.releases.keepsAccrued r.atTime t).mapError (fun why =>
            GuarantorLiability.Issue.file (.release why))) then
          pure PUnit.unit
          pure (.yield ⟨z.fst,z.snd+r.amount⟩)
        else
          pure PUnit.unit
          pure (.yield ⟨z.fst+r.amount,z.snd⟩)

theorem one (x : Row K P) (a b : Nat) (out : ForInStep (MProd Nat Nat))
    (h : post s k t lim x ⟨a,b⟩ = .ok out) :
    ∃ c d, out = .yield ⟨c,d⟩ ∧ d = b + here s k t x ∧ c + d = a + b + included k lim x := by
  obtain ⟨i,r⟩ := x
  by_cases z : r.amount = 0
  · simp [post,z,pure,Except.pure] at h
    subst out
    exact ⟨a,b,rfl,by simp [here,z],by simp [included,z]⟩
  cases title : r.discharges with
  | none =>
    by_cases omitRow : r.demand ≠ k ∧ lim = .ordinary
    · simp [post,z,title,omitRow,pure,Except.pure,bind,Except.bind] at h
      subst out
      exact ⟨a,b,rfl,by simp [here,counts,title],by simp [included,title]⟩
    simp [post,z,title,omitRow,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at h
  | some v =>
    cases v with
    | false =>
      simp [post,z,title,pure,Except.pure] at h
      subst out
      exact ⟨a,b,rfl,by simp [here,counts,title],by simp [included,title]⟩
    | true =>
      by_cases omitRow : r.demand ≠ k ∧ lim = .ordinary
      · simp [post,z,title,omitRow,pure,Except.pure,bind,Except.bind] at h
        subst out
        exact ⟨a,b,rfl,by simp [here,counts,omitRow.1],by simp [included,omitRow.1,omitRow.2]⟩
      have inc : r.demand = k ∨ lim ≠ .ordinary := by
        by_cases eq : r.demand = k
        · exact .inl eq
        exact .inr (fun q => omitRow ⟨eq,q⟩)
      cases keep : s.releases.keepsAccrued r.atTime t with
      | error err => simp [post,z,title,omitRow,keep,Except.mapError,pure,Except.pure,bind,Except.bind] at h
      | ok v =>
        cases v <;> by_cases key : r.demand = k <;>
          simp [post,z,title,omitRow,keep,Except.mapError,pure,Except.pure,bind,Except.bind] at h <;>
          (try simp [key] at h) <;> subst out <;> refine ⟨_,_,rfl,?_,?_⟩ <;>
          simp [here,counts,keep,Except.toOption,included,title,inc] <;> simp_all <;> omega

theorem totals (xs : List (Row K P)) (a b : Nat) (out : MProd Nat Nat)
    (h : List.forIn.loop (post s k t lim) xs ⟨a,b⟩ = .ok out) :
    out.snd = b + sum (here s k t) xs ∧
    out.fst + out.snd = a + b + sum (included k lim) xs := by
  induction xs generalizing a b with
  | nil =>
    change Except.ok _ = _ at h
    cases h
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.forIn.loop] at h
    cases e : post s k t lim x ⟨a,b⟩ with
    | error err => rw [e] at h; contradiction
    | ok z =>
      obtain ⟨c,d,rfl,l,r⟩ := one _ _ _ _ _ _ _ _ e
      rw [e] at h
      obtain ⟨p,q⟩ := ih c d h
      rw [sum,sum]
      constructor <;> omega

end Obligations.Audit.RedressPostings
