import Audit.RedressPool

namespace Obligations.Audit.RedressReplay
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressAward RedressPool
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (p : Proceedings K P) (e : Evidence K P) (t : Moment)
    (rates : Interest) (a : Award K P)

def reserve (r : Nat) := {e with reservedForOthers := some r}

private theorem proceed {α β : Type} {v : Except RedressRecords.Error α}
    {k l : α → Except RedressRecords.Error β} {z : β}
    (h : (v >>= k) = .ok z)
    (follow : ∀ b, k b = .ok z → ∃ w, l b = .ok w) :
    ∃ w, (v >>= l) = .ok w := by
  cases v with
  | error => contradiction
  | ok b => exact follow b h

theorem rerun (s : State K P) (d : Duty K P) (i n delay x o : Nat) (lim : LiabilityLimit) (r : Nat)
    (fault : e.conduct = .absenceOfIntentProved)
    (h : settle f p (reserve e 0) t s d i n delay x o lim = .ok a) :
    ∃ b, settle f p (reserve e r) t s d i n delay x o lim = .ok b := by
  unfold settle at h ⊢
  apply proceed h
  intro xs h
  apply proceed h
  rintro ⟨spent,got⟩ h
  cases lim with
  | ordinary => exact ⟨a,h⟩
  | interpretationRequired => contradiction
  | additional cap =>
    simp only [reserve,Option.isNone, Bool.and_false, Bool.false_eq_true, if_false,
      (show LiabilityLimit.additional cap ≠ .includingPrincipal cap by intro eq; cases eq),
      fault,applyLimit]
    split <;> exact ⟨_,rfl⟩
  | includingPrincipal cap =>
    simp only [reserve,Option.isNone, Bool.and_false, Bool.false_eq_true, if_false, if_true,
      fault,applyLimit] at h ⊢
    apply proceed h
    intro _ h
    split at h
    · contradiction
    · rename_i cond
      simp only [if_neg cond]
      apply proceed h
      intro _ h
      apply proceed h
      intro _ _
      split <;> exact ⟨_,rfl⟩

structure Basis (K P : Type) where
  performance : Duty K P
  interest : Nat
  sanction : Nat
  delay : Nat
  above : Nat
  other : Nat

variable (s : State K P) (cap : Nat) (b : Basis K P) (archive : List (Row K P))

def finish (r : Nat) := settle f p (reserve e r) t s b.performance b.interest
  b.sanction b.delay b.above b.other (.additional cap)

def demand := b.interest + b.sanction + b.above + b.other -
  ReturnCapacity.sum (RedressPostings.here s p.demand t) archive

theorem amount (r : Nat) (fault : e.conduct = .absenceOfIntentProved)
    (same : OwnCopies.Copy (raw e s.initial t) archive)
    (ok : finish f p e t s cap b r = .ok a) :
    net a = min (demand p t s b archive) (cap - ReturnCapacity.sum paid archive - r) := by
  obtain ⟨xs,u,h⟩ := booked f p (reserve e r) t s _ _ _ _ _ _ (.additional cap) a ok
  have rows : OwnCopies.Copy (raw e s.initial t) xs := copy e _ _ xs h.rows
  have prev := OwnCopies.same_sum rows same (RedressPostings.here s p.demand t)
  have bal : u + a.satisfied = ReturnCapacity.sum paid archive := by
    rw [h.allocation,← OwnCopies.same_sum rows same paid]
    apply ReturnCapacity.sum_eq
    intro x _
    simp [RedressPostings.included,paid]
  have v := h.charge
  simp only [room,reserve,Option.getD,fault,applyLimit] at v
  unfold net demand
  rw [← prev,← h.credited]
  split at v <;> change Except.ok _ = Except.ok _ at v <;> injection v <;> omega

structure Ready : Prop where
  route : ∀ r, assess f p (reserve e r) rates t = finish f p e t s cap b r
  valid : ∃ a, assess f p (reserve e 0) rates t = .ok a
  terms : e.conduct = .absenceOfIntentProved
  rows : OwnCopies.Copy (raw e s.initial t) archive

theorem replay (h : Ready f p e t rates s cap b archive) (r : Nat) :
    ∃ out, assess f p (reserve e r) rates t = .ok out ∧
      net out = min (demand p t s b archive) (cap - ReturnCapacity.sum paid archive - r) := by
  obtain ⟨z,ok⟩ := h.valid
  rw [h.route] at ok ⊢
  obtain ⟨out,run⟩ := rerun f p e t z s _ _ _ _ _ _ (.additional cap) r h.terms ok
  exact ⟨out,run,amount f p e t out s cap b archive r h.terms h.rows run⟩

section Family
open ReturnCapacity (sum distinct)
variable {I : Type} (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)
    (rate : I → Interest) (basis : I → Basis K P) (plan : I → Nat)

def Runs := ∀ i ∈ ids, ∃ out,
  assess f (proc i) (reserve (facts i) (sum plan ids - plan i)) (rate i) t = .ok out ∧
    net out = plan i

theorem feasible (h : ∀ i ∈ ids, Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive) :
    Runs f t ids proc facts rate plan ↔
      Agreed ids (cap - sum paid archive) (fun i => demand (proc i) t s (basis i) archive) plan := by
  constructor
  · intro run i m
    obtain ⟨a,ok,eq⟩ := run i m
    obtain ⟨z,hz,val⟩ := replay _ _ _ _ _ _ _ _ _ (h i m) (sum plan ids - plan i)
    rw [ok] at hz
    cases hz
    exact eq.symm.trans val
  · intro agree i m
    obtain ⟨z,hz,val⟩ := replay _ _ _ _ _ _ _ _ _ (h i m) (sum plan ids - plan i)
    exact ⟨z,hz,val.trans (agree i m).symm⟩

theorem assemble [DecidableEq I] (d : distinct ids)
    (h : ∀ i ∈ ids, Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive) :
    ∃ assign, Runs f t ids proc facts rate assign ∧
      sum assign ids = min (sum (fun i => demand (proc i) t s (basis i) archive) ids)
        (cap - sum paid archive) := by
  obtain ⟨assign,ha⟩ := exists_plan ids (cap - sum paid archive)
    (fun i => demand (proc i) t s (basis i) archive) d
  exact ⟨assign,(feasible _ _ _ _ _ _ _ _ _ _ _ h).mpr ha,((exact_pool ..).mp ha).2⟩

end Family
end Obligations.Audit.RedressReplay
