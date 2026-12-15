import Audit.BookAccessoryCutsGap
namespace Obligations.Audit.BookAccessoryCuts
open Security BookAccessory PluralObligation
open BookMatrix (fill fill_spec plus minus)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] {m n : Nat}

theorem sameCapacity (p r : Position K P) (id : p.id = r.id) (b : p.balance = r.balance)
    (u : p.due = r.due) (i : Instrument K) :
    capacity p i = capacity r i := by
  cases w : i.method <;>
    simp [capacity,permitted,w,Instrument.backing,Instrument.recognizes,id,b,u]
  all_goals
    by_cases bad : i.effective = false ∨ ¬ i.securedId = r.id
    · simp [bad]
    simp only [if_neg bad]
    by_cases z : i.principalLimit.elim r.balance (min r.balance) = 0
    · simp [Option.elim] at z
      simp [z]
    simp [Option.elim] at z
    simp [z]

theorem sameLimitAt (p r : Position K P) (id : p.id = r.id) (b : p.balance = r.balance)
    (u : p.due = r.due) (s : Sources K m n) (allowed : Nat) :
    limit p s allowed = limit r s allowed := by
  unfold limit budget ceiling
  simp only [sameCapacity p r id b u,u]

variable (p : Position K P) (s : Sources K m n)
open PerformanceTerm

def compare :=
  ∀ (a : Installments K P) (cal : Calendar) (t : Term) (d : Nat),
    p.id = a.id → p.balance = (a.position d).balance →
    let r := loanPosition a (.invalid t) cal d
    alternative s a cal t d ∧
    (p.due = r.due → ∀ upper, limit p s upper = limit r s upper) ∧
    (r.due = 0 → ∀ upper, limit r s upper = 0)

theorem compareExact : compare p s := by
  intro a cal t d id b
  let r := loanPosition a (.invalid t) cal d
  refine ⟨invalidLoan s a cal t d,fun u => sameLimitAt p r id b u s,?_⟩
  intro h cap
  change r.due = 0 at h
  change min (min cap r.due) _ = 0
  simp [h]

def review (f : BookLodgeTrace.File) (face d : Nat) (s : Sources K m n) (allowed : Nat) :=
  (∀ lapse, certified p (policy f face d s lapse) allowed) ∧
  compare p s ∧
  (limit p (policy f face d s true) allowed ≠ limit p (policy f face d s false) allowed ↔
    (∃ t, f.lodged ≤ t ∧ t ≤ d ∧ balance f face t = 0) ∧ 0 < limit p s allowed) ∧
  ∀ i : Instrument K, i.method = .independentGuarantee → (disable i).backing p = i.backing p

theorem reviewExact (f : BookLodgeTrace.File) (face d allowed : Nat) :
    review p f face d s allowed :=
  ⟨fun _ => certify _ _ _,compareExact p s,difference _ _ _ _ _ _,independent p⟩

end Obligations.Audit.BookAccessoryCuts
