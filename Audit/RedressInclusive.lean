import Audit.RedressRerun

/- Общий предел с основным долгом. Реконструкция для закрытого перечня
требований. Резерв охватывает как исполнение по остальным требованиям,
так и отведённые им доплаты. Прошлые платежи в резерв не включаются. -/
namespace Obligations.Audit.RedressInclusive
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressAward RedressPool RedressReplay
open ReturnCapacity (sum distinct)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (p : Proceedings K P) (e : Evidence K P) (t : Moment)
    (rates : Interest) (s : State K P) (cap : Nat) (b : Basis K P) (archive : List (Row K P))

def principal := RedressAward.quantity b.performance

def finish (r : Nat) := settle f p (reserve e r) t s b.performance b.interest
  b.sanction b.delay b.above b.other (.includingPrincipal cap)

structure Ready : Prop where
  route : ∀ r, assess f p (reserve e r) rates t = finish f p e t s cap b r
  valid : ∃ a, assess f p (reserve e 0) rates t = .ok a
  terms : e.conduct = .absenceOfIntentProved
  rows : OwnCopies.Copy (raw e s.initial t) archive

variable (past : Nat)

theorem replay (posted : f.principalPaid t = .ok past)
    (h : Ready f p e t rates s cap b archive) (r : Nat) :
    ∃ a, assess f p (reserve e r) rates t = .ok a ∧ a.performance = b.performance ∧
      net a = min (demand p t s b archive) (cap - past - sum paid archive - principal b - r) := by
  obtain ⟨z,ok⟩ := h.valid
  rw [h.route] at ok ⊢
  obtain ⟨a,run⟩ := rerun f p e t z s _ _ _ _ _ _ (.includingPrincipal cap) r h.terms ok
  obtain ⟨xs,u,v⟩ := booked _ _ _ _ _ _ _ _ _ _ _ _ _ run
  refine ⟨a,run,v.facts.1,?_⟩
  have rows : OwnCopies.Copy (raw e s.initial t) xs := copy e _ _ xs v.rows
  have prev := OwnCopies.same_sum rows h.rows (RedressPostings.here s p.demand t)
  have bal : u + a.satisfied = sum paid archive := by
    rw [v.allocation,← OwnCopies.same_sum rows h.rows paid]
    apply ReturnCapacity.sum_eq
    intro x _
    simp [RedressPostings.included,paid]
  have val := v.charge
  simp only [room,reserve,posted,Except.toOption,Option.getD,h.terms,applyLimit] at val
  unfold net demand principal
  rw [← prev,← v.credited]
  split at val <;> change Except.ok _ = Except.ok _ at val <;> injection val <;> omega

variable {I : Type} (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)
    (rate : I → Interest) (basis : I → Basis K P) (plan : I → Nat)

def fixed := past + sum paid archive + sum (fun i => principal (basis i)) ids
def claims (i : I) := demand (proc i) t s (basis i) archive
def reserved (i : I) :=
  sum (fun j => principal (basis j) + plan j) ids - (principal (basis i) + plan i)

def Runs := ∀ i ∈ ids, ∃ out,
  assess f (proc i) (reserve (facts i) (reserved ids basis plan i)) (rate i) t = .ok out ∧
    out.performance = (basis i).performance ∧ net out = plan i

theorem available (i : I) (m : i ∈ ids) :
    cap - past - sum paid archive - principal (basis i) - reserved ids basis plan i =
      cap - fixed archive past ids basis - (sum plan ids - plan i) := by
  unfold fixed reserved
  rw [ReturnCapacity.add ids (fun j => principal (basis j)) plan]
  have x := atom i ids (fun j => principal (basis j)) m
  have y := atom i ids plan m
  dsimp only at x
  omega

theorem feasible (posted : f.principalPaid t = .ok past)
    (h : ∀ i ∈ ids, Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive) :
    Runs f t ids proc facts rate basis plan ↔
      Agreed ids (cap - fixed archive past ids basis) (claims t s archive proc basis) plan := by
  have one (i) (m : i ∈ ids) := replay _ _ _ _ _ _ _ _ _ _ posted (h i m) (reserved ids basis plan i)
  constructor
  · intro run i m
    obtain ⟨a,ok,_,eq⟩ := run i m
    obtain ⟨z,hz,_,val⟩ := one i m
    rw [ok] at hz
    cases hz
    rw [available cap archive past ids basis plan i m] at val
    exact eq.symm.trans val
  · intro agree i m
    obtain ⟨z,hz,perf,val⟩ := one i m
    rw [available cap archive past ids basis plan i m] at val
    exact ⟨z,hz,perf,val.trans (agree i m).symm⟩

/-- Нулевые дополнительные выплаты не устраняют уже возникшее превышение. -/
theorem fits [DecidableEq I] (d : distinct ids) (posted : f.principalPaid t = .ok past)
    (h : ∀ i ∈ ids, Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive) :
    (∃ assign, Runs f t ids proc facts rate basis assign ∧
      fixed archive past ids basis + sum assign ids ≤ cap) ↔
      fixed archive past ids basis ≤ cap := by
  constructor
  · rintro ⟨_,_,le⟩
    exact Nat.le_trans (Nat.le_add_right ..) le
  intro enough
  obtain ⟨assign,ha⟩ := exists_plan ids (cap - fixed archive past ids basis)
    (claims t s archive proc basis) d
  refine ⟨assign,(feasible _ _ _ _ _ _ _ _ _ _ _ _ posted h).mpr ha,?_⟩
  have total := ((exact_pool ..).mp ha).2
  omega

/-- Одновременная проверка резерва и предела по результатам расчётов. -/
def unpaid (a : Award K P) := RedressAward.quantity a.performance + net a

def check (out : I → Award K P) (r : I → Option Nat) :=
  checkReserves ids (fun i => unpaid (out i)) r &&
    decide (past + sum paid archive + sum (fun i => unpaid (out i)) ids ≤ cap)

theorem check_ok (out : I → Award K P) (r : I → Option Nat)
    (perf : ∀ i ∈ ids, (out i).performance = (basis i).performance) :
    check cap archive past ids out r = true ↔
      (∀ i ∈ ids, r i = some (reserved ids basis (fun j => net (out j)) i)) ∧
        fixed archive past ids basis + sum (fun i => net (out i)) ids ≤ cap := by
  have eq (i) (m : i ∈ ids) : unpaid (out i) = principal (basis i) + net (out i) := by
    unfold unpaid principal
    rw [perf i m]
  have total := ReturnCapacity.sum_eq ids _ _ eq
  rw [check,Bool.and_eq_true,checkReserves_ok,decide_eq_true_eq,total]
  unfold reserved fixed
  apply and_congr
  · constructor <;> intro ok i m <;> specialize ok i m <;> rw [eq i m] at * <;> exact ok
  · rw [ReturnCapacity.add ids (fun i => principal (basis i)) (fun i => net (out i))]
    omega

theorem checked (out : I → Award K P) (r : I → Nat)
    (posted : f.principalPaid t = .ok past)
    (h : ∀ i ∈ ids, Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (run : ∀ i ∈ ids, assess f (proc i) (reserve (facts i) (r i)) (rate i) t = .ok (out i)) :
    check cap archive past ids out (fun i => some (r i)) = true ↔
      (∀ i ∈ ids, r i = reserved ids basis (fun j => net (out j)) i) ∧
      fixed archive past ids basis ≤ cap ∧
      sum (fun i => net (out i)) ids = min (sum (claims t s archive proc basis) ids)
        (cap - fixed archive past ids basis) := by
  have perf (i) (m : i ∈ ids) : (out i).performance = (basis i).performance := by
    obtain ⟨z,ok,eq,_⟩ := replay _ _ _ _ _ _ _ _ _ _ posted (h i m) (r i)
    rw [run i m] at ok
    cases ok
    exact eq
  rw [check_ok cap archive past ids basis out _ perf]
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨correct,bound⟩
    refine ⟨correct,Nat.le_trans (Nat.le_add_right ..) bound,?_⟩
    have runs : Runs f t ids proc facts rate basis (fun i => net (out i)) := by
      intro i m
      rw [← correct i m]
      exact ⟨out i,run i m,perf i m,rfl⟩
    exact ((exact_pool ..).mp ((feasible _ _ _ _ _ _ _ _ _ _ _ _ posted h).mp runs)).2
  · rintro ⟨correct,le,eq⟩
    exact ⟨correct,by omega⟩

/-- Соответствие данных об убытках и санкциях входу зарегистрированной
модели § 22. При неустойке применяется отдельная реконструкция. -/
def Grounded :=
  (e.penalty = none → b.sanction = 0 ∧ b.above = excessLoss b.interest b.delay) ∧
  (e.penalty ≠ none → b.interest = 0)

theorem registered (h : Ready f p e t rates s cap b archive) (g : Grounded e b)
    (r : Nat) (out : Award K P) (ok : assess f p (reserve e r) rates t = .ok out) :
    RedressCharge.External f p (reserve e r) t s out (.includingPrincipal cap)
      (sum paid archive - out.satisfied) b.above archive := by
  rw [h.route] at ok
  obtain ⟨xs,u,v⟩ := booked _ _ _ _ _ _ _ _ _ _ _ _ _ ok
  have rows : OwnCopies.Copy (raw e s.initial t) xs := copy e _ _ xs v.rows
  have bal : u + out.satisfied = sum paid archive := by
    rw [v.allocation,← OwnCopies.same_sum rows h.rows paid]
    apply ReturnCapacity.sum_eq
    intro x _
    simp [RedressPostings.included,paid]
  rw [show sum paid archive - out.satisfied = u by omega]
  obtain ⟨_,ei,en,ed,_⟩ := v.facts
  refine ⟨?_,?_,h.rows,v.credited.trans (OwnCopies.same_sum rows h.rows _),
    v.allocation.trans (OwnCopies.same_sum rows h.rows _),
    RedressCharge.charged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v g.1 g.2,v.duty⟩
  · rw [ei,en,ed]
    exact g.1
  · rw [ei]
    exact g.2

theorem joint [DecidableEq I] (d : distinct ids) (posted : f.principalPaid t = .ok past)
    (h : ∀ i ∈ ids, Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (g : ∀ i ∈ ids, Grounded (facts i) (basis i)) :
    fixed archive past ids basis ≤ cap ↔
      ∃ assign, fixed archive past ids basis + sum assign ids ≤ cap ∧
        ∀ i ∈ ids, ∃ out,
          let e' := reserve (facts i) (reserved ids basis assign i)
          assess f (proc i) e' (rate i) t = .ok out ∧
          out.performance = (basis i).performance ∧ net out = assign i ∧
          RedressCharge.External f (proc i) e' t s out (.includingPrincipal cap)
            (sum paid archive - out.satisfied) (basis i).above archive := by
  constructor
  · intro le
    obtain ⟨assign,run,bound⟩ := (fits _ _ _ _ _ _ _ _ _ _ _ d posted h).mpr le
    refine ⟨assign,bound,?_⟩
    intro i m
    obtain ⟨out,ok,perf,amount⟩ := run i m
    exact ⟨out,ok,perf,amount,registered _ _ _ _ _ _ _ _ _ (h i m) (g i m) _ _ ok⟩
  · rintro ⟨assign,bound,_⟩
    exact Nat.le_trans (Nat.le_add_right ..) bound

end Obligations.Audit.RedressInclusive
