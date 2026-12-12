import Audit.RedressShared

namespace Obligations.Audit.RedressPool
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressPostings RedressCharge
open ReturnCapacity (sum sum_eq sum_le)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def paid (x : Row K P) := if x.2.discharges = some true then x.2.amount else 0
def net (a : Award K P) := a.grossLiability - a.satisfied
def want (e : Evidence K P) (a : Award K P) (above : Nat) :=
  max a.interest (if e.penalty.isSome then above else a.sameDelayLoss) +
    (a.otherLoss + a.penalty) - a.satisfied

theorem local_amount {f : File K P} {p : Proceedings K P} {e : Evidence K P}
    {t : Moment} {s : State K P} {a : Award K P} {cap spent above : Nat}
    {xs : List (Row K P)} (h : External f p e t s a (.additional cap) spent above xs)
    (fault : e.conduct = .absenceOfIntentProved) :
    net a = min (want e a above) (cap - sum paid xs - e.reservedForOthers.getD 0) := by
  have bal : spent + a.satisfied = sum paid xs := by
    rw [h.allocation]
    apply sum_eq
    intro x _
    simp [included,paid]
  have ok := h.witness.1.1
  let full := max a.interest (if e.penalty.isSome then above else a.sameDelayLoss) +
    (a.otherLoss+a.penalty)
  let bounded := min full (cap - (spent + e.reservedForOthers.getD 0))
  change (match e.conduct with
    | .absenceOfIntentProved => a.grossLiability = bounded
    | .intentional | .absenceNotProvedInCourt => a.grossLiability = full
    | .unresolved => a.grossLiability = bounded ∨ a.grossLiability = full) at ok
  rw [fault] at ok
  change a.grossLiability = bounded at ok
  change a.grossLiability - a.satisfied = min (full - a.satisfied) _
  rw [ok]
  dsimp only [bounded]
  omega

theorem same_paid {f : File K P} {p q : Proceedings K P} {e d : Evidence K P}
    {t : Moment} {s : State K P} {a b : Award K P} {cap u v i j : Nat}
    {xs ys : List (Row K P)} (x : External f p e t s a (.additional cap) u i xs)
    (y : External f q d t s b (.additional cap) v j ys)
    (same : ∀ r, r ∈ raw e s.initial t ↔ r ∈ raw d s.initial t) :
    sum paid xs = sum paid ys := by
  exact OwnCopies.same_sum x.rows ⟨y.rows.1,fun r => (y.rows.2 r).trans (same r).symm⟩ paid

/- Реконструкция для закрытого перечня требований под одним лимитом.
Выплаченные суммы уже вычтены. Резерв по каждому требованию равен
сумме остатков, одновременно отведённых всем остальным. -/
variable {I : Type} (ids : List I) (free : Nat) (claim award : I → Nat)
def Agreed := ∀ i ∈ ids, award i = min (claim i) (free - (sum award ids - award i))

theorem atom (i : I) (xs : List I) (u : I → Nat) (mem : i ∈ xs) : u i ≤ sum u xs := by
      induction xs with
      | nil => cases mem
      | cons x xs ih =>
        rw [sum]
        rcases List.mem_cons.mp mem with rfl | m
        · omega
        have q := ih m
        omega

theorem exact_pool : Agreed ids free claim award ↔
    (∀ i ∈ ids, award i ≤ claim i) ∧ sum award ids = min (sum claim ids) free := by
  constructor
  · intro h
    have le (i) (m : i ∈ ids) : award i ≤ claim i := by
      have q := h i m
      omega
    refine ⟨le,?_⟩
    have smaller := sum_le ids award claim le
    have fit : sum award ids ≤ free := by
      by_cases over : free < sum award ids
      · have z := CapitalReview.zeros ids award (by
          intro i m
          have q := h i m
          omega)
        omega
      omega
    by_cases slack : sum award ids < free
    · have eq := sum_eq ids award claim (by
        intro i m
        have q := h i m
        have l := atom i ids award m
        have b : award i < free - (sum award ids - award i) := by omega
        by_cases small : claim i ≤ free - (sum award ids - award i)
        · rwa [Nat.min_eq_left small] at q
        rw [Nat.min_eq_right (Nat.le_of_not_ge small)] at q
        omega)
      omega
    omega
  · rintro ⟨le,eq⟩ i m
    have l := le i m
    have a := atom i ids award m
    have sub := ReturnCapacity.sub ids claim award le
    have gap := atom i ids (fun k => claim k - award k) m
    by_cases cap : free ≤ sum claim ids
    · rw [Nat.min_eq_right cap] at eq
      have e : free - (sum award ids - award i) = award i := by omega
      rw [e,Nat.min_eq_right l]
    · rw [Nat.min_eq_left (Nat.le_of_not_ge cap)] at eq
      have diff : claim i - award i + sum award ids ≤ sum claim ids :=
        Nat.le_trans (Nat.add_le_add_right gap _) (Nat.le_of_eq sub)
      have e : claim i = award i := by omega
      rw [e,Nat.min_eq_left (by omega)]

theorem exists_plan [DecidableEq I] (d : ReturnCapacity.distinct ids) :
    ∃ assign, Agreed ids free claim assign := by
  let n := min (sum claim ids) free
  obtain ⟨e,le,_⟩ := ReturnCapacity.fill_ok claim ids n d (Nat.min_le_left ..)
  exact ⟨_,(exact_pool ..).mpr ⟨fun i _ => le i,e⟩⟩

theorem simultaneous (f : File K P) (s : State K P) (t : Moment) (cap : Nat)
    (p : I → Proceedings K P) (e : I → Evidence K P) (a : I → Award K P)
    (u x : I → Nat) (xs : I → List (Row K P)) (archive : List (Row K P))
    (ok : ∀ i ∈ ids, External f (p i) (e i) t s (a i) (.additional cap) (u i) (x i) (xs i))
    (terms : ∀ i ∈ ids, (e i).conduct = .absenceOfIntentProved)
    (same : ∀ i ∈ ids, OwnCopies.Copy (raw (e i) s.initial t) archive)
    (res : ∀ i ∈ ids, (e i).reservedForOthers = some (sum (fun j => net (a j)) ids - net (a i))) :
    sum (fun i => net (a i)) ids = min (sum (fun i => want (e i) (a i) (x i)) ids)
      (cap - sum paid archive) := by
  have h : Agreed ids (cap - sum paid archive) (fun i => want (e i) (a i) (x i))
      (fun i => net (a i)) := by
    intro i m
    have q := local_amount (ok i m) (terms i m)
    rw [OwnCopies.same_sum (ok i m).rows (same i m) paid,res i m] at q
    exact q
  exact ((exact_pool ..).mp h).2

/-- Проверка самого резерва. Общность архива и применимость лимита
устанавливаются отдельно. Отсутствие сведений нельзя заменить нулём. -/
def checkReserves (reserve : I → Option Nat) : Bool :=
  let total := sum award ids
  ids.all fun i => decide (reserve i = some (total - award i))

theorem checkReserves_ok (reserve : I → Option Nat) :
    checkReserves ids award reserve = true ↔
      ∀ i ∈ ids, reserve i = some (sum award ids - award i) := by
  simp [checkReserves,List.all_eq_true]

theorem realizable [DecidableEq I] (d : ReturnCapacity.distinct ids) :
    ∃ reserve : I → Option Nat,
      let result := fun i => min (claim i) (free - (reserve i).getD 0)
      checkReserves ids result reserve = true ∧
        sum result ids = min (sum claim ids) free := by
  obtain ⟨a,h⟩ := exists_plan ids free claim d
  let r := fun i => some (sum a ids - a i)
  let c := fun i => min (claim i) (free - (r i).getD 0)
  have eq : ∀ i ∈ ids, a i = c i := h
  have total := sum_eq ids a c eq
  refine ⟨r,(checkReserves_ok ids c r).mpr ?_,total.symm.trans ((exact_pool ..).mp h).2⟩
  intro i m
  change some (sum a ids - a i) = some (sum c ids - c i)
  rw [← total,← eq i m]

end Obligations.Audit.RedressPool
