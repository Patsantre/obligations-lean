import Audit.LossRegistry

namespace Obligations.Audit.LossPayments
open Consistency Composition LocalVariants LossBalances LossRegistry BalanceHistory
open IndependentGuarantee.BeneficiaryLiability VariantEnumeration SettlementPaths
open Surety (Moment)

def part (r : Payee) (x : Shares) := (portion x r).getD 0

/-- Размер известен, если равен во всех допустимых распределениях.
Установление одной доли не требует установления двух остальных. -/
def known (h : Facts) (r : Payee) : Option Nat :=
  match distributions h with
  | [] => none
  | x :: rest => if rest.all (fun y => decide (part r y = part r x)) then some (part r x) else none

variable (old : List SettlementSeries.Receipt) (xs : File Payee) (a : Assessment Facts Unit)

theorem known_iff (ok : GuaranteeLossConsistency.model.admissible a) (r : Payee) (n : Nat) :
    known a.history r = some n ↔
      ∀ x, GuaranteeLossConsistency.model.possible a x → part r x = n := by
  have eq (x) : GuaranteeLossConsistency.model.possible a x ↔ x ∈ distributions a.history :=
    ⟨fun h => (distributions_iff a ok x).mpr (GuaranteeLossConsistency.loss_witness a ok x h),
      fun h => ((distributions_iff a ok x).mp h).1⟩
  obtain ⟨x,w⟩ := GuaranteeLossConsistency.loss_realizable a ok
  have mem := (eq x).mp w.1
  simp only [eq]
  unfold known
  cases e : distributions a.history with
  | nil => rw [e] at mem; contradiction
  | cons y ys =>
    constructor
    · intro h
      simp only [List.all_eq_true,decide_eq_true_eq] at h
      split at h
      · rename_i all
        cases Option.some.inj h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | m
        · rfl
        · exact all z m
      · contradiction
    · intro all
      have hn := all y (.head _)
      have rest : ∀ z ∈ ys, part r z = part r y :=
        fun z hz => (all z (.tail _ hz)).trans hn.symm
      simp [List.all_eq_true,hn]
      exact fun z hz => (rest z hz).trans hn

abbrev Request := Payee × Moment

def apps (q : Request) : LossRegistry.App :=
  ⟨⟨.termination,1⟩,PUnit.unit,
    fun b => b.cut.before q.2 = false ∧ (known b.history q.1).isSome = true,
    fun b => pay ((known b.history q.1).getD 0) ⟨(),q.2,b.knownThrough,()⟩ (cash xs q.1 q.2),
    fun x k => if (k.1,k.2.1) = q then discharge (cash xs q.1 q.2) x k.2.2 else none⟩

theorem ready (clock : a.knownThrough.before a.cut = false) : Ready (apps xs) a := by
  intro q
  constructor
  · intro on
    have le := DatedObservations.le_trans on.1 clock
    let d := (known a.history q.1).getD 0
    let p := cash xs q.1 q.2
    refine ⟨⟨le,?_,Nat.min_le_right p d⟩,?_⟩
    · change min p d ≤ d + 0
      exact Nat.min_le_right ..
    · intro x y _ _ eq
      change x = y at eq
      rw [eq]
  · intro on x _ k v hit
    by_cases h : (k.1,k.2.1) = q
    · subst q
      exact on.1
    · simp [apps,h] at hit

theorem agrees (ok : (timeline old xs).admissible a) (x : Shares)
    (w : GuaranteeLossConsistency.model.possible a x) (q : Request) :
    accepts (apps xs q) a (value xs a x) := by
  rintro ⟨past,active⟩
  have le := DatedObservations.le_trans past ok.2.1
  let d := (known a.history q.1).getD 0
  let p := cash xs q.1 q.2
  have eq : portion x q.1 = some d := by
    have hit : known a.history q.1 = some d := by
      dsimp only [d]
      cases h : known a.history q.1 with
      | none => rw [h] at active; contradiction
      | some v => rfl
    have same := (known_iff a ok.1 q.1 d).mp hit x w
    rw [← same]
    cases q.1 <;> rfl
  refine ⟨settled d p,SettlementPaths.final d p ⟨(),q.2,a.knownThrough,()⟩ le,?_⟩
  rintro ⟨r,t,f⟩ v hit
  change (if (r,t) = q then discharge p (settled d p) f else none) = some v at hit
  split at hit
  · rename_i h
    subst q
    simp only [value,SharedBalances.rows,if_pos past,schedule,eq,SettlementSeries.ledger]
    cases f with
    | opening => contradiction
    | credited =>
      have e : some (p - (p - min p d)) = v := Option.some.inj hit
      rw [show p - (p - min p d) = min p d by omega] at e
      exact e
    | closing | excess => exact Option.some.inj hit
  · contradiction

abbrev linked := combined old xs (apps xs)

theorem sameDomain : (linked old xs).admissible a ↔ (timeline old xs).admissible a :=
  ⟨And.left,fun h => ⟨h,ready xs a h.2.1⟩⟩

theorem preserve (ok : (timeline old xs).admissible a) (x : Shares) (ys)
    (w : Witness (timeline old xs) a (x,ys)) :
    ∃ right, Witness (linked old xs) a ((x,ys),right) := by
  obtain ⟨locals,h⟩ := (RegistryModel.witness_iff (apps xs) (Ready (apps xs)) a
    (value xs a x)).mpr (agrees old xs a ok x w.1.1)
  have eq : ys = SharedBalances.rows xs portion x a := w.1.2.1
  subst ys
  exact ⟨(value xs a x,locals),(Composition.witness_iff ..).mpr ⟨w,h,fun _ => rfl⟩⟩

theorem joint : JointlyRealizable (linked old xs) := by
  intro b ok
  obtain ⟨⟨x,ys⟩,w⟩ := LossBalances.joint old xs b ok.1
  obtain ⟨right,h⟩ := preserve old xs b ok.1 x ys w
  exact ⟨_,h⟩

theorem gap (ok : (linked old xs).admissible a) :
    (linked old xs).gap a (.inl ()) ↔
      ∃ u v, Witness (linked old xs) a u ∧ Witness (linked old xs) a v ∧ u.1.1 ≠ v.1.1 := by
  change (timeline old xs).gap a () ↔ _
  rw [LossBalances.gap old xs a ok.1]
  constructor
  · rintro ⟨x,y,u,v,l,r,ne⟩
    obtain ⟨p,hp⟩ := preserve old xs a ok.1 x u l
    obtain ⟨q,hq⟩ := preserve old xs a ok.1 y v r
    exact ⟨_,_,hp,hq,ne⟩
  · rintro ⟨⟨⟨x,u⟩,p⟩,⟨⟨y,v⟩,q⟩,hp,hq,ne⟩
    exact ⟨x,y,u,v,((Composition.witness_iff ..).mp hp).1,
      ((Composition.witness_iff ..).mp hq).1,ne⟩

theorem examples :
    known ⟨⟨0,4,4⟩,6,none⟩ .bank = some 0 ∧
    known ⟨⟨0,4,4⟩,6,none⟩ .principal = none ∧
    known ⟨⟨4,4,4⟩,6,none⟩ .bank = none ∧
    known ⟨⟨4,4,4⟩,6,some ⟨3,3,0⟩⟩ .bank = some 3 ∧
    known ⟨⟨4,4,4⟩,12,none⟩ .surety = some 4 := by decide

end Obligations.Audit.LossPayments
