import Audit.LossRegistry
import Audit.LossBalanceTests

namespace Obligations.Audit.LossRegistryTests
open Consistency Composition LocalVariants LossBalances LossRegistry Repeated
open IndependentGuarantee.BeneficiaryLiability SettlementPaths
open LossBalanceTests (caseAt book)

def day : Surety.Moment := ⟨6,0⟩
def key (r : Payee) : Key := (r,day,.closing)

def apps (n : Payee → Nat) (r : Payee) : LossRegistry.App :=
  ⟨⟨.termination,1⟩,PUnit.unit,fun _ => True,
    fun a => pay (n r) ⟨(),day,a.knownThrough,()⟩ 0,
    fun x k => if k = key r then some (some (x (.debt .first))) else none⟩

variable (n : Payee → Nat)

theorem ready : Ready (apps n) (caseAt none) := by
  intro r
  constructor
  · intro _
    refine ⟨⟨rfl,Nat.le_trans (Nat.min_le_left 0 (n r)) (Nat.zero_le _),Nat.min_le_right 0 (n r)⟩,?_⟩
    intro x y _ _ eq
    change x = y at eq
    rw [eq]
  · intro _ x _ k v hit
    by_cases h : k = key r
    · subst k
      rfl
    · simp [apps,h] at hit

theorem valid : (combined [] book (apps n)).admissible (caseAt none) :=
  ⟨LossBalanceTests.ok,ready n⟩

theorem posted (r : Payee) (x : Shares) :
    accepts (apps n r) (caseAt none) (value book (caseAt none) x) ↔
      portion x r = some (n r) := by
  have w := SettlementPaths.final (n r) 0 ⟨(),day,⟨9,0⟩,()⟩ rfl
  have read : value book (caseAt none) x (key r) = portion x r := by
    have eq (z : Nat) : z - min 0 z = z := by omega
    cases r <;> exact congrArg some (eq _)
  constructor
  · intro h
    obtain ⟨y,v,e⟩ := h trivial
    have eq := rigid _ _ (ready n) (fun _ _ => rfl) r trivial y _ v w
    rw [eq] at e
    rw [← read]
    exact e (key r) _ (by simp [apps,settled])
  · intro h _
    refine ⟨_,w,?_⟩
    intro k z hit
    by_cases eq : k = key r
    · subst k
      rw [read,h]
      simpa [apps,settled] using hit
    · simp [apps,eq] at hit

def demand (_ : Payee) := 3

theorem pairs : Pairwise (LossRegistry.possible book (apps demand) (caseAt none)) := by
  have ab := (LossBalances.exact [] book _ LossBalanceTests.ok _).mp LossBalanceTests.three.1
  have ac := (LossBalances.exact [] book _ LossBalanceTests.ok _).mp LossBalanceTests.three.2.1
  have bc := (LossBalances.exact [] book _ LossBalanceTests.ok _).mp LossBalanceTests.three.2.2.1
  intro i j
  simp only [LossRegistry.possible,posted]
  cases i <;> cases j <;> first
    | exact ⟨_,⟨ab,rfl⟩,ab,rfl⟩
    | exact ⟨_,⟨ac,rfl⟩,ac,rfl⟩
    | exact ⟨_,⟨bc,rfl⟩,bc,rfl⟩

theorem impossible :
    ¬ ∃ o, Witness (combined [] book (apps demand)) (caseAt none) o := by
  intro w
  have test := (triples [] book _ _ (valid demand)
    (rigid _ _ (ready demand) (fun _ _ => rfl))).mp w
  obtain ⟨⟨b,p,s⟩,⟨ok,l⟩,⟨_,m⟩,_,r⟩ := test .bank .principal .surety
  have eb : b = 3 := Option.some.inj ((posted ..).mp l)
  have ep : p = 3 := Option.some.inj ((posted ..).mp m)
  have es : s = 3 := Option.some.inj ((posted ..).mp r)
  have sum : b+p+s = 6 := ok.1.1
  omega

def corrected : Payee → Nat
  | .surety => 0
  | _ => 3

theorem joint : ∃ o, Witness (combined [] book (apps corrected)) (caseAt none) o := by
  apply (criterion [] book _ _ (valid corrected)).mpr
  refine ⟨⟨3,3,0⟩,(LossBalances.exact [] book _ LossBalanceTests.ok _).mp
    LossBalanceTests.three.1,?_⟩
  intro i
  apply (posted ..).mpr
  cases i <;> rfl

def roster : List Payee := [.bank,.principal,.surety]

instance active (r : Payee) : Decidable ((apps n r).applies (caseAt none)) :=
  isTrue trivial

def seed (r : Payee) : RegistrySearch.Evidence (apps n r) (caseAt none) :=
  fun _ _ => ⟨_,SettlementPaths.final (n r) 0 ⟨(),day,⟨9,0⟩,()⟩ rfl⟩

def compute := solutions book (apps n) (caseAt none) roster (roster.map key) (seed n)

theorem covered : Supported (apps n) (caseAt none) (roster.map key) (seed n) := by
  intro i p mem b k v hit
  change p ∈ [fun _ : Bool => (apps n i).encode (settled (n i) 0)] at mem
  simp at mem
  subst p
  by_cases eq : k = key i
  · subst k
    exact List.mem_map.mpr ⟨i,by cases i <;> decide,rfl⟩
  · simp [apps,eq] at hit

theorem computed_iff (x : Shares) :
    x ∈ compute n ↔ ∃ ys right, Witness (combined [] book (apps n)) (caseAt none) ((x,ys),right) :=
  solutions_iff [] book _ _ _ _ _ (valid n) (by intro i; cases i <;> decide) (covered n) x

theorem results : compute demand = [] ∧ compute corrected = [⟨3,3,0⟩] := by decide

end Obligations.Audit.LossRegistryTests
