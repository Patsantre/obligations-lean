import Audit.BookLodgeScaleQuery
namespace Obligations.Audit.BookLodgeScale
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open BookLodgeClaims
open PersonalLiquidationConsistency (Sequence)
open BookEarlySale (Edit junior priced decideAward)

variable (paid : Bool) (x : Claim) (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat) (f : File) (p : Pair)
local notation "B" => amountsOf (net paid x)
local notation "J" => junior e cash
local notation "G" => solution paid x part objected intact yes seq e cash k f
local notation "I" => inspect paid x e cash k f

def message (p : Pair) (s : Side) (seen : Option Bool) :=
  {p with notice := .sent .written s seen .during}

def enumerate (p : Pair) (s : Side) : Nat → List Scenario
  | 0 => []
  | n+1 => (n,message p s (some false)) :: (n,message p s (some true)) :: enumerate p s n

def variants (p : Pair) (s : Side) := enumerate p s 151

theorem member (s : Side) (w : Scenario) :
    w ∈ variants p s ↔ w.1 ≤ 150 ∧ ∃ seen, w.2 = message p s (some seen) := by
  rcases w with ⟨i,q⟩
  have aux (n : Nat) :
      (i,q) ∈ enumerate p s n ↔ i < n ∧ ∃ seen, q = message p s (some seen) := by
    induction n with
    | zero => simp [enumerate,Nat.not_lt_zero]
    | succ n ih =>
      rw [enumerate,List.mem_cons,List.mem_cons,ih,Prod.mk.injEq,Prod.mk.injEq]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h,a⟩)
        · exact ⟨by omega,false,rfl⟩
        · exact ⟨by omega,true,rfl⟩
        exact ⟨by omega,a⟩
      rintro ⟨h,seen,rfl⟩
      by_cases eq : i = n
      · cases seen
        · exact .inl ⟨eq,rfl⟩
        exact .inr (.inl ⟨eq,rfl⟩)
      exact .inr (.inr ⟨by omega,seen,rfl⟩)
  rw [variants,aux]
  exact and_congr (by dsimp; omega) Iff.rfl

theorem unknownReceipt (side : Side) :
    ¬ ∃ m s r, G (message p side none) m s r := by
  rintro ⟨m,s,r,g⟩
  obtain ⟨_,_,_,_,_,_,o,h,_⟩ := (feasible105 paid x part objected intact yes seq e cash k f
    (message p side none) m).mp ⟨s,r,g⟩
  change Except.error Gap.receipt = Except.ok o at h
  contradiction

theorem receipt105 (side : Side) (t : Target) :
    let q := query paid x e cash f t (variants p side)
    let answer := fun i seen => attainable paid x part objected intact yes seq e cash f t
      (i,message p side (some seen))
    (q.1 = true ↔ ∃ i, i ≤ 150 ∧ ∃ seen, answer i seen) ∧
    (q.2 = true ↔ ∀ i, i ≤ 150 → ∀ seen, answer i seen) := by
  dsimp only
  obtain ⟨a,b⟩ := query105 paid x part objected intact yes seq e cash f t (variants p side)
  rw [a,b]
  have ne : variants p side ≠ [] := by
    have mem := (member p side (0,message p side (some true))).mpr ⟨Nat.zero_le _,true,rfl⟩
    intro empty
    rw [empty] at mem
    contradiction
  constructor
  · constructor
    · rintro ⟨⟨i,q⟩,mem,g⟩
      obtain ⟨h,seen,eq⟩ := (member ..).mp mem
      change q = _ at eq
      subst q
      exact ⟨i,h,seen,g⟩
    rintro ⟨i,h,seen,g⟩
    exact ⟨(i,message p side (some seen)),(member ..).mpr ⟨h,seen,rfl⟩,g⟩
  constructor
  · exact fun h i le seen => h.2 (i,message p side (some seen)) ((member ..).mpr ⟨le,seen,rfl⟩)
  intro h
  refine ⟨ne,?_⟩
  rintro ⟨i,q⟩ mem
  obtain ⟨le,seen,eq⟩ := (member ..).mp mem
  change q = _ at eq
  subst q
  exact h i le seen

open BookEarlySale (decrease)
def equal := binary 7 7 false false
def demo (xs : Rows) (a : Amounts) (d : Nat) (pos : 0 < d) :=
  query true exampleClaim decrease 551 (sampleFile 144 xs) ⟨.revise,a,d,pos⟩
    [(0,message equal .first (some false)),(0,message equal .first (some true))]

theorem examples :
    inspect true exampleClaim decrease 551 0 (sampleFile 144 []) equal = .ok 29 ∧
    inspect true exampleClaim decrease 551 0 (sampleFile 144 []) (message equal .first none) =
      .error (.missing .receipt) ∧
    demo [] ⟨2190,2044⟩ 29 (by decide) = (true,false) ∧
    demo [] ⟨6,140⟩ 1 (by decide) = (true,false) ∧
    demo [(9,.debtorAsks),(10,.refundDebtor)] ⟨150,140⟩ 1 (by decide) = (true,true) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookLodgeScale
