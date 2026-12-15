import Audit.BookLodgeClaimsSplit
namespace Obligations.Audit.BookLodgeClaims
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open PersonalLiquidationConsistency (Sequence)
open BookEarlySale (Edit junior priced decideAward)


variable (paid : Bool) (x : Claim) (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat) (f : File) (p : Pair)
local notation "B" => amountsOf (net paid x)
local notation "J" => junior e cash
local notation "G" => joined paid x part objected intact yes seq e cash k f

variable (s : CaseStage) (r : Result)

theorem stable105 (ok : k ≤ 150) (h : G p s r) :
    (∀ q t u, G q t u → u.due = r.due) ↔ determined f B r := by
  have rule := combined105 paid x part objected intact yes seq e cash k f
  obtain ⟨a,c,d,run⟩ := (rule p ok s r).mp h
  have init := (compute_iff ..).mp run
  rw [← stable f p B r init]
  constructor
  · exact fun all q u ctx => all q s u ((rule q ok s u).mpr ⟨a,c,d,(compute_iff ..).mpr ctx⟩)
  exact fun all q t u ctx => all q u ((compute_iff ..).mp ((rule q ok t u).mp ctx).2.2.2)

theorem invariant105 (ok : k ≤ 150) (h : G p s r)
    (i : Nat) (hi : i ≤ 150) (q : Pair) (t : CaseStage) (u : Result)
    (other : joined paid x part objected intact yes seq e cash i f q t u) :
    r.phase = u.phase ∧ r.incomeTo = u.incomeTo ∧ r.due.total = u.due.total ∧
    (r.due = B ↔ r.phase = .returned) ∧
    (r.due.total = 0 ↔ f.principal = (B).total ∧ r.phase ≠ .returned) := by
  have init := (compute_iff ..).mp ((combined105 _ _ _ _ _ _ _ _ _ _ _ _ ok _ _).mp h).2.2.2
  have next := (compute_iff ..).mp ((combined105 _ _ _ _ _ _ _ _ _ _ _ _ hi _ _).mp other).2.2.2
  obtain ⟨a,c,d⟩ := sameTotal _ _ _ _ init _ _ next
  exact ⟨a,c,d,actualReturn _ _ _ _ init⟩

theorem designated105 (ok : k ≤ 150) (side : Side) (form : Form) (t : Time)
    (timely : t = .before ∨ t = .during ∨ t = .prompt) :
    let q := {p with notice := Notice.sent form side (some true) t}
    (∃ a u, G q a u ∧ ∀ v w, G q v w → v = a ∧ w = u) ↔
      priced e ∧ J < 1000 ∧ allowed paid x ∧
      endDate.day < f.lodged ∧ 0 < f.principal ∧ (∃ phase, good f phase) ∧
      f.principal ≤ (match side with | .first => (B).first | .second => (B).second) := by
  dsimp only
  rw [unique105 _ _ _ _ _ _ _ _ _ _ _ _ ok,admissible,← possible_iff,
    specified p B f.principal side form t timely]
  cases side <;> rfl

def exampleClaim : Claim := ⟨300,50,100,250,10⟩
def sampleFile (n : Nat) (xs : Rows) : File :=
  ⟨.notary,.legal ⟨true,false,false,false,false,true⟩,8,n,xs,10,2⟩

def sampleDue (pair : Pair) (n : Nat) (xs : Rows) :=
  (compute (sampleFile n xs) pair (amountsOf (net true exampleClaim))).map Result.due

theorem examples :
    sampleDue firstFree 145 [] = some ⟨5,140⟩ ∧
    sampleDue secondFree 145 [] = some ⟨145,0⟩ ∧
    sampleDue (binary 7 7 false false) 145 [] = some ⟨75,70⟩ ∧
    sampleDue (binary 7 7 false false) 144 [] = none ∧
    sampleDue firstFree 145 [(9,.debtorAsks)] = some ⟨5,140⟩ ∧
    sampleDue firstFree 145 [(9,.debtorAsks),(10,.refundDebtor)] = some ⟨150,140⟩ ∧
    sampleDue secondFree 290 [(9,.creditorAsks),(10,.payCreditor)] = some ⟨0,0⟩ := by
  decide

end Obligations.Audit.BookLodgeClaims
