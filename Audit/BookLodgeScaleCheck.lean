import Audit.BookLodgeScaleJoint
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

inductive Problem where
  | excessCredit | sanctions | absent | seller | early | noAmount | basis | history | cut
  | missing (why : Gap)
  | exceedsTotal | exceedsDirection
  deriving DecidableEq

def sellerOK :=
  decide (x.overlap ≤ x.actual-x.usual ∧ x.overlap ≤ received paid ∧
    x.returned ≤ received paid ∧ x.compensated ≤ x.actual-x.usual-x.overlap)

def validate (f : File) : Except Problem Unit :=
  if f.lodged ≤ endDate.day then .error .early
  else if f.principal = 0 then .error .noAmount
  else if route .book2016 .money f.venue f.basis ≠ .ordinaryDeposit then .error .basis
  else if (trace f.lodged .held f.events).isNone then .error .history
  else if f.asOf < finishDay f.lodged f.events then .error .cut
  else .ok ()

private theorem reject {X : Type} (P : Prop) [Decidable P] (g : Problem)
    (v : Except Problem X) (a : X) :
    (if P then Except.error g else v) = .ok a ↔ ¬ P ∧ v = .ok a := by
  split <;> simp_all

theorem validFile : validate f = .ok () ↔ proper f := by
  have tr : (trace f.lodged .held f.events).isNone = false ↔
      ∃ s, trace f.lodged .held f.events = some s := by
    cases trace f.lodged .held f.events <;> simp
  have routeOK := BookLodgeTrace.route_iff .money f.venue f.basis
  simp only [true_or,true_and] at routeOK
  have aux : proper f ↔ endDate.day < f.lodged ∧ 0 < f.principal ∧ basisOK f.venue f.basis ∧
      (trace f.lodged .held f.events).isNone = false ∧ finishDay f.lodged f.events ≤ f.asOf := by
    rw [tr]
    constructor
    · rintro ⟨d,n,s,a,h,z⟩
      exact ⟨d,n,a,⟨s,h⟩,z⟩
    rintro ⟨d,n,a,⟨s,h⟩,z⟩
    exact ⟨d,n,s,a,h,z⟩
  rw [aux,← routeOK]
  unfold validate
  simp only [reject,Nat.not_le,Nat.not_lt,Decidable.not_not,Nat.pos_iff_ne_zero,
    Bool.not_eq_true,and_true]

def recommend (p : Pair) (b : Amounts) (n : Nat) : Except Problem Nat :=
  match choose p with
  | .error g => .error (.missing g)
  | .ok o =>
    if b.total < n then .error .exceedsTotal
    else if capacity b o < n then .error .exceedsDirection
    else .ok (factor b n o)

theorem recommendation (b : Amounts) (n d : Nat) :
    recommend p b n = .ok d ↔
      ∃ o, choose p = .ok o ∧ n ≤ capacity b o ∧ d = factor b n o := by
  unfold recommend
  cases h : choose p with
  | error => simp
  | ok o =>
    have le : capacity b o ≤ b.total := by
      cases o with
      | only side => cases side <;> simp [capacity,Amounts.total] <;> omega
      | _ => simp [capacity]
    simp [reject]
    constructor
    · rintro ⟨_,cap,eq⟩
      exact ⟨cap,eq.symm⟩
    rintro ⟨cap,eq⟩
    exact ⟨Nat.le_trans cap le,cap,eq.symm⟩

def inspect : Except Problem Nat :=
  if k > 150 then .error .excessCredit
  else if !BookEarlySale.checkPrice e then .error .sanctions
  else if 1000 ≤ J then .error .absent
  else if !sellerOK paid x then .error .seller
  else match validate f with
    | .error g => .error g
    | .ok _ => recommend p B f.principal

local notation "I" => inspect paid x e cash k f p

theorem success (d : Nat) :
    I = .ok d ↔ k ≤ 150 ∧ priced e ∧ J < 1000 ∧ allowed paid x ∧ proper f ∧
      ∃ o, choose p = .ok o ∧ f.principal ≤ capacity B o ∧ d = factor B f.principal o := by
  rw [← BookEarlySale.check_iff,← validFile,← recommendation]
  have ok : sellerOK paid x = true ↔ allowed paid x := by
    simp [sellerOK,allowed]
  rw [← ok]
  unfold inspect
  simp only [reject,Nat.not_lt,Nat.not_le,Bool.not_eq_true,Bool.not_eq_false]
  cases validate f <;> simp

end Obligations.Audit.BookLodgeScale
