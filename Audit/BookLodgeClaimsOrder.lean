import Audit.BookSellerComplete
import Audit.BookLodgeTraceConsequences
import Audit.BookImputeTie
namespace Obligations.Audit.BookLodgeClaims
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def amountsOf (r : Recovery Unit) : Amounts := ⟨r.returnDue,r.lossDue⟩

def post (p : Pair) (b : Amounts) (n : Nat) : Option Amounts := do
  let o ← (choose p).toOption
  let v ← (o.allocate b n).toOption
  return v.val

def fitsOrder (b : Amounts) (n : Nat) : Order → Prop
  | .only .first => n ≤ b.first
  | .only .second => n ≤ b.second
  | .firstThen _ => n ≤ b.total
  | .proportional => n ≤ b.total ∧ b.total ∣ n*b.first ∧ b.total ∣ n*b.second

variable (p : Pair) (b : Amounts) (n : Nat)

theorem post_iff (y : Amounts) :
    post p b n = some y ↔ ∃ o, choose p = .ok o ∧ o.Allows b n y := by
  constructor
  · unfold post
    cases choose p with
    | error => simp [Except.toOption]
    | ok o =>
      cases h : o.allocate b n with
      | error => simp [Except.toOption,h]
      | ok v =>
        intro hy
        have e : v.val = y := by simpa [Except.toOption,h] using hy
        exact ⟨o,rfl,e ▸ v.property⟩
  rintro ⟨o,h,a⟩
  simp [post,h,Except.toOption,o.allocate_complete b n y a]

theorem exactOrder (o : Order) :
    (∃ y, o.Allows b n y) ↔ fitsOrder b n o := by
  cases o with
  | only side =>
    cases side
    · constructor
      · rintro ⟨y,h⟩
        simp only [Order.Allows,Amounts.total,fitsOrder] at *
        omega
      exact fun h => ⟨⟨n,0⟩,h,Nat.zero_le _,rfl,rfl⟩
    constructor
    · rintro ⟨y,h⟩
      simp only [Order.Allows,Amounts.total,fitsOrder] at *
      omega
    exact fun h => ⟨⟨0,n⟩,Nat.zero_le _,h,Nat.zero_add _,rfl⟩
  | firstThen side =>
    constructor
    · rintro ⟨y,h⟩
      simp only [Order.Allows,fitsOrder,Amounts.total,and_true] at *
      omega
    intro h
    cases side
    · refine ⟨⟨min n b.first,n-b.first⟩,?_⟩
      simp only [Order.Allows,fitsOrder,Amounts.total,and_true] at *
      omega
    refine ⟨⟨n-b.second,min n b.second⟩,?_⟩
    simp only [Order.Allows,fitsOrder,Amounts.total,and_true] at *
    omega
  | proportional =>
    constructor
    · rintro ⟨y,h⟩
      have cap : n ≤ b.total := by
        have e := h.2.2.1
        rw [← e]
        exact Nat.add_le_add h.1 h.2.1
      have a := (tied b y n).mpr (by rw [Nat.min_eq_left cap]; exact h)
      rw [run,funded] at a
      have scale : scaled b.total n [b.first,b.second] [y.first,y.second] := by
        have x := a.1
        change scaled b.total (min n b.total) _ _ at x
        rwa [Nat.min_eq_left cap] at x
      have f := ((exact_shares [b.first,b.second] _ _ _ cap (Nat.le_refl b.total)).mp scale).1
      exact ⟨cap,f _ (by simp),f _ (by simp)⟩
    rintro ⟨cap,h,j⟩
    obtain ⟨v,_⟩ := proportionalAllocation_exists b n cap h j
    exact ⟨_,v.property⟩

def possible := ∃ o, choose p = .ok o ∧ fitsOrder b n o

theorem possible_iff : (∃ y, post p b n = some y) ↔ possible p b n := by
  simp only [post_iff,possible,← exactOrder]
  constructor
  · rintro ⟨y,o,h,a⟩
    exact ⟨o,h,y,a⟩
  rintro ⟨o,h,y,a⟩
  exact ⟨y,o,h,a⟩

theorem specified (s : Side) (f : Form) (t : Time) (timely : t = .before ∨ t = .during ∨ t = .prompt) :
    (∃ y, post {p with notice := .sent f s (some true) t} b n = some y) ↔
      n ≤ (match s with | .first => b.first | .second => b.second) := by
  rw [possible_iff]
  cases s <;> simp [possible,priority p _ f t timely,fitsOrder]

theorem unsecuredPrice (free : intent p.notice = .ok none) (usual : p.special = .usual)
    (a : p.secured .first = some false) (c : p.secured .second = some true) (y : Amounts) :
    post p b n = some y ↔ n ≤ b.total ∧ y = ⟨min n b.first,n-b.first⟩ := by
  rw [post_iff]
  simp [unsecured p free usual a c,Amounts.total]
  simp only [Order.Allows,Amounts.total]
  cases y
  simp only [Amounts.mk.injEq]
  omega

end Obligations.Audit.BookLodgeClaims
