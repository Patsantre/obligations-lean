import Audit.BookClaimSeries
namespace Obligations.Audit.BookClaimPriority
open BookClaimDivision BookClaimJournal BookClaimPortions PaymentAllocation
open BookUnified (ledger105)
open BookSameData (bill)
open BookEditionsTests (points)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable (b : Amounts) (rs : List Row) (xs : List Line)
def priority (rs : List Row) (k : Order) := ∀ r ∈ rs, BookImpute.choose r.facts = .ok k

theorem available (k : Order) (same : priority rs k) (plain : k ≠ .proportional) :
    ∃ ls, follows b rs ls := by
  induction rs generalizing b with
  | nil => exact ⟨[],trivial⟩
  | cons r rs ih =>
    have ok : PaymentConsistency.History.feasible
        ⟨b,min r.money.amount (PaymentDischargeConsistency.room k b),k⟩ := by
      cases k with
      | proportional => contradiction
      | only i =>
        cases i <;> simp [PaymentConsistency.History.feasible,
          PaymentDischargeConsistency.room,Amounts.total] <;> omega
      | firstThen i =>
        exact ⟨Nat.min_le_right ..,trivial⟩
    obtain ⟨d,h,_⟩ := PaymentDischargeConsistency.credit_exists _ _ _ ok
    have valid := (posting b r k (same _ (List.mem_cons_self ..)) d h).1
    obtain ⟨tail,v⟩ := ih (after b ⟨d.shares,d.unapplied⟩)
      (fun x m => same x (List.mem_cons_of_mem _ m))
    exact ⟨⟨d.shares,d.unapplied⟩::tail,valid,v⟩

theorem behind (h : follows b rs xs) (same : priority rs (.firstThen .second)) :
    (final b xs).first = b.first - (incoming rs - b.second) ∧
    (final b xs).second = b.second - incoming rs := by
  induction rs generalizing b xs with
  | nil => cases xs <;> simp [follows,final,incoming] at *
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨k,choice,allows,_⟩,tail⟩ := h
      have eq : k = .firstThen .second := Except.ok.inj
        (choice.symm.trans (same r (List.mem_cons_self ..)))
      subst k
      obtain ⟨a,c,used,second⟩ := allows
      have u : x.share.first + x.share.second = min r.money.amount (b.first+b.second) := used
      have z : x.share.second = min (min r.money.amount (b.first+b.second)) b.second := second
      have v := ih _ _ tail (fun y m => same y (List.mem_cons_of_mem _ m))
      have small : x.share.second = min r.money.amount b.second := by
        rw [z,Nat.min_assoc,Nat.min_eq_right (by omega : b.second ≤ b.first+b.second)]
      have eqFirst : b.first - x.share.first = b.first - (r.money.amount - b.second) := by
        rw [small] at u
        clear z a c used second v
        by_cases le : r.money.amount ≤ b.second
        · rw [Nat.min_eq_left le,Nat.min_eq_left (by omega : r.money.amount ≤ b.first+b.second)] at u
          omega
        rw [Nat.min_eq_right (by omega : b.second ≤ r.money.amount)] at u
        omega
      have eqSecond : b.second - x.share.second = b.second - r.money.amount := by
        rw [small]
        omega
      rw [final,incoming,v.1,v.2]
      simp only [after,eqFirst,eqSecond,Nat.sub_sub]
      have diff : r.money.amount - b.second + (incoming rs - (b.second - r.money.amount)) =
          r.money.amount + incoming rs - b.second := by
        by_cases t : r.money.amount ≤ b.second <;> omega
      rw [diff]
      exact ⟨rfl,trivial⟩

theorem named (h : follows b rs xs) (same : priority rs (.only .first)) :
    (final b xs).first = b.first - incoming rs ∧ (final b xs).second = b.second := by
  induction rs generalizing b xs with
  | nil => cases xs <;> simp [follows,final,incoming] at *
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨k,choice,allows,_⟩,tail⟩ := h
      have eq : k = .only .first := Except.ok.inj
        (choice.symm.trans (same r (List.mem_cons_self ..)))
      subst k
      have u : x.share.first + x.share.second = min r.money.amount b.first := allows.2.2.1
      have z : x.share.second = 0 := allows.2.2.2
      have v := ih _ _ tail (fun y m => same y (List.mem_cons_of_mem _ m))
      rw [final,incoming,v.1,v.2]
      simp only [after]
      omega

def unmarked (p : BookImpute.Pair) :=
  BookImpute.intent p.notice = .ok none ∧ p.special = .usual ∧
  p.secured .first = some true ∧ p.secured .second = some false

theorem default_order (h : ∀ r ∈ rs, unmarked r.facts) :
    priority rs (.firstThen .second) := by
  intro r m
  obtain ⟨n,u,a,b⟩ := h r m
  rw [BookImpute.ranked r.facts n u]
  simp [BookImpute.ordinary,a,b]

def sourceAmount (d : Case) := (BookClaimOpening.source d.other).principal

variable (d : Case) (answer : Bool)
def gives := ∃ ls, BookClaimSeries.joint bill [] points d ls answer

theorem default105 (ok : accepted d) (usual : ∀ r ∈ d.rows, unmarked r.facts) :
    gives d answer ↔ (ledger105.balance + (sourceAmount d) ≤ incoming d.rows ↔ answer = true) := by
  have h := default_order _ usual
  have eq (ls : List Line) (t : follows (opening d) d.rows ls) :
      (final (opening d) ls).first = 0 ↔ ledger105.balance + (sourceAmount d) ≤ incoming d.rows := by
    rw [(behind _ _ _ t h).1]
    change 290 - (incoming d.rows - sourceAmount d) = 0 ↔ 290 + sourceAmount d ≤ incoming d.rows
    omega
  constructor
  · rintro ⟨ls,w⟩
    obtain ⟨_,run,ans⟩ := (BookClaimSeries.joint105 ..).mp w
    exact (eq ls ((solves ..).mp run).2).symm.trans ans
  intro a
  obtain ⟨ls,t⟩ := available (opening d) _ _ h (by decide)
  exact ⟨ls,(BookClaimSeries.joint105 ..).mpr ⟨BookAcrossPayments.bg,
    (solves ..).mpr ⟨ok,t⟩,(eq ls t).trans a⟩⟩

theorem directed105 (ok : accepted d) (same : priority d.rows (.only .first)) :
    gives d answer ↔ (ledger105.balance ≤ incoming d.rows ↔ answer = true) := by
  have eq (ls : List Line) (t : follows (opening d) d.rows ls) :
      (final (opening d) ls).first = 0 ↔ ledger105.balance ≤ incoming d.rows := by
    rw [(named _ _ _ t same).1]
    exact Nat.sub_eq_zero_iff_le
  constructor
  · rintro ⟨ls,w⟩
    obtain ⟨_,run,ans⟩ := (BookClaimSeries.joint105 ..).mp w
    exact (eq ls ((solves ..).mp run).2).symm.trans ans
  intro a
  obtain ⟨ls,t⟩ := available (opening d) _ _ same (by decide)
  exact ⟨ls,(BookClaimSeries.joint105 ..).mpr ⟨BookAcrossPayments.bg,
    (solves ..).mpr ⟨ok,t⟩,(eq ls t).trans a⟩⟩

theorem overstatement (ok : accepted d) (usual : ∀ r ∈ d.rows, unmarked r.facts) :
    (ledger105.balance ≤ incoming d.rows ∧ gives d false) ↔
    (ledger105.balance ≤ incoming d.rows ∧ incoming d.rows < ledger105.balance + sourceAmount d) := by
  rw [default105 d _ ok usual]
  simp [Nat.not_le]

end Obligations.Audit.BookClaimPriority
