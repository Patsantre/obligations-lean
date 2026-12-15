import Audit.BookClaimMixedPrecision
namespace Obligations.Audit.BookClaimMixedStable
open BookClaimMixed BookClaimMixedRun BookClaimMixedScale BookClaimScale
open BookClaimMixedLedger BookClaimDivision BookClaimJournal
open BookClaimCession (Letter original)
open BookPointLinks (Receipt paid bankFacts)
open BookClaimCessionLedger (personal)
open BookClaimPrecision (adjusted)
open BookClaimMixedJoint (result openingAt)
open BookClaimPortions (Case opening)
open BookClaimTwoJoint (actual beforeRows)
open BookClaimRecipients (Payee)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

theorem independent (buyer : String) (n : Letter) (b : Amounts) (rows : List Row)
    (k l a c z w : Nat) (m o : Book) (pk : 0 < k) (pl : 0 < l)
    (ak : a ≤ k*b.first) (cl : c ≤ l*b.first) (same : l*a = k*c) (equal : l*z = k*w)
    (h : audit buyer n (scale k b) a (rows.map (magnify k)) z m)
    (g : audit buyer n (scale l b) c (rows.map (magnify l)) w o) :
    expand l m = expand k o ∧
    BookClaimChannelScale.stretch l (last (scale k b) a z m) =
    BookClaimChannelScale.stretch k (last (scale l b) c w o) := by
  have u := refineAt l (scale k b) _ _ _ _ _ pl ak _ h
  have v := refineAt k (scale l b) _ _ _ _ _ pk cl _ g
  rw [compose,twice,same,equal,Nat.mul_comm l k] at u
  rw [compose,twice] at v
  have bound : k*c ≤ (scale (k*l) b).first := by
    change _ ≤ k*l*b.first
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ cl
  have e := BookClaimMixedRun.unique _ _ _ _ _ _ bound _ _ u v
  exact ⟨e,by rw [←lastAt,←lastAt,compose,compose,same,equal,e,Nat.mul_comm l k]⟩

theorem money (k : Nat) (rs : List Row) (xs : List Line) :
    paid original (portions (rs.map (magnify k)) (xs.map (enlarge k))) =
    k * paid original (portions rs xs) := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp [portions,paid]
  | cons r rs ih =>
    cases xs with
    | nil => simp [portions,paid]
    | cons x xs =>
      simp only [List.map,portions,paid,ih,Nat.mul_add]
      unfold original
      cases v : (r.money.recipient == BookUnified.ledger105.beneficiary) <;> simp [magnify,enlarge,scale,v]

def received (m : Book) := paid original (slips m.rs m.us m.xs m.ys)
theorem more (k : Nat) (m : Book) : received (expand k m) = k * received m := by
  simp only [received,expand,slips,plus,money,Nat.mul_add]

theorem personalAt (k : Nat) (m : Book) (y : BookPointBank.Result) (u : bankFacts y) :
    personal y k (slips m.rs m.us m.xs m.ys) ↔ (adjusted k).balance ≤ received m := by
  have eq : BookPointBank.recorded y = (fun q => q = BookPointLinks.demand (adjusted k)) := by
    funext q
    exact propext (and_iff_right u.1)
  rw [personal,eq]
  exact BookPointLinks.breach_iff ..

theorem raw (d : Case) (f : Payee) (k : Nat) :
    actual d f k = (d.rows.map (BookClaimRecipients.route f)).map (magnify k) := by
  simp only [actual,beforeRows,List.map_map]
  rfl

theorem stable (d : Case) (buyer : String) (n : Letter) (f : Payee)
    (k l a c z w : Nat) (m o : Book) (x y u v : Bool) (pk : 0 < k) (pl : 0 < l)
    (ak : a ≤ k*(opening d).first) (cl : c ≤ l*(opening d).first)
    (same : l*a = k*c) (equal : l*z = k*w)
    (h : result d k a buyer n f z m x y)
    (g : result d l c buyer n f w o u v) :
    expand l m = expand k o ∧ x = u ∧ y = v := by
  obtain ⟨h,_,hx,y1,b1,hy⟩ := h
  obtain ⟨g,_,gu,y2,b2,gv⟩ := g
  rw [raw] at h g
  obtain ⟨eq,st⟩ := independent buyer n (opening d) _ _ _ _ _ _ _ _ _ pk pl ak cl same equal h g
  have mny := congrArg received eq
  rw [more,more] at mny
  have bal : l*(adjusted k).balance = k*(adjusted l).balance := by
    change l*(k*_) = k*(l*_)
    rw [Nat.mul_left_comm]
  refine ⟨eq,Bool.eq_iff_iff.mpr (hx.symm.trans (Iff.trans ?_ gu)),
    Bool.eq_iff_iff.mpr (hy.symm.trans (Iff.trans ?_ gv))⟩
  · have t := congrArg (fun s : BookClaimChannels.State => s.held.first+s.acquired) st
    simp only [BookClaimChannelScale.stretch,scale,←Nat.mul_add] at t
    have r := show l*((last (scale k (opening d)) a z m).held.first + (last (scale k (opening d)) a z m).acquired) = 0 ↔
      k*((last (scale l (opening d)) c w o).held.first + (last (scale l (opening d)) c w o).acquired) = 0 by exact Iff.of_eq (congrArg (fun i => i = 0) t)
    simpa [Nat.mul_eq_zero,Nat.ne_of_gt pk,Nat.ne_of_gt pl,last,openingAt] using r
  rw [personalAt _ _ _ b1,personalAt _ _ _ b2]
  constructor
  · intro e
    apply Nat.le_of_mul_le_mul_left _ pk
    rw [←bal,←mny]
    exact Nat.mul_le_mul_left _ e
  intro e
  apply Nat.le_of_mul_le_mul_left _ pl
  rw [bal,mny]
  exact Nat.mul_le_mul_left _ e

end Obligations.Audit.BookClaimMixedStable
