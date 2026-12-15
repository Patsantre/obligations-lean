import Audit.FirstAccount

namespace Obligations.Audit.SinglePeaks
open ClaimTransfer FirstAccount PriceObservations PriceMaxima PriceBounds PaymentWindow
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart) (xs : List PricePoint)
variable (b a : LedgerGrid.State price.chain)

def held := g.part.hi - g.part.lo - a.account.holderBalance - a.account.byIdentity
def kept := price.chain.base.claim.quantity - g.part.hi - a.account.retained

theorem upperBounds (no : price.chain.subsequent = []) (init : Initial price cut g b)
    (obs : price.observations cut (some g) = .ok xs)
    (long : trace price.chain (SplitRun.later price.chain) cut b a) :
    peak cut .acquired xs ≤ held price g a ∧ peak cut .retained xs ≤ kept price g a ∧
      peak cut .identity xs ≤ b.account.byIdentity := by
  have check (x : PricePoint) (m : x ∈ xs) :
      (x.leg = .acquired → x.amount ≤ held price g a) ∧
      (x.leg = .retained → x.amount ≤ kept price g a) ∧
      (x.leg = .identity → x.amount ≤ b.account.byIdentity) := by
    rcases (observations price cut (some g) xs obs x).mp m with ⟨r,_,vis,p⟩ | ⟨_,m⟩
    · unfold atRow at p
      split at p
      · contradiction
      rename_i s state
      unfold Denominated.points at p
      cases lt : r.time.before g.time <;> simp [Option.filter,lt] at p
      · rw [init.date] at lt
        have short := SplitRun.afterMove price no b init.read _ s lt state
        obtain ⟨left,right,eq⟩ := ordered price.chain _ _ _ vis.2.1 b s a short long
        rcases p with rfl | rfl <;> simp [held,kept] <;> omega
      subst x; simp
    obtain ⟨stage,h,eq,_⟩ := init.single
    rw [h] at m
    obtain ⟨s,u,rfl⟩ := m
    simp at u
    subst s
    simp [Stage.identityPoint,eq]
  rw [upper,upper,upper]
  exact ⟨fun x m e _ => (check x m).1 e,fun x m e _ => (check x m).2.1 e,
    fun x m e _ => (check x m).2.2 e⟩

theorem lowerBounds (no : price.chain.subsequent = []) (init : Initial price cut g b)
    (obs : price.observations cut (some g) = .ok xs)
    (long : trace price.chain (SplitRun.later price.chain) cut b a) :
    held price g a ≤ peak cut .acquired xs ∧ kept price g a ≤ peak cut .retained xs ∧
      b.account.byIdentity ≤ peak cut .identity xs := by
  have one (x : PricePoint) (m : x ∈ xs) (le : cut.before x.time = false) :
      x.amount ≤ peak cut x.leg xs :=
    (upper cut x.leg xs _).mp (Nat.le_refl _) x m rfl le
  have idBound : b.account.byIdentity ≤ peak cut .identity xs := by
    obtain ⟨stage,h,eq,t⟩ := init.single
    have mem : stage.identityPoint ∈ xs :=
      (observations price cut _ xs obs _).mpr (.inr ⟨rfl,by rw [h]; exact ⟨stage,.head _,rfl⟩⟩)
    rw [← eq]
    exact one _ mem (by simp [Stage.identityPoint,t,init.late])
  have possible (r : Row P I) (v : active price.chain (SplitRun.later price.chain) cut r) :
      ∃ s, price.chain.atTime r.time = .ok s ∧ trace price.chain (SplitRun.later price.chain) r.time b s := by
    have copy := obs
    unfold Denominated.observations at copy
    obtain ⟨rs,rows,h⟩ := (FileFlow.bind_ok ..).mp copy
    obtain ⟨_,cash,_⟩ := (FileFlow.bind_ok ..).mp h
    obtain ⟨s,state⟩ := PriorPeak.readable price g rs _ cash r
      ((VisiblePayments.exact _ _ _ _ _ _ rows r).mpr ⟨v.1,v.2.1⟩)
    have le : r.time.before (OpeningRows.stamp price) = false := by
      simpa [SplitRun.later,OpeningTrace.early,OpeningRows.stamp] using v.2.2
    exact ⟨s,state,SplitRun.afterMove price no b init.read _ s le state⟩
  rcases finalRow price.chain _ cut b a long possible with rfl | ⟨r,v,state⟩
  · have share := init.share
    have seller := init.seller
    unfold held kept
    exact ⟨by omega,by omega,idBound⟩
  have date : r.time.before g.time = false := by
    rw [init.date]
    simpa [SplitRun.later,OpeningTrace.early,OpeningRows.stamp] using v.2.2
  have includes (x : PricePoint) (h : x ∈ price.points (some g) r.id r.time a.account) : x ∈ xs :=
    (observations price cut _ xs obs x).mpr (.inl ⟨r,v.1,v.2.1,by simp [atRow,state,h]⟩)
  exact ⟨one ⟨.acquired,r.id,r.time,held price g a⟩ (includes _ (by
      simp [Denominated.points,Option.filter,date,held])) v.2.1.2.1,
    one ⟨.retained,r.id,r.time,kept price g a⟩ (includes _ (by
      simp [Denominated.points,Option.filter,date,kept])) v.2.1.2.1,idBound⟩

end Obligations.Audit.SinglePeaks
