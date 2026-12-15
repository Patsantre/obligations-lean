import Audit.BookClaimMixedStable
namespace Obligations.Audit.BookClaimMixedUnits
open BookClaimMixed BookClaimMixedRun BookClaimMixedScale BookClaimMixedStable
open BookClaimMixedJoint BookClaimScale BookClaimPrecision
open BookClaimDivision (Line Row)
open BookClaimCessionTests (buyer msg)
open BookSameData (bill)
open BookEditionsTests (points)
open BookPointLinks (sample)
open BookUnified (ledger105)
open BookClaimSeriesTests (equal)
open BookClaimTwoJoint (actual)
open BookClaimRecipients (Payee)
open BookClaimPortions (opening)
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

def old : Payee := fun _ => ledger105.beneficiary
def rs : List Row := [BookClaimMixedTests.r]
def us : List Row := [⟨sample 2 1 12 12,equal⟩]
def m : Book := ⟨rs.map (magnify 251),us.map (magnify 251),
  [⟨⟨7279,2510⟩,0⟩],[⟨⟨161,90⟩,0⟩]⟩

theorem coarse :
    solve buyer msg (opening splitCase) 100 (rs++us) 0 =
    .error (.later ⟨0,.amount .fractionalUnit⟩) := rfl

theorem ok : audit buyer msg (openingAt splitCase 251) (251*100)
    (actual splitCase old 251) 0 m :=
  (BookClaimMixedRun.exact _ _ _ _ _ _ (by decide) m).mp rfl

theorem ready :
    BookClaimMixedPrecision.ready (opening splitCase) 100 0 rs us := by
  have w : BookClaimChannelsAccount.informed buyer msg us := by
    intro r h
    have := (List.mem_cons.mp h).resolve_right (by simp)
    subst r
    exact ⟨rfl,.inl rfl⟩
  exact (BookClaimMixedPrecision.exact _ _ _ _ _ _ _ (by decide) BookClaimMixedTests.v w).mp
    ⟨251,by decide,m,ok⟩

theorem initial : result splitCase 251 (251*100) buyer msg old 0 m false false := by
  have h : input splitCase 251 (251*100) buyer 10 29 bill [] points false [] :=
    ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨BookClaimPrecision.witness105.1,by simp⟩,
      by decide,by decide,by decide,(BookClaimPartialJoint.share ..).mpr (by decide)⟩
  exact (BookClaimMixedJoint.criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).mpr
    ⟨(found _ _ _ _ _ _ _ _ (by decide)).mpr ok,rfl,rfl⟩

theorem refinement (k : Nat) (pos : 0 < k) :
    ∃ o, result splitCase (k*251) (k*251*100) buyer msg old 0 o false false := by
  have h : input splitCase (k*251) (k*251*100) buyer 10 29 bill [] points false [] := by
    refine ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨BookClaimPrecision.witness105.1,by simp⟩,
      by decide,by decide,Nat.mul_pos pos (by decide),(BookClaimPartialJoint.share ..).mpr ?_⟩
    change 0 < k*251*100 ∧ k*251*100 < k*251*290 ∧ 0 < 29 ∧ 10 ≤ 29 ∧
      k*251*290*10 = k*251*100*29
    omega
  have larger := refineAt k (openingAt splitCase 251) _ _ _ _ _ pos (by decide) m ok
  rw [raw,twice,openingAt,compose,←Nat.mul_assoc,Nat.mul_zero,←raw] at larger
  refine ⟨expand k m,(BookClaimMixedJoint.criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).mpr
    ⟨(found _ _ _ _ _ _ _ _ ?_).mpr larger,?_,?_⟩⟩
  · change k*251*100 ≤ k*251*290
    omega
  · simp only [expand,add]
    change false = decide (k*7279+k*161 = k*251*290)
    apply Eq.symm
    rw [decide_eq_false_iff_not]
    omega
  · change false = decide (received (expand k m) = k*251*290)
    rw [more]
    change false = decide (k*7440 = k*251*290)
    apply Eq.symm
    rw [decide_eq_false_iff_not]
    omega

theorem example105 :
    BookClaimMixedPrecision.ready (opening splitCase) 100 0 rs us ∧
    solve buyer msg (opening splitCase) 100 (rs++us) 0 =
      .error (.later ⟨0,.amount .fractionalUnit⟩) ∧
    (∀ k, 0 < k → ∃ o, result splitCase (k*251) (k*251*100) buyer msg old 0 o false false) ∧
    ∀ k, 0 < k → ∀ o x y, result splitCase k (k*100) buyer msg old 0 o x y →
      expand k m = expand 251 o ∧ false = x ∧ false = y := by
  refine ⟨ready,coarse,refinement,?_⟩
  intro k pos o x y h
  exact stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) pos (by decide)
    (by change k*100 ≤ k*290;omega) (by omega) (by simp) initial h

theorem witness105 (k : Nat) (pos : 0 < k) :
    ((∃ o x y, result splitCase k (k*100) buyer msg old 0 o x y) ↔ 251 ∣ k) ∧
    (∀ o x y, result splitCase k (k*100) buyer msg old 0 o x y →
      expand k m = expand 251 o ∧ false = x ∧ false = y) := by
  have unique := example105.2.2.2 k pos
  refine ⟨⟨?_,?_⟩,unique⟩
  · rintro ⟨o,x,y,h⟩
    have eq := congrArg (fun t : Book => (BookClaimJournal.sums t.ys).share.first) (unique o x y h).1
    simp only [expand,add] at eq
    change k*161 = 251*(BookClaimJournal.sums o.ys).share.first at eq
    exact ⟨198*(BookClaimJournal.sums o.ys).share.first - 127*k,by omega⟩
  rintro ⟨q,eq⟩
  have p : 0 < q := by omega
  rw [eq,Nat.mul_comm 251 q]
  obtain ⟨o,h⟩ := refinement q p
  exact ⟨o,false,false,h⟩

end Obligations.Audit.BookClaimMixedUnits
