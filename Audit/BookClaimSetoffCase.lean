import Audit.BookClaimSetoffCredit
namespace Obligations.Audit.BookClaimSetoffCase
open BookClaimRational BookClaimRationalOrder BookClaimRationalJoint
open BookClaimSetoff BookClaimSetoffCredit
open BookClaimCessionTests (buyer msg)
open BookClaimMixedTests (b r first pre v)
open BookClaimDivision (Row)
open BookClaimExposure (paid paid105)
open BookClaimSeriesTests (equal)
open BookPointLinks (sample)
open BookSameData (bill)
open BookEditionsTests (points)
open BookUnified (ledger105)
open BookClaimScale (magnify)
open BookClaimChannels (legal)
open AssignedSetoff (Reading)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

def u : Row := ⟨sample 2 351 12 12,equal⟩
def data : Data :=
  ⟨b,30,buyer,msg,[r],[u],first,by decide,v,by
    intro t h
    have := (List.mem_cons.mp h).resolve_right (by simp)
    subst t
    exact ⟨rfl,.inl rfl⟩,pre,by
    intro t h
    have := (List.mem_cons.mp h).resolve_right (by simp)
    subst t
    exact ⟨.proportional,rfl⟩⟩

def link : Link data :=
  ⟨paid,1,fun _ => ledger105.beneficiary,3,29,bill,[],points,true,[],
    ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨paid105,by simp⟩,by decide,by decide,
      by decide,(BookClaimPartialJoint.share ..).mpr (by decide)⟩,rfl,rfl⟩

variable (t : Trial data)
theorem balances :
    t.last.held.first = 0 ∧ t.last.held.second = 0 ∧ t.last.acquired = t.k*30-t.z ∧
    t.z ≤ t.k*29 := by
  have le : t.z ≤ t.k*29 := t.bounds.2
  have eq := t.buyer
  change t.last.acquired = t.k*30-t.z-t.k*0 at eq
  have need := ((data.run_iff ..).mp t.success).2
  have old : ∀ ys, legal (data.start t.k t.z) [magnify t.k u] ys →
      (data.outcome t.k t.z ys).held.first = 0 ∧ (data.outcome t.k t.z ys).held.second = 0 := by
    intro ys g
    match ys with
    | [] => contradiction
    | _::_::_ => exact False.elim g.2
    | [x] =>
      obtain ⟨o,k,⟨a,c,m,_⟩,_⟩ := g.1
      change BookImpute.choose equal = .ok o at k
      have e : o = .proportional := Except.ok.inj (k.symm.trans rfl)
      subst o
      let held := t.k*290-t.k*30+t.z-t.k*29
      change x.share.first ≤ held at a
      change x.share.second ≤ t.k*100-t.k*10 at c
      change x.share.first + x.share.second = min (t.k*351) (held+(t.k*100-t.k*10)) at m
      change held - x.share.first = 0 ∧ t.k*100-t.k*10-x.share.second = 0
      dsimp [held] at *
      constructor <;> omega
  obtain ⟨a,c⟩ := old _ need
  exact ⟨a,c,by simpa using eq,le⟩

theorem before : ¬ answer link true ∧ answer link false := by
  have no (x : Trial data) : ¬ x.closed := by
    obtain ⟨_,_,a,b⟩ := balances x
    have := x.pos
    intro h
    have := h.2
    omega
  obtain ⟨x,_⟩ := obtainAt data 0 (by decide) (by decide)
  rw [equivalent,equivalent]
  exact ⟨fun ⟨s,h⟩ => no s (h.mpr rfl),x,iff_of_false (no x) (by decide)⟩

theorem extinction (q : Nat) (le : q ≤ 1) :
    closed t q 1 ↔ q = 1 ∧ t.z = t.k*29 := by
  obtain ⟨a,_,_,c⟩ := balances t
  have := t.pos
  rw [closed,a,BookClaimSetoffCredit.extinction]
  change (0 = 0 ∧ t.k*(30 - min q 1) ≤ t.z) ↔ _
  by_cases u : q = 1
  · subst q
    change (0 = 0 ∧ t.k*29 ≤ t.z) ↔ _
    omega
  have z : q = 0 := by omega
  subst q
  change (0 = 0 ∧ t.k*30 ≤ t.z) ↔ _
  omega

end Obligations.Audit.BookClaimSetoffCase
