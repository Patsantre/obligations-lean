import Audit.BookClaimCessionLedger
namespace Obligations.Audit.BookClaimCessionJoint
open BookClaimCession BookClaimCessionLedger BookPointLinks BookClaimPortions BookClaimPrecision
open BookClaimFrameFamily (family Request)
open BookClaimDivision (Line)
open BookUnified (ledger105)
open BookClaimScale (scale)
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

variable (e : BookSameData.Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (d : Case) (closed : Bool) (qs : List Request)
variable (buyer : String) (n : Letter) (k : Nat) (ls : List Line) (rs : List Receipt)
def scenario :=
  family e xs zs d closed qs ∧ buyer ≠ ledger105.beneficiary ∧ 0 < k ∧
  journal d k ls ∧ aligns d k ls rs ∧ instructed buyer n rs

def outcome (amount : Nat) (seen : Bool) :=
  settlement d k ls rs amount ∧ ∃ y, bankFacts y ∧ (personal y k rs ↔ seen = true)

theorem classify (h : scenario e xs zs d closed qs buyer n k ls rs) (amount : Nat) (seen : Bool) :
    outcome d k ls rs amount seen ↔
    amount = paid original rs ∧ (seen = true ↔ closed = true ∧ paid direct rs = 0) := by
  obtain ⟨fam,_,pos,j,same,_⟩ := h
  have joint := ((BookClaimFrameFamily.family105 ..).mp fam).1
  obtain ⟨_,_,kn,a⟩ := (joint105 ..).mp joint
  obtain ⟨p,ms,g⟩ := (BookClaimScale.complete (opening d) d.rows).mp kn
  have eq : remaining d k ls = 0 ↔ closed = true :=
    (BookClaimScale.stable _ _ _ _ _ _ pos p j g).trans (a ms g)
  rw [outcome,reconcile _ _ _ _ j same]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,b,v⟩
    rw [personal_iff _ _ _ _ j same y b,eq] at v
    exact v.symm
  intro v
  obtain ⟨_,_,_,y,b,_⟩ := joint
  exact ⟨y,b,by rw [personal_iff _ _ _ _ j same y b,eq];exact v.symm⟩

theorem unique (h : scenario e xs zs d closed qs buyer n k ls rs)
    (a b : Nat) (u v : Bool) (x : outcome d k ls rs a u) (y : outcome d k ls rs b v) :
    a = b ∧ u = v := by
  obtain ⟨aa,uu⟩ := (classify _ _ _ _ _ _ _ _ _ _ _ h a u).mp x
  obtain ⟨bb,vv⟩ := (classify _ _ _ _ _ _ _ _ _ _ _ h b v).mp y
  exact ⟨aa.trans bb.symm,Bool.eq_iff_iff.mpr (uu.trans vv.symm)⟩

theorem reject (h : n.state (deal buyer) t = .ok .effective)
    (r : Receipt) (m : r ∈ rs) (atTime : r.whenPaid = t) (bad : r.recipient ≠ buyer) :
    ¬ scenario e xs zs d closed qs buyer n k ls rs := by
  intro u
  have v := u.2.2.2.2.2 r m
  rw [atTime,notified buyer n t h] at v
  exact bad (Option.some.inj v.symm)

end Obligations.Audit.BookClaimCessionJoint
