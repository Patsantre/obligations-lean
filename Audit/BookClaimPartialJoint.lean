import Audit.BookClaimPartialLots
namespace Obligations.Audit.BookClaimPartialJoint
open BookClaimPartial BookClaimPartialLots BookClaimCessionLedger BookClaimPortions BookClaimPrecision
open BookClaimFrameFamily (family Request)
open BookClaimCession (Letter original direct)
open BookPointLinks (Receipt paid bankFacts)
open BookUnified (ledger105)
open BookClaimDivision (Line)
open ClaimTransfer (Scope)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable (e : BookSameData.Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (d : Case) (closed : Bool) (qs : List Request)
variable (buyer : String) (k : Nat) (ls : List Line) (rs : List Receipt)
def base :=
  family e xs zs d closed qs ∧ buyer ≠ ledger105.beneficiary ∧ buyer ≠ ledger105.principal ∧
  0 < k ∧ journal d k ls ∧ aligns d k ls rs

variable (n : Letter) (num den part z : Nat) (seen : Bool)
def contract (face : Nat) :=
  0 < part ∧ part < face ∧
  ({principal := .fraction num den} : Scope).divide face true false = .ok ⟨part,false⟩

theorem share (face : Nat) :
    contract num den part face ↔ 0 < part ∧ part < face ∧ 0 < den ∧ num ≤ den ∧
      face*num = part*den := by
  have eq := (BookPortion.resolved (.fraction num den) ⟨face,part⟩).trans
    (BookPortion.fraction num den _)
  exact and_congr_right (fun _ => and_congr_right (fun _ => eq))

def result :=
  let face := (adjusted k).balance
  contract num den part face ∧
  (∃ t, feasible buyer n (start buyer face part) rs z t ∧ t.remaining = remaining d k ls ∧
    t.retained + paid original rs = face - part + z ∧
    t.holderBalance + paid direct rs + z = part ∧ t.otherUnapplied = 0) ∧
  ∃ y, bankFacts y ∧ (personal y k rs ↔ seen = true)

theorem criterion (h : base e xs zs d closed qs buyer k ls rs) :
    result d buyer k ls rs n num den part z seen ↔
    (0 < part ∧ part < (adjusted k).balance ∧ 0 < den ∧ num ≤ den ∧
      (adjusted k).balance*num = part*den) ∧
    interval buyer n rs part z (adjusted k).balance ∧
    (seen = true ↔ closed = true ∧ paid direct rs = 0) := by
  obtain ⟨fam,_,_,pos,j,same⟩ := h
  have joint := ((BookClaimFrameFamily.family105 ..).mp fam).1
  obtain ⟨_,_,kn,a⟩ := (joint105 ..).mp joint
  obtain ⟨p,ms,g⟩ := (BookClaimScale.complete (opening d) d.rows).mp kn
  have eq : remaining d k ls = 0 ↔ closed = true :=
    (BookClaimScale.stable _ _ _ _ _ _ pos p j g).trans (a ms g)
  unfold result
  simp only [share]
  apply and_congr_right
  intro title
  have le := Nat.le_of_lt title.2.1
  rw [←BookClaimPartialLots.range _ _ _ _ _ le]
  constructor
  · rintro ⟨⟨t,h,_⟩,y,b,v⟩
    rw [personal_iff _ _ _ _ j same y b,eq] at v
    exact ⟨⟨t,h⟩,v.symm⟩
  rintro ⟨⟨t,h⟩,v⟩
  obtain ⟨_,_,_,y,b,_⟩ := joint
  refine ⟨⟨t,h,?_⟩,y,b,by rw [personal_iff _ _ _ _ j same y b,eq];exact v.symm⟩
  have q := BookClaimPartial.final _ _ _ _ _ _ ((iff_trace ..).mp h)
  simp only [start,ClaimTransfer.Account.holderBalance,Nat.sub_sub_self le] at q
  rw [←BookClaimCession.splitPaid] at q
  have bal := (account _ _ _ _ j same).1
  exact ⟨by omega,q.1,q.2.1,q.2.2.1⟩

theorem forced (h : result d buyer k ls rs n num den part z seen)
    (zero : remaining d k ls = 0) : paid direct rs + z = part := by
  obtain ⟨_,⟨t,_,u,_,v,_⟩,_⟩ := h
  unfold ClaimTransfer.Account.holderBalance at v
  rw [u,zero] at v
  simpa using v

end Obligations.Audit.BookClaimPartialJoint
