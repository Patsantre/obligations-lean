import Audit.BookClaimMixedRun
namespace Obligations.Audit.BookClaimMixedJoint
open BookClaimMixed BookClaimMixedRun BookClaimPortions BookClaimRecipients
open BookClaimPrecision BookClaimTwoJoint BookClaimScale
open BookClaimFrameFamily (family Request)
open BookClaimChannels (finish)
open BookClaimCession (Letter original direct)
open BookClaimJournal (sums)
open BookUnified (ledger105)
open BookPointLinks (bankFacts paid Receipt)
open BookClaimCessionLedger (personal)
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def choices : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::choices n

theorem all (n z : Nat) : z ∈ choices n ↔ z ≤ n := by
  induction n with
  | zero => simp [choices]
  | succ n ih => rw [choices,List.mem_cons,ih];omega

variable (d : Case) (k a : Nat) (buyer : String) (n : Letter) (f : Payee)
variable (num den : Nat)
variable (e : BookSameData.Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (baseline : Bool) (qs : List Request)

def input :=
  family e xs zs d baseline qs ∧ buyer ≠ ledger105.beneficiary ∧ buyer ≠ ledger105.principal ∧
  0 < k ∧ BookClaimPartialJoint.contract num den a (adjusted k).balance

variable (z : Nat) (m : Book) (closed seen : Bool)
def openingAt := scale k (opening d)
def result :=
  let t := finish (cut (openingAt d k) a z m.xs) m.us m.ys
  let ps := slips m.rs m.us m.xs m.ys
  audit buyer n (openingAt d k) a (actual d f k) z m ∧
  BookPointLinks.separate ps ∧ (t.held.first + t.acquired = 0 ↔ closed = true) ∧
  ∃ y, bankFacts y ∧ (personal y k ps ↔ seen = true)

def search :=
  (choices a).map fun i => (i, solve buyer n (openingAt d k) a (actual d f k) i)

theorem found (le : a ≤ (openingAt d k).first) :
    (z,Except.ok m) ∈ search d k a buyer n f ↔
    audit buyer n (openingAt d k) a (actual d f k) z m := by
  rw [search,List.mem_map]
  constructor
  · rintro ⟨i,_,eq⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj eq
    exact (BookClaimMixedRun.exact _ _ _ _ _ _ le _).mp h
  intro h
  refine ⟨z,?_,congrArg (Prod.mk z) ((BookClaimMixedRun.exact _ _ _ _ _ _ le _).mpr h)⟩
  obtain ⟨_,v,w,p,q,u,_⟩ := h
  exact (all ..).mpr ((BookClaimMixedLedger.ledger _ _ _ _ _ _ _ _ _ le p v w
    ((BookClaimChannelsSplit.split_iff ..).mpr q)).mp u).2.1

theorem criterion (h : input d k a buyer num den e xs zs baseline qs) :
    result d k a buyer n f z m closed seen ↔
    (z,Except.ok m) ∈ search d k a buyer n f ∧
    closed = decide ((sums m.xs).share.first + (sums m.ys).share.first = (adjusted k).balance) ∧
    seen = decide (paid original (slips m.rs m.us m.xs m.ys) = (adjusted k).balance) := by
  obtain ⟨fam,_,_,_,_,lt,_⟩ := h
  have joint := ((BookClaimFrameFamily.family105 ..).mp fam).1
  have clean := ((joint105 ..).mp joint).2.1.2.2.2.2.1
  unfold result
  rw [found _ _ _ _ _ _ _ _ (Nat.le_of_lt lt)]
  apply and_congr_right
  rintro ⟨rows,_,_,p,q,_,bal⟩
  have ids : (slips m.rs m.us m.xs m.ys).map Receipt.id =
      (d.rows.map BookClaimDivision.Row.money).map Receipt.id := by
    have afterIds := (BookClaimChannelsSplit.verify _ _ _
      ((BookClaimChannelsSplit.split_iff ..).mpr q)).2.2
    rw [slips,List.map_append,BookClaimJournal.stable_ids _ _ _ p,afterIds,←List.map_append,←rows]
    simp [actual,beforeRows,List.map_map,Function.comp_def,route,send,magnify]
  rw [and_iff_right (separate_ids _ _ ids clean)]
  obtain ⟨r,_,s,_⟩ := bal
  change _ = (adjusted k).balance at r s
  have per (y : BookPointBank.Result) (u : bankFacts y) :
      personal y k (slips m.rs m.us m.xs m.ys) ↔
      paid original (slips m.rs m.us m.xs m.ys) = (adjusted k).balance := by
    have eq : BookPointBank.recorded y = (fun q => q = BookPointLinks.demand (adjusted k)) := by
      funext q
      exact propext (and_iff_right u.1)
    rw [personal,eq]
    apply (BookPointLinks.breach_iff ..).trans
    unfold BookPointLinks.received
    omega
  have first : (finish (cut (openingAt d k) a z m.xs) m.us m.ys).held.first +
      (finish (cut (openingAt d k) a z m.xs) m.us m.ys).acquired = 0 ↔
      (sums m.xs).share.first + (sums m.ys).share.first = (adjusted k).balance := by omega
  rw [first]
  obtain ⟨_,_,_,y,u,_⟩ := joint
  constructor
  · rintro ⟨l,q,v,w⟩
    rw [per q v] at w
    exact ⟨Bool.eq_iff_iff.mpr (l.symm.trans (decide_eq_true_iff _).symm),
      Bool.eq_iff_iff.mpr (w.symm.trans (decide_eq_true_iff _).symm)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨by simp,y,u,by rw [per y u];simp⟩

end Obligations.Audit.BookClaimMixedJoint
