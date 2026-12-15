import Audit.BookClaimChannelsAccount
namespace Obligations.Audit.BookClaimChannelsJoint
open BookClaimChannels BookClaimChannelsAccount BookClaimChannelsSplit
open BookClaimPortions BookClaimRecipients BookClaimPrecision BookClaimTwoJoint
open BookClaimDivision (Line)
open BookClaimJournal (portions sums)
open BookClaimCession (Letter original direct)
open BookClaimFrameFamily (family Request)
open BookUnified (ledger105)
open BookPointLinks (bankFacts paid)
open BookClaimCessionLedger (personal)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable (d : Case) (k part : Nat)
def initial := state (adjusted k).balance part (k*(opening d).second)

variable (buyer : String) (n : Letter) (f : Payee) (num den : Nat)
variable (e : BookSameData.Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (baseline : Bool) (qs : List Request)

def input :=
  family e xs zs d baseline qs ∧ buyer ≠ ledger105.beneficiary ∧ buyer ≠ ledger105.principal ∧
  0 < k ∧ BookClaimPartialJoint.contract num den part (adjusted k).balance ∧
  informed buyer n (actual d f k)

variable (ls : List Line) (z : Nat) (closed seen : Bool)
def result :=
  let rows := actual d f k
  let s := initial d k part
  let t := finish s rows ls
  two s rows ls ∧ balanced s rows ls ∧
  matched buyer n (adjusted k).balance part (k*(opening d).second) rows ls z ∧
  BookPointLinks.separate (portions rows ls) ∧
  (t.held.first + t.acquired = 0 ↔ closed = true) ∧
  ∃ y, bankFacts y ∧ (personal y k (portions rows ls) ↔ seen = true)

theorem criterion (h : input d k part buyer n f num den e xs zs baseline qs) :
    result d k part buyer n f ls z closed seen ↔
      BookClaimChannels.run (initial d k part) (actual d f k) = .ok ls ∧
      z = 0 ∧ closed = decide ((sums ls).share.first = (adjusted k).balance) ∧
      seen = false := by
  obtain ⟨fam,_,_,_,title,ok⟩ := h
  obtain ⟨pos,lt,_⟩ := title
  have joint := ((BookClaimFrameFamily.family105 ..).mp fam).1
  have clean := ((joint105 ..).mp joint).2.1.2.2.2.2.1
  unfold result
  simp only [←split_iff,correct]
  apply and_congr_right
  intro legalRows
  have bal := conservation _ _ _ legalRows
  obtain ⟨a,b,_,_,c⟩ := conservation _ _ _ legalRows
  change _ = (adjusted k).balance-part at a
  change _ = part at b
  have sep := (verify _ _ _ legalRows).2.2
  have ids := separate_ids _ _ (sep.trans (show (actual d f k).map (fun r => r.money.id) =
    (d.rows.map BookClaimDivision.Row.money).map BookPointLinks.Receipt.id by
      simp [actual,beforeRows,List.map_map,Function.comp_def,route,send,BookClaimScale.magnify])) clean
  rw [and_iff_right bal,match_iff _ _ _ _ _ _ _ (Nat.le_of_lt lt) ok legalRows,
    and_iff_right ids]
  have no (y : BookPointBank.Result) (u : bankFacts y) :
      ¬ personal y k (portions (actual d f k) ls) := by
    have eq : BookPointBank.recorded y = (fun q => q = BookPointLinks.demand (adjusted k)) := by
      funext q
      exact propext (and_iff_right u.1)
    intro bad
    rw [personal,eq] at bad
    have v := (BookPointLinks.breach_iff ..).mp bad
    unfold BookPointLinks.received at v
    omega
  have first : (finish (initial d k part) (actual d f k) ls).held.first +
      (finish (initial d k part) (actual d f k) ls).acquired = 0 ↔
      (sums ls).share.first = (adjusted k).balance := by omega
  rw [first]
  obtain ⟨_,_,_,y,u,_⟩ := joint
  constructor
  · rintro ⟨r,l,q,v,w⟩
    exact ⟨r,Bool.eq_iff_iff.mpr (l.symm.trans (decide_eq_true_iff _).symm),by cases seen <;> first | rfl |
      exact False.elim (no q v (w.mpr rfl))⟩
  rintro ⟨r,rfl,rfl⟩
  exact ⟨r,by simp,y,u,iff_of_false (no y u) (by decide)⟩

end Obligations.Audit.BookClaimChannelsJoint
