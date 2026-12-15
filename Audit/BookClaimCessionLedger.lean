import Audit.BookClaimCession
namespace Obligations.Audit.BookClaimCessionLedger
open BookClaimCession BookPointLinks BookClaimJournal BookClaimPortions BookClaimPrecision BookClaimScale
open BookClaimDivision (Line)
open BookUnified (ledger105)
open ClaimTransfer (Scope)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def template (r : Receipt) : Receipt := {r with recipient := ledger105.beneficiary}
def aligns (d : Case) (k : Nat) (ls : List Line) (rs : List Receipt) :=
  rs.map template = portions (d.rows.map (magnify k)) ls

theorem preserve (rs : List Receipt) :
    paid (fun _ => true) (rs.map template) = paid (fun _ => true) rs ∧
    (rs.map template).map Receipt.id = rs.map Receipt.id := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    simp only [List.map,paid,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def personal (y : BookPointBank.Result) (k : Nat) (rs : List Receipt) :=
  ¬ BookText.satisfies (conduct (adjusted k) rs original) (BookPointBank.recorded y)

variable (d : Case) (k : Nat) (ls : List Line) (rs : List Receipt)
def remaining := (final (scale k (opening d)) ls).first

theorem account (h : journal d k ls) (same : aligns d k ls rs) :
    remaining d k ls + paid original rs + paid direct rs = (adjusted k).balance ∧
    rs.map Receipt.id = d.rows.map (fun r => r.money.id) := by
  obtain ⟨u,v⟩ := preserve rs
  unfold aligns at same
  rw [same,counted _ _ _ h] at u
  rw [same,stable_ids _ _ _ h] at v
  refine ⟨?_,v.symm.trans ?_⟩
  · rw [Nat.add_assoc,splitPaid,←u]
    exact (conservation _ _ _ h).1
  simp [List.map_map,Function.comp_def,magnify]

theorem personal_iff (h : journal d k ls) (same : aligns d k ls rs)
    (y : BookPointBank.Result) (b : bankFacts y) :
    personal y k rs ↔ remaining d k ls = 0 ∧ paid direct rs = 0 := by
  have eq : BookPointBank.recorded y = (fun a => a = demand (adjusted k)) := by
    funext a
    exact propext (and_iff_right b.1)
  rw [personal,eq]
  apply (breach_iff ..).trans
  unfold received
  have u := (account d k ls rs h same).1
  omega

def settlement (amount : Nat) :=
  ∃ split, ({} : Scope).divide (adjusted k).balance true false = .ok split ∧
    split = ⟨(adjusted k).balance,false⟩ ∧
    BookRemit.Feasible .all (lots rs) amount ∧
    remaining d k ls + amount + paid direct rs = (adjusted k).balance

theorem reconcile (h : journal d k ls) (same : aligns d k ls rs) (amount : Nat) :
    settlement d k ls rs amount ↔ amount = paid original rs := by
  constructor
  · rintro ⟨_,_,_,ok,_⟩
    exact (due rs amount).mp ok
  rintro rfl
  exact ⟨_,BookPointClaims.whole _ _ _,rfl,(due ..).mpr rfl,(account d k ls rs h same).1⟩

end Obligations.Audit.BookClaimCessionLedger
