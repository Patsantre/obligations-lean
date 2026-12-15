import Audit.BookCashRights

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency

def later := g.wires.rows.filter fun x =>
  match legalDay x.wire (reading g.profile) with
  | some (some d) => decide (stamp g p < d)
  | _ => false

def before := snapshotAt g.wires g.profile g.fx (stamp g p)
def insert (a : Position) := book g.wires g.profile g.fx a (payment g p)

def daily (z : Position) (n : Nat) : Except (Issue K) Position :=
  if n < stamp g p then snapshotAt g.wires g.profile g.fx n
  else if n = stamp g p then .ok z
  else run g.wires g.profile g.fx n (stamp g p) z (later g p)

def journal (z : Position) := collect (daily g p z) g.horizon.cut.day

def entry (a z : Position) :=
  certified g.wires g.profile g.fx g.contract g.episode (stamp g p) a ∧
  settled g.wires g.profile g.fx a (payment g p) z ∧
  recorded g.wires g.profile g.contract g.episode a (payment g p) z

theorem entry_ok (a z : Position) (pre : before g p = .ok a)
    (e : insert g p a = .ok z) : entry g p a z := by
  have tr := (snapshot_exact g.wires g.profile g.fx g.contract g.episode _ _).mp pre
  have currenciesOk := final_price g.wires g.profile g.fx g.contract g.episode _ _ _ _ _ tr.2
  obtain ⟨b,h,ok⟩ := post g.wires g.profile g.fx a (payment g p)
    (fun i => (currency (s := s) g.profile _ _ _ i _).mpr (currenciesOk i))
  have eq : b = z := Except.ok.inj (h.symm.trans e)
  subst b
  exact ⟨tr,ok,receipt g.wires g.profile g.fx g.contract g.episode _ _ _ ok⟩

def sequence (z : Position) (days : Series) :=
  ∀ k, let n := min k g.horizon.cut.day
       if n < stamp g p then certified g.wires g.profile g.fx g.contract g.episode n (days k)
       else if n = stamp g p then z = days k
       else trace g.wires g.profile g.fx g.contract g.episode n (stamp g p) z (later g p) (days k)

theorem sequence_exact (z : Position) (days : Series) :
    journal g p z = .ok days ↔ sequence g p z days := by
  rw [journal,collect_exact]
  apply forall_congr'
  intro k
  dsimp only [daily]
  split
  · exact snapshot_exact g.wires g.profile g.fx g.contract g.episode _ _
  · split
    · simp
    · exact run_exact g.wires g.profile g.fx g.contract g.episode _ _ _ _ _

theorem no_credit (a : Position) (zero : (payment g p).amount = 0) :
    insert g p a = .ok a := by
  have same : update g.wires a.debts (payment g p) = a.debts := by
    funext i
    simp [update,zero,BookWires.zero]
  have surplus : (settle g.wires a (payment g p)).unapplied = 0 := by
    unfold settle
    rw [(PaymentComponents.lastInLine ..).2,zero,Nat.zero_sub]
  rw [insert,book,paymentPart,same,Nat.sub_self,deduct,if_pos rfl]
  change Except.ok (replace g.wires a (payment g p) _) = _
  apply congrArg Except.ok
  unfold replace
  rw [same]
  simp only [surplus,ite_self,Nat.add_zero]
  have eq : (fun i => if (payment g p).side = i then a.units (payment g p).side
      else a.units i) = a.units := by
    funext i
    split
    · rename_i h; rw [h]
    · rfl
  rw [eq]

end Obligations.Audit.BookCash
