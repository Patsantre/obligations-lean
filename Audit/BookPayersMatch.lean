import Audit.BookPayersFinite
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (i : K) (zs : List (Slice K)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)

def marks :=
  (zs.map Prod.fst).map Reimbursement.atTime ++ (merge xs ys).map stamp

def matchLog :=
  (DatedObservations.origin :: marks zs xs ys).all fun a =>
    decide (through a actual.cut → seen zs a = (state (merge xs ys) a).reimbursed)

theorem match_iff :
    matchLog zs xs ys = true ↔
      ∀ a, through a actual.cut → seen zs a = (state (merge xs ys) a).reimbursed := by
  simp only [matchLog,List.all_eq_true,decide_eq_true_iff]
  refine ⟨?_,fun h a _ => h a⟩
  intro h a le
  obtain ⟨b,m,past,e⟩ := DatedObservations.representative (marks zs xs ys) a
  have l := h b m (BookTransferLog.trans past le)
  rw [seen_same zs b a (fun _ m => e _ (List.mem_append_of_mem_left _ m))] at l
  rw [l]
  apply BookTransferLog.ext
  intro r mr
  have eq := e (stamp r) (List.mem_append_of_mem_right _ (List.mem_map_of_mem stamp mr))
  simp only [BookTransferLog.weight,through,eq]

def admitted :=
  i ∈ ids ls cs ∧ i ∉ cs.filterMap Reimbursement.demand ∧
    (∀ r ∈ ls, through r.atTime actual.cut) ∧ (∀ r ∈ cs, through r.atTime actual.cut) ∧
    (∀ z ∈ zs, z.2 > 0 → z.1.payer = .principal)

def screen :=
  decide (i ∈ ids ls cs ∧ i ∉ cs.filterMap Reimbursement.demand) &&
  (ls.all fun r => byTime r.atTime actual.cut) &&
  (cs.all fun r => byTime r.atTime actual.cut) &&
  (zs.all fun z => decide (z.2 > 0 → z.1.payer = .principal))

theorem screen_iff : screen ls cs i zs = true ↔ admitted ls cs i zs := by
  have iff (a : Nat) (p : Prop) : (0 < a → p) ↔ a = 0 ∨ p := by
    cases a <;> simp
  simp [screen,admitted,through,byTime,List.all_eq_true,and_assoc,iff]

end Obligations.Audit.BookPayers
