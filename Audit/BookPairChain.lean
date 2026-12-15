import Audit.BookPairSingle
namespace Obligations.Audit.BookPair
open IndependentGuarantee IndependentGuarantee.Cession
open Surety (Moment)
variable {K P A : Type}

variable [DecidableEq K] [DecidableEq P]
def linked (g : Terms K P) (c : AssignmentClause) (t : Moment) :
    P → List (Deal K P) → Prop
  | _,[] => True
  | holder,d::ds =>
    (d.instrument = g.id ∧ d.fromParty = holder ∧ d.fromParty ≠ d.toParty ∧
      d.toParty ≠ g.guarantor ∧ d.toParty ≠ g.principal ∧ authorized d g c t) ∧
    linked g c t d.toParty ds

def passed (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P) :
    P → List (Deal K P) → Bool
  | _,[] => true
  | p,d::ds => match d.assess g c p h t with
    | .ok .transferred => passed g c t h d.toParty ds
    | _ => false

def requests (ds : List (Deal K P)) (t : Moment) := ds.map (fun d => asked d t)

def batch (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) : Except Cession.Issue Bool :=
  (h.atTime g t).map fun title =>
    passed g c t h p ds && accepts (requests ds t) (recorded title)

theorem tail {x : A} {xs ys : List A} (ok : Ordered (x::xs) ys) : x ∈ ys := by
  induction ys with
  | nil => cases ok
  | cons y ys ih =>
    cases ok with
    | skip h => exact List.mem_cons.mpr (.inr (ih h))
    | take => simp

theorem all_transfers (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) (title : Title K P) (ok : h.atTime g t = .ok title)
    (w : Ordered (requests ds t) (recorded title)) :
    passed g c t h p ds = true ↔ linked g c t p ds := by
  induction ds generalizing p with
  | nil => simp [passed,linked]
  | cons d ds ih =>
    change Ordered (asked d t :: requests ds t) (recorded title) at w
    have head := transfer d g c p h t title ok
    rw [singleton,and_iff_left (tail w)] at head
    have eq : passed g c t h p (d::ds) = true ↔
        d.assess g c p h t = .ok .transferred ∧ passed g c t h d.toParty ds = true := by
      rw [passed]
      cases d.assess g c p h t with
      | error => simp
      | ok f => cases f <;> simp
    rw [eq,head,ih _ (drop_first w),linked]

theorem batch_iff (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) (title : Title K P) (ok : h.atTime g t = .ok title) :
    batch g c t h p ds = .ok true ↔
      linked g c t p ds ∧ Ordered (requests ds t) (recorded title) := by
  simp only [batch,ok,Except.map,Except.ok.injEq,Bool.and_eq_true,exact_order]
  exact ⟨fun ⟨a,b⟩ => ⟨(all_transfers _ _ _ _ _ _ _ ok b).mp a,b⟩,
    fun ⟨a,b⟩ => ⟨(all_transfers _ _ _ _ _ _ _ ok b).mpr a,b⟩⟩

end Obligations.Audit.BookPair
