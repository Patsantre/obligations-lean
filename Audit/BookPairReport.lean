import Audit.BookPairChain
namespace Obligations.Audit.BookPair
open IndependentGuarantee IndependentGuarantee.Cession
open Surety (Moment)
variable {K P A : Type}

variable [DecidableEq K] [DecidableEq P]
inductive Result (K : Type) where
  | refused (id : K) (reason : Finding)
  | noOrderedPairing
  | confirmed
  deriving DecidableEq

def adjudicate (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P) :
    P → List (Deal K P) → Except Cession.Issue (Result K)
  | _,[] => .ok .confirmed
  | p,d::ds => match d.assess g c p h t with
    | .ok .transferred => adjudicate g c t h d.toParty ds
    | .ok reason => .ok (.refused d.id reason)
    | .error e => .error e

def report (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) : Except Cession.Issue (Result K) :=
  match h.atTime g t with
  | .error e => .error e
  | .ok title =>
    match adjudicate g c t h p ds with
    | .ok .confirmed => if accepts (requests ds t) (recorded title) then .ok .confirmed
                        else .ok .noOrderedPairing
    | result => result

theorem confirm (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) :
    adjudicate g c t h p ds = .ok .confirmed ↔ passed g c t h p ds = true := by
  induction ds generalizing p with
  | nil => simp [adjudicate,passed]
  | cons d ds ih =>
    rw [adjudicate,passed]
    cases d.assess g c p h t with
    | error => simp
    | ok f => cases f <;> simp [ih]

theorem complete (g : Terms K P) (c : AssignmentClause) (t : Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) :
    report g c t h p ds = .ok .confirmed ↔
      ∃ title, h.atTime g t = .ok title ∧ linked g c t p ds ∧
        Ordered (requests ds t) (recorded title) := by
  cases e : h.atTime g t with
  | error => simp [report,e]
  | ok title =>
    simp only [report,e,Except.ok.injEq,exists_eq_left,exists_eq_right]
    have elim (f : Title K P → Prop) : (∃ u, title = u ∧ f u) ↔ f title := by
      constructor
      · rintro ⟨_,rfl,u⟩; exact u
      exact fun u => ⟨_,rfl,u⟩
    rw [elim (fun u => linked g c t p ds ∧ Ordered (requests ds t) (recorded u))]
    rw [← batch_iff _ _ _ _ _ _ _ e]
    simp only [batch,e,Except.map,Except.ok.injEq,Bool.and_eq_true,← confirm]
    cases adjudicate g c t h p ds with
    | error => simp
    | ok f => cases f <;> simp

end Obligations.Audit.BookPair
