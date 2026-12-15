import Audit.BookPairCutsTrace
namespace Obligations.Audit.BookPairCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Cession
open BookRevokeCuts BookAutonomyCuts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookPair

theorem noSlack {A : Type} {xs ys : List A} (h : Ordered xs ys)
    (e : ys.length ≤ xs.length) : xs = ys := by
  induction h with
  | done ys => cases ys <;> simp_all
  | skip h _ =>
    have := capacity h
    simp only [List.length_cons] at e
    omega
  | take _ ih =>
    simp only [List.length_cons,Nat.succ_le_succ_iff] at e
    rw [ih e]

theorem exactHistory {K P : Type} [DecidableEq K] [DecidableEq P] (g : Terms K P)
    (c : AssignmentClause) (t : Surety.Moment) (h : MainHistory K P)
    (p : P) (ds : List (Deal K P)) (title : Title K P)
    (ok : h.atTime g t = .ok title) (bound : title.movesRev.length ≤ ds.length) :
    report g c t h p ds = .ok .confirmed ↔
      linked g c t p ds ∧ requests ds t = recorded title := by
  rw [BookPair.complete]
  constructor
  · rintro ⟨u,e,l,w⟩
    rw [ok] at e
    cases e
    exact ⟨l,noSlack w (by simpa [requests,recorded] using bound)⟩
  rintro ⟨l,e⟩
  refine ⟨title,ok,l,?_⟩
  rw [e]
  generalize recorded title = ys
  induction ys with
  | nil => exact .done []
  | cons y ys ih => exact .take ih

theorem moveNecessary (p a : Bool) (k : AssignmentClause) (h : evidence p a k) :
    p = true ∧ ∃ u, (main p).atTime (instrument k) stepTime = .ok u ∧
      recorded u = [(stepTime,0,3)] := by
  have t := (moveExact ..).mp h
  have e : p = true := (Bool.and_eq_true ..).mp t |>.1
  subst p
  let u : Title Nat Nat := ⟨3,[⟨1,1,0,3,stepTime⟩]⟩
  have ok : (main true).atTime (instrument k) stepTime = .ok u := by cases k <;> rfl
  have cert := (BookPair.complete (instrument k) k stepTime (main true) 0 [proposal a]).mpr h
  have eq := ((exactHistory _ _ _ _ _ _ _ ok (by exact Nat.le_refl 1)).mp cert).2
  exact ⟨rfl,u,ok,eq.symm⟩

def label : Sheet → Status
  | ((Except.error _,_,_),_) => .priorReview
  | ((Except.ok (some ⟨_,3,_⟩),_,_),_) => .transferred
  | _ => .retained

theorem distinguish (a b : Status) : outcomes a = outcomes b ↔ a = b := by
  have inv (s : Status) : label (outcomes s) = s := by cases s <;> rfl
  exact ⟨fun e => (inv a).symm.trans ((congrArg label e).trans (inv b)),congrArg outcomes⟩

end Obligations.Audit.BookPairCuts
