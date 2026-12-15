import Audit.BookDemandTests
namespace Obligations.Audit.BookDefence
open PluralObligation
open Account (ExternalEvent)
variable {n face : Nat} {G I : Type}

structure Plea (n : Nat) (G : Type) where
  author : Fin n
  ground : G

structure Hearing (n : Nat) (G : Type) where
  defendant : Fin n
  amount : Nat
  filings : List (Plea n G)

def invoked (party : G → Fin n → Prop) (h : Hearing n G) (g : G) :=
  party g h.defendant ∧ Plea.mk h.defendant g ∈ h.filings

def opposed (party : G → Fin n → Prop) (force : G → Prop) (h : Hearing n G) :=
  ∃ g, invoked party h g ∧ force g

def survives (a : BookDemand.Ledger n face) (facts : Fin n → SeveralDebtors.ClaimFacts)
    (common : Prop) (party : G → Fin n → Prop) (force : G → Prop) (h : Hearing n G) :=
  a.passesClaimChecks facts common h.defendant h.amount ∧ ¬ opposed party force h

theorem irrelevant (party : G → Fin n → Prop) (h : Hearing n G) (p : Plea n G)
    (unrelated : p.author ≠ h.defendant ∨ ¬ party p.ground h.defendant) (g : G) :
    invoked party {h with filings := p :: h.filings} g ↔ invoked party h g := by
  simp only [invoked,List.mem_cons]
  refine ⟨?_,fun x => ⟨x.1,.inr x.2⟩⟩
  rintro ⟨u,e|m⟩
  · subst p
    exact False.elim (unrelated.elim (fun f => f rfl) (fun f => f u))
  exact ⟨u,m⟩

theorem standing (party : G → Fin n → Prop) (force : G → Prop) (h : Hearing n G)
    (p : Plea n G) :
    opposed party force {h with filings := p :: h.filings} ↔
      opposed party force h ∨
      (p.author = h.defendant ∧ party p.ground h.defendant ∧ force p.ground) := by
  simp only [opposed,invoked,List.mem_cons]
  constructor
  · rintro ⟨g,⟨u,e|m⟩,v⟩
    · subst p
      exact .inr ⟨rfl,u,v⟩
    exact .inl ⟨g,⟨u,m⟩,v⟩
  rintro (⟨g,⟨u,m⟩,v⟩|⟨e,u,v⟩)
  · exact ⟨g,⟨u,.inr m⟩,v⟩
  exact ⟨p.ground,⟨u,.inl (by cases p; simp_all)⟩,v⟩

theorem after_payments (a : BookDemand.Ledger n face) (facts : Fin n → SeveralDebtors.ClaimFacts)
    (common : Prop) (party : G → Fin n → Prop) (force : G → Prop) (h : Hearing n G)
    (es : List (ExternalEvent n)) :
    survives (BookDemand.replay a es) facts common party force h ↔
      0 < h.amount ∧ h.amount ≤ a.remaining - BookDemand.cash es ∧ ¬ common ∧
      (facts h.defendant).PassesTwoChecks ∧ ¬ opposed party force h := by
  simp only [survives,Account.passesClaimChecks,BookDemand.each_debtor,and_assoc]

end Obligations.Audit.BookDefence
