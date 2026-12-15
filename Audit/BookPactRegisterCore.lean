import Audit.BookNamedBondComplete
import Audit.BookRanksTests
namespace Obligations.Audit.BookPactRegister
open BookRanks Intercreditor
abbrev Bank := Entry String Nat String
structure Version where
  extra : List Bank
  informed : Bool
  signed : Bool
  aimed : String → Bool

def pact (v : Version) := agreement old v.extra v.informed v.signed
def book (v : Version) := (pact v).junior.map Entry.row

def uniqueIds : List Nat → Bool
  | [] => true
  | k :: ks => decide (k ∉ ks) && uniqueIds ks

theorem idsExact (ks : List Nat) : uniqueIds ks = true ↔ distinct ks := by
  induction ks with
  | nil => exact iff_of_true rfl trivial
  | cons k ks ih => simp only [uniqueIds,Bool.and_eq_true,decide_eq_true_eq,ih,distinct]

def eligible (b : Bank) := decide (b.debtor = "Д" ∧ b.unit = "RUB" ∧
  b.holder ≠ "Д" ∧ b.holder ≠ "старший" ∧ b.id ≠ 0)

def inScope (v : Version) := !v.signed && (uniqueIds (1 :: v.extra.map Entry.id) &&
  v.extra.all eligible)

theorem scopeExact (v : Version) : inScope v = true ↔ scope (pact v) := by
  simp only [inScope,pact,scope_exact,scopeExtra,Bool.and_eq_true,Bool.not_eq_true,
    idsExact,List.all_eq_true,eligible,decide_eq_true_eq]
  cases v.signed <;> simp

def feasible (v : Version) := inScope v && decide (total Row.promised (v.extra.map Entry.row) ≤ 3)

theorem feasibility (v : Version) : feasible v = true ↔ ∃ o, valid (pact v) o := by
  rw [feasible,Bool.and_eq_true,scopeExact,decide_eq_true_eq,single_scope]
  apply and_congr_right
  intro _
  change total Row.promised (v.extra.map Entry.row) ≤ 3 ↔ 5 + total Row.promised (v.extra.map Entry.row) ≤ 8
  omega

structure Summary where
  senior : Nat
  junior : Nat
  pending : Nat
  deriving DecidableEq

def read (o : Position) : Summary := ⟨o.claims.senior,o.claims.junior,o.stillToForward⟩
def totalsOf (v : Version) : Summary :=
  ⟨8 - total Row.sent (book v),total due (book v),total pending (book v)⟩

theorem readExact (v : Version) (o : Position) (h : valid (pact v) o) :
    read o = totalsOf v := by
  obtain ⟨e,j,f⟩ := h.2
  change o.claims.senior + total Row.sent (book v) = 8 at e
  exact congrArg (fun n => Summary.mk n o.claims.junior o.stillToForward)
    (show o.claims.senior = 8 - total Row.sent (book v) by omega) |>.trans
    (by unfold totalsOf book;rw [j,f])

def own (v : Version) (who : String) :=
  ((pact v).junior.filter fun b => b.holder == who).map Entry.row

structure Line where
  claim : Nat
  left : Nat
  party : Bool
  breach : Bool
  deriving DecidableEq

def member (v : Version) (who : String) :=
  ((pact v).senior == who) || (pact v).junior.any fun b => b.holder == who

theorem memberExact (v : Version) (who : String) :
    member v who = true ↔ bound (pact v) who := by
  simp only [member,bound,Bool.or_eq_true,List.any_eq_true,beq_iff_eq]
  exact or_congr eq_comm Iff.rfl

def line (v : Version) (who : String) : Line :=
  ⟨(if who = "старший" then (totalsOf v).senior else 0) + total due (own v who),
    total pending (own v who),member v who,member v who && v.aimed who⟩

theorem action (v : Version) (who : String) :
    (line v who).breach = true ↔ prohibited (pact v) who (v.aimed who = true) := by
  simp only [line,Bool.and_eq_true,memberExact,prohibited]

theorem balances (v : Version) (who : String) :
    (line v who).claim + total Row.paid (own v who) =
      (if who = "старший" then (totalsOf v).senior else 0) +
        total Row.opening (own v who) + total Row.sent (own v who) ∧
    (line v who).left + total Row.sent (own v who) = total Row.promised (own v who) := by
  obtain ⟨e,h,_⟩ := totals (own v who)
  simp only [line]
  omega

end Obligations.Audit.BookPactRegister
