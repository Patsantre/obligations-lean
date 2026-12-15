import Audit.BookOrderVoucher
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

variable (face : DebtId → Nat) (docs : List (Voucher P))
def index := docs.map fun v => (v.ref.key,v)
def unique := ∀ v ∈ docs, ∀ w ∈ docs,
  ∀ u, v.ref.key.1 = w.ref.key.1 → covers v u → covers w u → v.ref.key = w.ref.key

def clean := (∀ v ∈ docs, proper face v) ∧ Rival.Table.coherent (index docs) ∧ unique docs

def inspect := docs.all (valid face) && (Rival.Table.test (index docs) &&
  docs.all fun v => docs.all (separate v))

theorem inspect_exact : inspect face docs = true ↔ clean face docs := by
  simp only [inspect,List.all_eq_true,valid_exact,Bool.and_eq_true,Rival.Table.exact_test,
    clean,unique]
  constructor
  · rintro ⟨ok,table,apart⟩
    exact ⟨ok,table,fun v m w n => (separate_exact face v w (ok v m) (ok w n)).mp (apart v m w n)⟩
  rintro ⟨ok,table,apart⟩
  exact ⟨ok,table,fun v m w n => (separate_exact face v w (ok v m) (ok w n)).mpr (apart v m w n)⟩

theorem same_key (h : clean face docs) (v w : Voucher P) (m : v ∈ docs) (n : w ∈ docs)
    (e : v.ref.key = w.ref.key) : v = w := by
  apply Rival.Table.single _ h.2.1 (List.mem_map.mpr ⟨v,m,rfl⟩)
  exact List.mem_map.mpr ⟨w,n,by simp [e]⟩

theorem no_double (h : clean face docs) (v w : Voucher P) (m : v ∈ docs) (n : w ∈ docs)
    (d : v.ref.key.1 = w.ref.key.1) (u : Nat) (a : covers v u) (b : covers w u) : v = w :=
  same_key face docs h v w m n (h.2.2 v m w n u d a b)

def asPosted (v : Voucher P) (p : Portion) : Posted :=
  ⟨v.ref.time,v.ref.early,p⟩

def ledger : Settlements := fun d =>
  (docs.filter fun v => decide (v.ref.key.1 = d)).bind fun v => v.spans.map (asPosted v)

theorem origin (d : DebtId) (z : Posted) :
    z ∈ ledger docs d ↔ ∃ v ∈ docs, v.ref.key.1 = d ∧ ∃ p ∈ v.spans, asPosted v p = z := by
  simp only [ledger,Composition.member_bind,List.mem_filter,decide_eq_true_eq,List.mem_map,and_assoc]
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
