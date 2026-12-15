import Audit.BookOrderVoucherRows
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)
open Subsidiary (Portion)
variable (early : Early) (docs : List (Voucher P))

def included (wanted : List (Record P)) :=
  ∀ r, r ∈ wanted ↔ ∃ v ∈ docs, v.ref = r

def exactSet (wanted : List (Record P)) :=
  wanted.all (fun r => docs.any fun v => decide (v.ref = r)) &&
    docs.all fun v => decide (v.ref ∈ wanted)

theorem exactSet_iff (wanted : List (Record P)) :
    exactSet docs wanted = true ↔ included docs wanted := by
  simp only [exactSet,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨forward,back⟩ r => ⟨forward r,fun ⟨v,m,e⟩ => e ▸ back v m⟩,
    fun h => ⟨fun r => (h r).mp,fun v m => (h _).mpr ⟨v,m,rfl⟩⟩⟩

noncomputable def snapshot (i : I) : Parsed P :=
  ⟨(applyPolicy (fun i => (ds i).trial) policy i).book.p,(ds i).data,(ds i).gross⟩

def issueAll (ts : I → Parsed P) :=
  ids.bind fun i => issued early (vs i) (ts i) (gs i) (reviews i) (outs i) (start i)

def requirements (ts : I → Parsed P) :=
  clean face docs ∧ included docs (issueAll vs ids gs reviews outs start early ts) ∧
  ∀ i, matchesRow early (vs i) (ts i) (gs i) (outs i)

def read (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Rival.Report P) (start : I → Nat) (face : DebtId → Nat)
    (early : Early) (docs : List (Voucher P)) :=
  let all := ids.bind fun i => match parse j rows (vs i) with
    | none => []
    | some t => issued early (vs i) t (gs i) (reviews i) (outs i) (start i)
  inspect face docs && (exactSet docs all &&
    ids.all fun i => (parse j rows (vs i)).any fun t => validRow early (vs i) t (gs i) (outs i))

theorem read_exact (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    read a.journal rows vs ids gs reviews outs start face early docs = true ↔
      requirements vs ids gs reviews outs start face early docs (snapshot ds policy) := by
  simp only [read,read_filed ds policy vs h,inspect_exact,exactSet_iff,List.all_eq_true,
    Option.any,Bool.and_eq_true,validRow,decide_eq_true_eq,requirements,issueAll,snapshot]
  exact ⟨fun ⟨ok,set,test⟩ => ⟨ok,set,fun i => test i (cover i)⟩,
    fun ⟨ok,set,test⟩ => ⟨ok,set,fun i _ => test i⟩⟩
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
