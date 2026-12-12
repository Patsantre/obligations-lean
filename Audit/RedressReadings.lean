import Audit.AllocationCharge

/- Дополнительные оценки тех же требований на ту же дату. При проверке
совпадают обе суммы § 22, включая ранее исполненное в пределах потерь. -/
namespace Obligations.Audit.RedressReadings
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressDossier RedressReplay RedressInclusive RedressSearch RedressProjection
open Consistency Composition GuaranteeResponseConsistency.Liability
variable {K P I J : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (t : Moment) (s : State K P) (cap : Nat) (archive : List (Row K P))
    (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)
    (rate : I → Interest) (basis : I → Basis K P)
    (js : List J) (key : J → I) (account : J → Account)

def view : Assessment (J → Account) Unit := ⟨account,t,t,()⟩

def Joint (x : I → Nat) :=
  Possible f t s cap archive ids proc facts rate basis (view t account) x ∧
  ∀ j, ∃ out,
    let i := key j
    assess f (proc i) (reserve (facts i) (reserved ids basis x i)) (rate i) t = .ok out ∧
    Witness RedressCharge.registered ⟨account j,t,t,()⟩ (out.grossLiability,RedressPool.net out)

def model := Family.model
  (AllocationCharge.applications (offset t s archive proc basis) key).atParagraph
  (fun _ => True) (Possible f t s cap archive ids proc facts rate basis)

theorem same
    (h : ∀ i ∈ ids, RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (listed : ∀ j, key j ∈ ids) (x : I → Nat) :
    Witness (model f t s cap archive ids proc facts rate basis key) (view t account) x ↔
      Joint f t s cap archive ids proc facts rate basis key account x := by
  unfold model
  rw [ParagraphSources.Applications.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,?_⟩
    intro j
    obtain ⟨out,run,gross,n,_⟩ := projection _ _ _ _ _ _ _ _ _ _ _ _ ok _ (listed j) (h _ (listed j))
    refine ⟨out,run,?_⟩
    rw [gross,n]
    exact all j trivial
  · rintro ⟨ok,views⟩
    refine ⟨ok,?_⟩
    intro j _
    obtain ⟨out,run,gross,n,_⟩ := projection _ _ _ _ _ _ _ _ _ _ _ _ ok _ (listed j) (h _ (listed j))
    obtain ⟨z,hz,w⟩ := views j
    rw [run] at hz
    cases hz
    rw [gross,n] at w
    exact w

variable [DecidableEq I]
def results := plans f t s cap archive ids proc facts basis js
  (AllocationCharge.rows (claims t s archive proc basis) (offset t s archive proc basis) key
    (view t account))

theorem exact
    (h : ∀ i ∈ ids, RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (g : ∀ i ∈ ids, Grounded (facts i) (basis i))
    (all : ∀ j, j ∈ js) (listed : ∀ j, key j ∈ ids) :
    let xs := results f t s cap archive ids proc facts basis js key account
    let ok := Joint f t s cap archive ids proc facts rate basis key account
    (∀ x ∈ xs, ok x) ∧ ((∃ x, x ∈ xs) ↔ ∃ x, ok x) := by
  have bound : ∀ x, Possible f t s cap archive ids proc facts rate basis (view t account) x →
      ∀ i ∈ ids, x i ≤ claims t s archive proc basis i := by
    rintro x ⟨_,⟨past,posted,_⟩,actual⟩ i m
    exact (((balance _ _ _ _ _ _ _ _ _ _ _ posted h g x).mp actual).1 i m).2
  have cover := AllocationCharge.coverage ids (claims t s archive proc basis)
    (offset t s archive proc basis) key js (view t account)
    (Possible f t s cap archive ids proc facts rate basis) (fun j _ => listed j) bound
  obtain ⟨sound,whole⟩ := certified f t s cap archive ids proc facts rate basis js _ _
    (fun _ => True) (view t account) h g (fun j _ => all j) cover
  have eq := same f t s cap archive ids proc facts rate basis key account h listed
  refine ⟨fun x m => (eq x).mp (sound x m),?_⟩
  exact whole.trans (exists_congr eq)

end Obligations.Audit.RedressReadings
