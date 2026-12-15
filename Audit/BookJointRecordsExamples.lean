import Audit.BookJointRecordsTriples
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

open BookEarlySale (decrease)
def caseAt (xs : List Scenario) : Dossier :=
  ⟨true,exampleClaim,decrease,500,sampleFile 145 [],xs⟩

def full := caseAt (variants BookLodgeScale.equal .first)

def lowerK := Record.credit 50 150
def lowerDebt := Record.remaining 350 500
def changed := Record.stage .revise
def three := [lowerK,lowerDebt,changed]

theorem noCommon (xs : List Scenario) : ¬ JointlyRealizable (model (caseAt xs) three) := by
  intro all
  obtain ⟨u,x,w⟩ := (explain105 (caseAt xs) standard _).mp ((joint105 ..).mp all)
  have hk := w lowerK (.head _)
  have hd := w lowerDebt (.tail _ (.head _))
  have ht := w changed (.tail _ (.tail _ (.head _)))
  change decide (50 ≤ u.version.1 ∧ u.version.1 ≤ 150) = true at hk
  change decide (350 ≤ awardDue decrease 500 u.version.1 ∧ awardDue decrease 500 u.version.1 ≤ 500) = true at hd
  change decide (u.answer.category = BookEarlySale.Stage.revise) = true at ht
  have k := of_decide_eq_true hk
  have d := of_decide_eq_true hd
  rw [BookEarlySale.due_eq,show BookEarlySale.junior decrease 500 = 500 from rfl] at d
  have eq : u.version.1 = 50 := by omega
  have g := ((refined105 ..).mp x.1.2).2.2.1
  change BookEarlySale.decideAward decrease 500 u.version.1 = some u.answer.category at g
  rw [eq,of_decide_eq_true ht] at g
  have no : BookEarlySale.decideAward decrease 500 50 = some .unchanged := rfl
  rw [no] at g
  contradiction

def subsetCase := caseAt ([0,50,150].map fun k => (k,message BookLodgeScale.equal .first (some true)))

theorem embed (c : Context) (u : Outcome) (x : possible subsetCase c u) :
    possible full c u := by
  have mem := x.1.1
  simp only [subsetCase,caseAt,List.map] at mem
  have live : u.version ∈ full.versions := by
    apply (BookLodgeScale.member ..).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e <;> rw [e] <;> exact ⟨by decide,true,rfl⟩
  exact ⟨⟨live,x.1.2⟩,x.2⟩

theorem sharp105 : Compatible (model full three) ∧ ¬ JointlyRealizable (model full three) := by
  have pair : Compatible (model subsetCase three) := (compatible105 ..).mpr (by decide)
  refine ⟨?_,noCommon _⟩
  intro a t i j cl q r x y
  obtain ⟨u,g,v⟩ := pair a t i j cl q r x y
  exact ⟨u,embed _ _ g,v⟩

def correlated := caseAt [(0,BookLodgeScale.equal),(150,BookLodgeScale.equal),
  (50,firstFree),(50,secondFree)]
def floorPrice := Record.band .price 75 150 1
def ceilingPrice := Record.band .price 0 75 1
def four := [lowerK,lowerDebt,floorPrice,ceilingPrice]

theorem linkedFour :
    explain correlated four = some four.reverse := by decide

theorem fourNecessary : triples correlated four ∧ ¬ JointlyRealizable (model correlated four) := by
  have key : ∀ a ∈ baseline correlated :: four, ∀ b ∈ baseline correlated :: four,
      ∀ d ∈ baseline correlated :: four, ∃ q ∈ four.reverse, q ≠ a ∧ q ≠ b ∧ q ≠ d := by
    have checked : (baseline correlated :: four).all (fun a =>
      (baseline correlated :: four).all (fun b =>
        (baseline correlated :: four).all (fun d =>
          four.reverse.any (fun q => decide (q ≠ a ∧ q ≠ b ∧ q ≠ d))))) = true := by decide
    simpa only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq] using checked
  refine ⟨?_,by rw [joint105,linkedFour]; simp⟩
  intro a ma b mb d md
  obtain ⟨q,m,i,j,k⟩ := key a ma b mb d md
  obtain ⟨u,x,w⟩ := (core105 correlated standard _ _ linkedFour).2.2 q m
  have get (r : Record) (p : r ∈ baseline correlated :: four) (n : q ≠ r) :
      accepts correlated r u = true := by
    rcases List.mem_cons.mp p with rfl|p
    · exact baseline105 _ _ _ x.1
    apply w _ _ n.symm
    simp [four] at p ⊢
    rcases p with rfl|rfl|rfl|rfl <;> simp
  rw [joint105,explain105 correlated standard]
  refine ⟨u,x,?_⟩
  intro r mr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mr
  rcases mr with rfl|rfl|rfl
  · exact get _ ma i
  · exact get _ mb j
  exact get _ md k

end Obligations.Audit.BookJointRecords
