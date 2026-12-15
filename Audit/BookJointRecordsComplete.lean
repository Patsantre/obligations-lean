import Audit.BookJointRecordsExamples
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {h : Dossier} {c : Context} {u v : Outcome}
variable {bad qs : List Record} {a b d : Record}

def fiveAtMost (h : Dossier) (qs : List Record) :=
  ∀ a ∈ baseline h :: qs, ∀ b ∈ baseline h :: qs, ∀ d ∈ baseline h :: qs,
    ∀ x ∈ baseline h :: qs, ∀ y ∈ baseline h :: qs,
    JointlyRealizable (model h [a,b,d,x,y])

theorem five105 : JointlyRealizable (model h qs) ↔ fiveAtMost h qs := by
  constructor
  · intro all a ma b mb d md x mx y my
    obtain ⟨u,g,w⟩ := (explain105 h standard _).mp ((joint105 ..).mp all)
    rw [joint105,explain105 h standard]
    refine ⟨u,g,?_⟩
    intro r m
    have hit : r ∈ baseline h :: qs := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> assumption
    rcases List.mem_cons.mp hit with rfl|k
    · exact baseline105 _ _ _ g.1
    exact w _ k
  intro all
  have smaller : triples h qs := by
    intro a ma b mb d md
    obtain ⟨u,g,w⟩ := (explain105 h standard _).mp ((joint105 ..).mp (all _ ma _ mb _ md _ ma _ mb))
    rw [joint105,explain105 h standard]
    refine ⟨u,g,?_⟩
    intro r m
    apply w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
    rcases m with rfl|rfl|rfl <;> simp
  rw [joint105]
  cases e : explain h qs with
  | none => rfl
  | some bad =>
    obtain ⟨sub,fail,need⟩ := core105 h standard qs bad e
    have g : Conflict h standard bad := ⟨fail,need⟩
    obtain ⟨a,ma,b,mb,d,md,left⟩ := g.creditCover sub smaller
    obtain ⟨x,mx,y,my,right⟩ := twoNames (fun r => r ∈ bad ∧ moneySide r = true) (baseline h)
      (fun r m => sub r m.1) (fun _ _ _ i j k => g.twoMoney i.1 j.1 k.1 i.2 j.2 k.2)
    obtain ⟨u,yes,test⟩ := (explain105 h standard _).mp ((joint105 ..).mp (all _ ma _ mb _ md _ mx _ my))
    apply False.elim
    apply fail
    refine ⟨u,yes,?_⟩
    intro r m
    apply test
    by_cases side : moneySide r = true
    · rcases right r ⟨m,side⟩ with rfl|rfl <;> simp
    rcases left r m side with rfl|rfl|rfl <;> simp

def fiveCases := caseAt [(48,BookLodgeScale.equal),(52,BookLodgeScale.equal),
  (50,BookLodgeScale.equal),(49,firstFree),(51,secondFree)]

def five := [Record.credit 49 150, Record.remaining 349 500,changed,floorPrice,ceilingPrice]

theorem linkedFive : explain fiveCases five = some five.reverse := by decide

def fourAtMost (h : Dossier) (qs : List Record) :=
  ∀ a ∈ baseline h :: qs, ∀ b ∈ baseline h :: qs, ∀ d ∈ baseline h :: qs,
    ∀ x ∈ baseline h :: qs, JointlyRealizable (model h [a,b,d,x])

set_option maxHeartbeats 12000000 in
theorem sharpFive105 :
    fourAtMost fiveCases five ∧ ¬ JointlyRealizable (model fiveCases five) := by
  let testRows := baseline fiveCases :: five
  have key : ∀ a ∈ testRows, ∀ b ∈ testRows, ∀ d ∈ testRows, ∀ e ∈ testRows,
      ∃ q ∈ five.reverse, q ≠ a ∧ q ≠ b ∧ q ≠ d ∧ q ≠ e := by
    have checked : testRows.all (fun a => testRows.all (fun b => testRows.all (fun d => testRows.all (fun e =>
          five.reverse.any (fun q => decide (q ≠ a ∧ q ≠ b ∧ q ≠ d ∧ q ≠ e)))))) = true := by
      dsimp only [testRows]
      decide
    simpa only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq] using checked
  refine ⟨?_,by rw [joint105,linkedFive]; simp⟩
  intro a ma b mb d md e me
  obtain ⟨q,m,i,j,k,l⟩ := key a ma b mb d md e me
  obtain ⟨u,x,w⟩ := (core105 fiveCases standard _ _ linkedFive).2.2 q m
  have get (r : Record) (p : r ∈ testRows) (n : q ≠ r) :
      accepts fiveCases r u = true := by
    rcases List.mem_cons.mp p with rfl|p
    · exact baseline105 _ _ _ x.1
    apply w _ _ n.symm
    simp [five] at p ⊢
    rcases p with rfl|rfl|rfl|rfl|rfl <;> simp
  rw [joint105,explain105 fiveCases standard]
  refine ⟨u,x,?_⟩
  intro r mr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mr
  rcases mr with rfl|rfl|rfl|rfl
  · exact get _ ma i
  · exact get _ mb j
  · exact get _ md k
  exact get _ me l

end Obligations.Audit.BookJointRecords
