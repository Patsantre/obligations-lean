import Audit.BookPartRegisterShared
namespace Obligations.Audit.BookPartRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

def check := BookActRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => fits (basis w) w.2 && matchesAll 500 (mode (basis x) x.2) x.2.later (mode (basis w) w.2) w.2.later

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookActRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,result,finiteExact]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookActRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩

def short (x w : Case) :=
  ∀ ss : List Step, ss.length ≤ 2 →
    result (basis x) x.2 ss = result (basis w) w.2 ss

theorem shortExact (x w : Case) :
    short x w ↔ result (basis x) x.2 = result (basis w) w.2 := by
  unfold short result
  rw [twoSteps,finiteExact,matchesExact]

theorem two105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
      BookActRegister.shared part objected intact yes seq delta f g a m mail gs x.1
        (xs.map Prod.fst) detail prices limit ∧
      ∀ w ∈ x :: xs, fits (basis w) w.2 = true ∧ short x w := by
  simp only [together105,shortExact]

def complaint (r : Report) (prior : List Step) (s : Step) :=
  ∃ pre m, r (prior ++ [s]) = pre ++ [(Finding.must,m)] ∧ s.accepted = false

theorem appendTrace (a : Bool) (p : Policy) (n : Nat) (l r : List Step) :
    trace a p n (l ++ r) = trace a p n l ++ trace a p (closing n l) r := by
  induction l generalizing n with
  | nil => rfl
  | cons s l ih => simp [trace,closing,ih]

theorem complaintExact (a : Bool) (p : Policy) (n : Nat) (l : List Step) (s : Step) :
    complaint (trace a p n) l s ↔
    s.accepted = false ∧ a = true ∧ partOf (n - tendered l) s.amount = true ∧
      allows p (n - tendered l) s.amount = true := by
  unfold complaint
  rw [appendTrace,paidOff]
  simp only [trace]
  constructor
  · rintro ⟨pre,m,e,r⟩
    have last := congrArg List.reverse e
    simp [evaluate] at last
    split at last <;> try split at last
    all_goals simp_all
  rintro ⟨r,rfl,u,v⟩
  exact ⟨trace true p n l,remaining (n - tendered l) s,by simp [evaluate,u,v],r⟩

end Obligations.Audit.BookPartRegister
