import Audit.BookTriggerCutsPair
namespace Obligations.Audit.BookTriggerCuts
open PerformanceTerm ConditionalPerformance UnilateralExercise BookTrigger
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} {a : Agreement P A}

open BookLodgeTrace BookLodging BookDepositCuts Deposit

def track (f : File) (price : Nat) (extra : List Trigger) : History :=
  fun t => if amount f t = price then ⟨some f.lodged,none⟩ :: extra else extra

variable (f : File) (price : Nat) (extra : List Trigger) (now last : Nat)

theorem counted :
    byDate (track f price extra now) now last ↔
      (amount f now = price ∧ f.lodged ≤ now ∧ f.lodged ≤ last) ∨ byDate extra now last := by
  unfold track
  split
  · rename_i h
    have u : Trigger.dateAsOf ⟨some f.lodged,none⟩ now =
        (if f.lodged ≤ now then some f.lodged else none) := rfl
    by_cases t : f.lodged ≤ now <;>
      simp [byDate,List.mem_cons,or_and_right,exists_or,u,t,h]
  simp_all

theorem failed (xs : List Trigger) (fs : List AbsenceFinding) :
    result xs fs now last = .failed ↔ byDate xs now last := by
  rw [result_rule,← earliest_iff]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem identified (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (pos : 0 < f.principal) (inTime : f.lodged ≤ last) (fs : List AbsenceFinding) (k : Nat) :
    BookDepositCuts.first (fun t => f.lodged ≤ t ∧
      result (track f f.principal [] t) fs t last ≠ .failed) k ↔
      (k,Event.refundDebtor) ∈ f.events := by
  rw [← findReturn f q ok pos k]
  have eq (t : Nat) : (f.lodged ≤ t ∧ result (track f f.principal [] t) fs t last ≠ .failed) ↔
      (f.lodged ≤ t ∧ q.credited t = 0) := by
    apply and_congr_right
    intro u
    rw [Ne,failed,counted,credit f q ok t]
    cases e : seen f.events t .refundDebtor <;>
      simp [byDate,u,inTime,amount,e,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]
  simp only [BookDepositCuts.first,eq]

theorem strictGap (xs : History) (x : Claim a) (fs : List AbsenceFinding)
    (ok : succeeds {x with strict := false} xs fs) :
    ¬ succeeds {x with strict := true} xs fs ↔
      byDate (xs (day x)) (day x) x.last ∨ ¬ covers fs (day x) x.last := by
  have h := (enabledExact ..).mp ((keyExact ..).mp ok).1
  obtain ⟨⟨d,u,t⟩,e,l,v,_⟩ := h
  simp only [keyExact,enabledExact,key,day,if_true,true_implies] at *
  simp [u,t,e,l,v]
  by_cases b : byDate (xs d) d x.last <;> simp [b]

end Obligations.Audit.BookTriggerCuts
