import Audit.BookCitationCore
namespace Obligations.Audit.BookCitation
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion BookCell

def receiptAt (xs : Book) (d : Direction) := ∃ r ∈ xs, r.key = d.receipt

def describes (ls : Schedule) (xs other : Book) (d : Direction) (problem : Problem) :=
  match problem with
  | .missingReceipt => ¬receiptAt xs d ∧ ¬receiptAt other d
  | .otherPeriod => ¬receiptAt xs d ∧ receiptAt other d
  | .otherPool => receiptAt xs d ∧ ¬∃ r ∈ xs, refers d r
  | .missingLoss => (∃ r ∈ xs, refers d r) ∧ d.loss ∉ (ls d.pool).keys

theorem issue_exact (ls : Schedule) (xs other : Book) (d : Direction) (problem : Problem) :
    issue ls xs other d = some problem ↔ describes ls xs other d problem := by
  have key : (∃ r ∈ xs, refers d r) → receiptAt xs d :=
    fun ⟨r,m,k,_⟩ => ⟨r,m,k⟩
  simp only [issue,List.any_eq_true,decide_eq_true_eq]
  unfold receiptAt refers at key
  split
  · rename_i e
    have yes := key e
    split <;> cases problem <;> simp_all [describes,refers,receiptAt]
  rename_i no
  split
  · cases problem <;> simp_all [describes,refers,receiptAt]
  split <;> cases problem <;> simp_all [describes,refers,receiptAt]

theorem same_links (ls : Schedule) (xs ys : Book) (h : sameFiles xs ys) (d : Direction) :
    located ls xs d ↔ located ls ys d := by
  unfold sameFiles at h
  simp only [located,h]

theorem not_found (ls : Schedule) (old xs : Book) (ps ns : List Direction) :
    allLinked ls old xs ps ns = false ↔
    (∃ d, d ∈ unresolved ls old xs ps) ∨ (∃ d, d ∈ unresolved ls xs old ns) := by
  simp only [missing_exact]
  have e (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> simp
  rw [e,allLinked,Bool.and_eq_true,linked_exact,linked_exact]
  constructor
  · intro h
    by_cases left : ∃ d ∈ ps, ¬ located ls old d
    · exact .inl left
    right
    apply Classical.byContradiction
    intro right
    exact h ⟨fun d m => Classical.byContradiction (fun n => left ⟨d,m,n⟩),
      fun d m => Classical.byContradiction (fun n => right ⟨d,m,n⟩)⟩
  rintro (⟨d,m,n⟩|⟨d,m,n⟩) h
  · exact n (h.1 _ m)
  exact n (h.2 _ m)

end Obligations.Audit.BookCitation
