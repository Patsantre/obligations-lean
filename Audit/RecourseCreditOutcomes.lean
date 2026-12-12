import Audit.RecourseTiedCredits
import Audit.ChoiceLossBook
import Audit.RecourseAllocation

namespace Obligations.Audit.RecourseCreditOutcomes
open PluralObligation Recourse RecourseTiedCredits

private def union [DecidableEq α] (xs ys : List α) := xs ++ ys.filter (fun v => decide (v ∉ xs))

private theorem union_exact [DecidableEq α] (v : α) (xs ys : List α) :
    v ∈ union xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  by_cases h : v ∈ xs <;> simp [union,ChoiceLossBook.mem_append,List.mem_filter,h]

/-- Вычисляется интересующий суд показатель, а не список всех журналов.
Совпадающие результаты двух возможных продолжений учитываются один раз. -/
def outcomes [DecidableEq α] (read : External n face → α) (b : External n face) :
    List (Receipt n) → List (Receipt n) → List α
  | [],y => [read (applyRows b y)]
  | x,[] => [read (applyRows b x)]
  | r::x,s::y =>
    union (outcomes read (b.post r.1 r.2) x (s::y))
     (outcomes read (b.post s.1 s.2) (r::x) y)
termination_by x y => x.length + y.length

private theorem left_nil (mix : Merge ([] : List α) y z) : z = y := by
  generalize eq : ([] : List α) = xs at mix
  induction mix with
  | done => rfl
  | left => contradiction
  | right _ ih => rw [ih eq]

private theorem right_nil {x z : List α} (mix : Merge x ([] : List α) z) : z = x := by
  generalize eq : ([] : List α) = ys at mix
  induction mix with
  | done => rfl
  | right => contradiction
  | left _ ih => rw [ih eq]

private theorem keep_left (x : List α) : Merge x [] x := by
  induction x with | nil => exact .done | cons r rs ih => exact .left ih

private theorem keep_right (x : List α) : Merge [] x x := by
  induction x with | nil => exact .done | cons r rs ih => exact .right ih

theorem outcomes_exact [DecidableEq α] (read : External n face → α) (b : External n face)
    (x y : List (Receipt n)) (v : α) :
    v ∈ outcomes read b x y ↔ ∃ z, Merge x y z ∧ read (applyRows b z) = v := by
  cases x with
  | nil =>
    rw [outcomes]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun eq => ⟨y,keep_right y,eq.symm⟩,fun ⟨_,mix,eq⟩ => left_nil mix ▸ eq.symm⟩
  | cons r x =>
    cases y with
    | nil =>
      rw [outcomes] <;> try (intro impossible; cases impossible)
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨fun eq => ⟨_,keep_left _,eq.symm⟩,fun ⟨_,mix,eq⟩ => right_nil mix ▸ eq.symm⟩
    | cons s y =>
      rw [outcomes] <;> try (intro impossible; cases impossible)
      rw [union_exact]
      rw [outcomes_exact read (b.post r.1 r.2) x (s::y) v,
        outcomes_exact read (b.post s.1 s.2) (r::x) y v]
      constructor
      · rintro (⟨z,mix,eq⟩ | ⟨z,mix,eq⟩)
        · exact ⟨r::z,.left mix,eq⟩
        · exact ⟨s::z,.right mix,eq⟩
      · rintro ⟨z,mix,eq⟩
        cases mix with
        | left m => exact Or.inl ⟨_,m,eq⟩
        | right m => exact Or.inr ⟨_,m,eq⟩
termination_by x.length + y.length
decreasing_by all_goals simp_wf; omega

open Consistency SolidaryPaymentHistory

/-- Позднейшая трактовка для двух должников. Одна строка содержит остаток
перед внешним кредитором и оба внутренних остатка после возмещений. -/
def position (shares : Division 2 face) (paidBack : Fin 2 → Nat) (b : External 2 face) :=
  (b.remaining,initialExcess b shares 0 - paidBack 0,initialExcess b shares 1 - paidBack 1)

def laterFile (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (receivedBy : Fin 2 → Nat) (rows : List (Receipt 2)) : Assessment (PartialRecourse.File P) Unit :=
  ⟨⟨outside (appendAt h cut rows),h.parties,h.shares,receivedBy⟩,cut,known,()⟩

theorem position_of_witness (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (receivedBy : Fin 2 → Nat) (z : List (Receipt 2)) (o) (w : Composition.Witness (PartialRecourse.model P) (laterFile h cut known receivedBy z) o) :
      (o.1.balance,o.2.due 0,o.2.due 1) =
        position h.shares receivedBy (applyRows (PluralConsistency.ledger (outside h) cut) z) := by
    let history := outside (appendAt h cut z)
    let b := PluralConsistency.ledger history cut
    have parts := (Composition.witness_iff ..).mp w
    have bal : o.1.balance = b.remaining := parts.2.2.trans parts.2.1.1.1
    have due (i : Fin 2) : o.2.due i = initialExcess b h.shares i - receivedBy i := by
      have amount := parts.2.1.1.2.2 i
      have eq := excess_from_other_share history cut h.shares i
      change o.2.due i = h.shares.amount (other i) - b.attributed (other i) - o.2.externalBalance - receivedBy i at amount
      rw [parts.2.1.1.1] at amount
      exact amount.trans (congrArg (· - receivedBy i) eq.symm)
    rw [← book_append,position,bal,due,due]

theorem witnessed_positions (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (clock : known.before cut = false) (grounds : PluralConsistency.applicable h.grounds)
    (receivedBy : Fin 2 → Nat) (x y : List (Receipt 2)) (v : Nat × Nat × Nat) :
    v ∈ outcomes (position h.shares receivedBy) (PluralConsistency.ledger (outside h) cut) x y ↔
      ∃ z, Merge x y z ∧ ∃ o, Composition.Witness (PartialRecourse.model P) (laterFile h cut known receivedBy z) o ∧
        (o.1.balance,o.2.due 0,o.2.due 1) = v := by
  rw [outcomes_exact]
  constructor
  · rintro ⟨z,mix,eq⟩
    obtain ⟨o,w⟩ := PartialRecourse.partial_recourse_joint (laterFile h cut known receivedBy z)
      ((PartialRecourse.same_admissible ..).mpr ⟨clock,grounds⟩)
    exact ⟨z,mix,o,w,(position_of_witness h cut known receivedBy z o w).trans eq⟩
  · rintro ⟨z,mix,o,w,eq⟩
    exact ⟨z,mix,(position_of_witness h cut known receivedBy z o w).symm.trans eq⟩

/-- В обычном полном регрессе запись ведётся по возмещающему лицу.
В частичном регрессе ту же запись видит получивший возмещение плательщик. -/
theorem ordinary_claim_on_same_receipt (h : SolidaryPaymentHistory.History P 2 face)
    (cut known : Surety.Moment) (receivedBy : Fin 2 → Nat) (rows : List (Receipt 2))
    (same : receivedBy h.payer = h.reimbursed (other h.payer))
    (paid : (applyRows (PluralConsistency.ledger (outside h) cut) rows).attributed h.payer = face) :
    let b := PluralConsistency.ledger (outside (appendAt h cut rows)) cut
    afterFullPayment b h.shares h.parties id h.payer (other h.payer) .ordinary
        (h.reimbursed (other h.payer)) =
      .ok (betweenTwo b h.shares h.parties id h.payer (other h.payer) (receivedBy h.payer)) := by
  dsimp only
  rw [same]
  apply PartialRecourse.ordinary_full_agreement (laterFile h cut known receivedBy rows).history cut
  change (PluralConsistency.ledger (outside (appendAt h cut rows)) cut).attributed h.payer = face
  rwa [book_append]

open RecourseAllocation.Reimbursement (Transfer atCut)

/-- Обе трактовки читают один реестр внутренних переводов на дату среза.
Для полного регресса выбирается строка получателя, для позднейшей
трактовки — запись от второго участника в строке каждого получателя. -/
def fullFile (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (refunds : List (Transfer 2 2)) (rows : List (Receipt 2)) :
    Assessment (SolidaryPaymentHistory.History P 2 face) Unit :=
  ⟨{appendAt h cut rows with recovery := .ordinary, reimbursed := atCut refunds cut h.payer},cut,known,()⟩

def received (refunds : List (Transfer 2 2)) (cut : Surety.Moment) (i : Fin 2) :=
  atCut refunds cut i (other i)

theorem dated_witnesses (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (clock : known.before cut = false) (mature : cut.before h.paymentDay = false)
    (grounds : PluralConsistency.applicable h.grounds)
    (refunds : List (Transfer 2 2)) (rows : List (Receipt 2))
    (full : RecourseTiedCredits.full (PluralConsistency.ledger (outside h) cut) h.payer rows) :
    let a := fullFile h cut known refunds rows
    let l := laterFile h cut known (received refunds cut) rows
    (∃ x, Composition.Witness pairModel a x) ∧ (∃ y, Composition.Witness (PartialRecourse.model P) l y) ∧
      ∀ x y, Composition.Witness pairModel a x → Composition.Witness (PartialRecourse.model P) l y →
      x.1.balance = y.1.balance ∧ x.2.internalBalance (other h.payer) = some (y.2.due h.payer) := by
  intro a l
  let b := PluralConsistency.ledger (outside (appendAt h cut rows)) cut
  have bal : b.remaining = 0 := by simpa only [b,book_append] using full.1
  have paid : b.attributed h.payer = face := by simpa only [b,book_append] using full.2
  have valid : pairModel.admissible a := ⟨⟨clock,grounds⟩,clock,mature⟩
  refine ⟨(witness_iff_paid a valid).mpr ⟨bal,paid⟩,PartialRecourse.partial_recourse_joint l
    ((PartialRecourse.same_admissible l).mpr ⟨clock,grounds⟩),?_⟩
  intro x y wx wy
  have old := (Composition.witness_iff ..).mp wx
  have new := (Composition.witness_iff ..).mp wy
  have amount := new.2.1.1.2.2 h.payer
  have eq := excess_from_other_share (outside (appendAt h cut rows)) cut h.shares h.payer
  change y.2.due h.payer = _ - b.attributed (other h.payer) - y.2.externalBalance - received refunds cut h.payer at amount
  rw [new.2.1.1.1] at amount
  change initialExcess b h.shares h.payer = _ at eq
  have due : y.2.due h.payer = initialExcess b h.shares h.payer - received refunds cut h.payer :=
    amount.trans (congrArg (· - received refunds cut h.payer) eq.symm)
  have shares := (pair_sum h.shares.amount h.payer).trans h.shares.covers
  have excess : initialExcess b h.shares h.payer = h.shares.amount (other h.payer) := by
    unfold initialExcess
    rw [paid]
    omega
  rw [excess] at due
  refine ⟨old.2.2.2.1.trans (new.2.1.1.1.symm.trans new.2.2.symm),?_⟩
  rw [due]
  have ix := old.2.1.1.2.2.2.1 (other h.payer)
  rw [RecourseConsistency.scheduled_eq] at ix
  change x.2.internalBalance (other h.payer) =
    ((Recovery.ordinary (shares := h.shares) (payer := h.payer)).gross (other h.payer)).map
      (fun v => v - received refunds cut h.payer) at ix
  simpa [Recovery.gross,PartialRecourse.other_distinct] using ix

private def opening : External 2 100 := (Account.start _).post 0 70
private def reports (paidBack : Nat) := outcomes
  (position (Division.equal 2 50) (fun i => if i = 0 then paidBack else 0))
  opening [(0,10),(0,20)] [(1,15)]

example : reports 0 = [(0,50,0),(0,35,0)] ∧ reports 6 = [(0,44,0),(0,29,0)] ∧
    (0,40,0) ∉ reports 0 := by decide

private def parties : Parties (Option (Fin 2)) 2 :=
  ⟨by decide,some,fun _ _ => Option.some.inj,none,fun _ => by simp⟩

example :
    let b := applyRows opening [(0,10),(0,20),(1,15)]
    let paidBy := fun i : Fin 2 => if i = 1 then 6 else 0
    let receivedBy := fun i : Fin 2 => if i = 0 then 6 else 0
    let claim := some (⟨some 1,some 0,.perform 44⟩ : Obligation (Option (Fin 2)) Nat)
    afterFullPayment b (Division.equal 2 50) parties id 0 1 .ordinary (paidBy 1) = .ok claim ∧
      betweenTwo b (Division.equal 2 50) parties id 0 1 (receivedBy 0) = claim ∧
      betweenTwo b (Division.equal 2 50) parties id 0 1 (paidBy 0) ≠ claim := by
  exact ⟨rfl,rfl,fun eq => by cases eq⟩

example :
    let transfers : List (Transfer 2 2) := [⟨0,1,6,⟨1,0⟩⟩,⟨0,1,4,⟨1,1⟩⟩]
    received transfers ⟨0,0⟩ 0 = 0 ∧ received transfers ⟨1,0⟩ 0 = 6 ∧
      received transfers ⟨1,1⟩ 0 = 10 ∧ received transfers ⟨1,1⟩ 1 = 0 := by decide

end Obligations.Audit.RecourseCreditOutcomes
