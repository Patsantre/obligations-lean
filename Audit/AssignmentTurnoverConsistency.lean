import Obligations.AssignmentSettlement
import Obligations.Consistency
import Audit.DatedObservations
import Audit.PortionPartitionConsistency

namespace Obligations.Audit.AssignmentTurnoverConsistency
open ClaimTransfer Bargain Consistency

/-- Two bounds on the obligation for a receipt, after amounts already handed over.
The optional amount refers to the original receipt, before any handover. -/
structure History (K P I : Type) (face : Nat) where
  file : File K P I
  account : Account K P face
  evidence : List (Attribution K P)
  classified : K → Option Nat

variable [DecidableEq K] [DecidableEq P]

private def supported (h : History K P I face) (known : Surety.Moment) : Prop :=
  ∀ id lot, (id,lot) ∈ h.account.atOld →
    let reports := h.evidence.filter (fun e => e.deal == h.file.proposal.id && e.right == h.file.claim.id &&
      e.receipt == id && e.collector == h.file.claim.creditor && e.beneficiary == h.file.proposal.move.toParty &&
      !known.before e.knownOn)
    (reports.map Attribution.qualified).eraseDups = (h.classified id).toList ∧
    ∀ n, h.classified id = some n → n ≤ lot.possibleAssigned

private def remaining (rule : CollectionRule) (lot : AtOld) (classified : Nat) : Nat :=
  rule.share (lot.credited + lot.handedFromCredited + classified) -
    (lot.handedFromCredited + lot.handedFromMisdirected)

private def totals (rule : CollectionRule) (classify : K → Option Nat) :
    List (K × AtOld) → Turnover
  | [] => {}
  | (id,lot) :: tail =>
    let rest := totals rule classify tail
    ⟨remaining rule lot ((classify id).getD 0) + rest.least,
     remaining rule lot ((classify id).getD lot.possibleAssigned) + rest.most,
     lot.forwarded + rest.handed⟩

def combine (t u : Turnover) : Turnover :=
  ⟨t.least+u.least,t.most+u.most,t.handed+u.handed⟩

theorem turnover_result (h : History K P I face) (known : Surety.Moment) (ok : supported h known) :
    turnover h.account h.file h.evidence known =
      .ok (totals h.file.collectionRule h.classified h.account.atOld) := by
  unfold turnover
  generalize eq : h.account.atOld = rows
  have rec (xs : List (K × AtOld)) (mem : ∀ x ∈ xs, x ∈ h.account.atOld) (t : Turnover) :
      xs.foldlM (fun acc (id,lot) => acc.addLot h.file.collectionRule h.file.proposal.id h.file.claim.id
        id h.file.claim.creditor h.file.proposal.move.toParty lot h.evidence known) t =
      .ok (combine t (totals h.file.collectionRule h.classified xs)) := by
    induction xs generalizing t with
    | nil => simp [totals,combine,pure,Except.pure]
    | cons x xs ih =>
      obtain ⟨id,lot⟩ := x
      obtain ⟨reports,bounded⟩ := ok id lot (mem _ (by simp))
      have tail := ih (fun x hx => mem x (by simp [hx]))
      simp only [List.foldlM_cons]
      have step : t.addLot h.file.collectionRule h.file.proposal.id h.file.claim.id id h.file.claim.creditor
          h.file.proposal.move.toParty lot h.evidence known =
          .ok (combine t (totals h.file.collectionRule h.classified [(id,lot)])) := by
        cases val : h.classified id with
        | none =>
          simp [Turnover.addLot,reports,val,bind,Except.bind,pure,Except.pure,combine,totals,remaining,AtOld.owed,AtOld.forwarded]
        | some n =>
          have bound := bounded n val
          simp [Turnover.addLot,reports,val,Nat.not_lt.mpr bound,bind,Except.bind,pure,Except.pure,
            combine,totals,remaining,AtOld.owed,AtOld.forwarded]
      simp only [step, bind, Except.bind, tail]
      simp [combine,totals,Nat.add_assoc]
  simpa [combine] using rec rows (by intro x hx; simpa [eq] using hx) {}

/-- The accounting bounds are ordered even when some receipts are unclassified. -/
private theorem share_mono (r : CollectionRule) {a b : Nat} (le : a ≤ b) : r.share a ≤ r.share b := by
  cases r with
  | all => exact le
  | retain => exact Nat.le_refl _
  | deduct _ => exact Nat.sub_le_sub_right le _
  | fraction n d positive _ =>
    unfold CollectionRule.share
    have h := Nat.mul_le_mul_right n le
    exact (Nat.le_div_iff_mul_le positive).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) h)

private theorem ordered (r : CollectionRule) (f : K → Option Nat) (xs : List (K × AtOld)) :
    (totals r f xs).least ≤ (totals r f xs).most := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨id,lot⟩ := x
    apply Nat.add_le_add _ ih
    apply Nat.sub_le_sub_right
    apply share_mono
    apply Nat.add_le_add_left
    cases f id <;> simp

private theorem share_step (r : CollectionRule) (a : Nat) : r.share (a+1) ≤ r.share a + 1 := by
  cases r with
  | all => exact Nat.le_refl _
  | retain => exact Nat.zero_le _
  | deduct _ => simp only [CollectionRule.share]; omega
  | fraction n d positive within =>
    simp only [CollectionRule.share,Nat.add_mul,Nat.one_mul]
    change _ ≤ (a*n/d).succ
    rw [← Nat.add_div_right (a*n) positive]
    exact (Nat.le_div_iff_mul_le positive).mpr
      (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_left within _))

private theorem remaining_mono (r : CollectionRule) (lot : AtOld) {a b : Nat} (le : a ≤ b) :
    remaining r lot a ≤ remaining r lot b :=
  Nat.sub_le_sub_right (share_mono r (Nat.add_le_add_left le _)) _

private theorem remaining_interval (r : CollectionRule) (lot : AtOld) (limit amount : Nat)
    (lo : remaining r lot 0 ≤ amount) (hi : amount ≤ remaining r lot limit) :
    ∃ q, q ≤ limit ∧ remaining r lot q = amount := by
  induction limit with
  | zero => exact ⟨0,Nat.le_refl _,Nat.le_antisymm lo hi⟩
  | succ limit ih =>
    by_cases inside : amount ≤ remaining r lot limit
    · obtain ⟨q,bound,eq⟩ := ih inside
      exact ⟨q,Nat.le_trans bound (Nat.le_succ _),eq⟩
    · refine ⟨limit+1,Nat.le_refl _,?_⟩
      have step := share_step r (lot.credited + lot.handedFromCredited + limit)
      simp only [remaining,← Nat.add_assoc] at hi inside ⊢
      omega

/-- Возможная сумма по журналу. Для каждой записи сохраняется установленная
принадлежность либо выбирается допустимая часть неклассифицированной суммы. -/
inductive PossibleBalance (rule : CollectionRule) (classify : K → Option Nat) :
    List (K × AtOld) → Nat → Prop where
  | empty : PossibleBalance rule classify [] 0
  | receipt {id lot rest q total} (bound : q ≤ lot.possibleAssigned)
      (agrees : ∀ n, classify id = some n → q = n) (tail : PossibleBalance rule classify rest total) :
      PossibleBalance rule classify ((id,lot)::rest) (remaining rule lot q + total)

theorem possible_balance_iff (r : CollectionRule) (f : K → Option Nat) (xs : List (K × AtOld)) (n : Nat)
    (valid : ∀ id lot, (id,lot) ∈ xs → ∀ v, f id = some v → v ≤ lot.possibleAssigned) :
    PossibleBalance r f xs n ↔ (totals r f xs).least ≤ n ∧ n ≤ (totals r f xs).most := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · intro h; have : n ≤ 0 := h.2; cases Nat.eq_zero_of_le_zero this; exact .empty
  | cons x xs ih =>
    obtain ⟨id,lot⟩ := x
    have tail := fun n => ih n (fun i l m => valid i l (by simp [m]))
    let lower := (f id).getD 0
    let upper := (f id).getD lot.possibleAssigned
    change _ ↔ remaining r lot lower + _ ≤ n ∧ n ≤ remaining r lot upper + _
    constructor
    · intro h
      cases h with
      | receipt bound agrees rest =>
        obtain ⟨l,u⟩ := (tail _).mp rest
        rename_i q total
        have limits : lower ≤ q ∧ q ≤ upper := by
          cases v : f id with
          | none => exact ⟨by simp [lower,v],by simpa [upper,v] using bound⟩
          | some v' => simp [lower,upper,v,agrees _ v]
        exact ⟨Nat.add_le_add (remaining_mono _ _ limits.1) l,Nat.add_le_add (remaining_mono _ _ limits.2) u⟩
    · intro ⟨l,u⟩
      let part := max (remaining r lot lower) (n - (totals r f xs).most)
      have ord := ordered r f xs
      have bounds : lower ≤ upper := by cases v : f id <;> simp [lower,upper,v]
      have mono := remaining_mono r lot bounds
      have lowerPart : remaining r lot lower ≤ part := Nat.le_max_left _ _
      have upperPart : part ≤ remaining r lot upper := by dsimp [part]; omega
      obtain ⟨q,bound,agrees,eq⟩ : ∃ q, q ≤ lot.possibleAssigned ∧
          (∀ v, f id = some v → q = v) ∧ remaining r lot q = part := by
        cases v : f id with
        | none =>
          simp [lower,upper,v] at lowerPart upperPart
          obtain ⟨q,b,eq⟩ := remaining_interval _ _ _ _ lowerPart upperPart
          exact ⟨q,b,by simp [v],eq⟩
        | some a =>
          simp [lower,upper,v] at lowerPart upperPart
          exact ⟨a,valid _ _ (by simp) _ v,by simp [v],Nat.le_antisymm lowerPart upperPart⟩
      have rest : PossibleBalance r f xs (n-part) := (tail _).mpr (by dsimp [part]; omega)
      have total : remaining r lot q + (n-part) = n := by rw [eq]; dsimp [part]; omega
      exact total ▸ PossibleBalance.receipt bound agrees rest

theorem turnover_exact_range (h : History K P I face) (known : Surety.Moment) (ok : supported h known) :
    ∃ out, turnover h.account h.file h.evidence known = .ok out ∧
      ∀ n, PossibleBalance h.file.collectionRule h.classified h.account.atOld n ↔
        out.least ≤ n ∧ n ≤ out.most := by
  exact ⟨_,turnover_result h known ok,fun n =>
    possible_balance_iff _ _ _ n (fun id lot mem => (ok id lot mem).2)⟩

theorem balance_iff_unique (h : History K P I face) (known : Surety.Moment)
    (ok : supported h known) (amount : Nat) :
    (turnover h.account h.file h.evidence known).bind Turnover.balance = .ok amount ↔
      PossibleBalance h.file.collectionRule h.classified h.account.atOld amount ∧
      ∀ other, PossibleBalance h.file.collectionRule h.classified h.account.atOld other → other = amount := by
  obtain ⟨out,run,range⟩ := turnover_exact_range h known ok
  have computed := turnover_result h known ok
  rw [run] at computed
  cases Except.ok.inj computed
  have order := ordered h.file.collectionRule h.classified h.account.atOld
  simp only [run,Except.bind,Turnover.balance,range]
  constructor
  · intro result
    split at result
    · have eq := Except.ok.inj result
      exact ⟨by omega,fun other bounds => by omega⟩
    · contradiction
  · intro ⟨_,unique⟩
    have low := unique _ ⟨Nat.le_refl _,order⟩
    have high := unique _ ⟨order,Nat.le_refl _⟩
    simp [low,high]

private theorem observed_persists (h : History K P I face) (ev : List (Attribution K P)) (f : K → Option Nat)
    (early late : Surety.Moment) (dates : late.before early = false)
    (kept : ∀ e ∈ h.evidence, e ∈ ev) (first : supported h early)
    (last : supported {h with evidence := ev, classified := f} late)
    (id : K) (lot : AtOld) (member : (id,lot) ∈ h.account.atOld) (n : Nat)
    (found : h.classified id = some n) : f id = some n := by
  let relevant := fun (e : Attribution K P) => e.deal == h.file.proposal.id && e.right == h.file.claim.id &&
    e.receipt == id && e.collector == h.file.claim.creditor && e.beneficiary == h.file.proposal.move.toParty
  let reports := fun (entries : List (Attribution K P)) (cut : Surety.Moment) =>
    (entries.filter (fun e => relevant e && !cut.before e.knownOn)).map Attribution.qualified
  have one : (reports h.evidence early).eraseDups = [n] := by
    simpa [found] using (first id lot member).1
  have two : (reports ev late).eraseDups = (f id).toList := (last id lot member).1
  have listed : n ∈ (reports h.evidence early).eraseDups := by simp [one]
  obtain ⟨e,mem,eq⟩ := List.mem_map.mp ((PortionPartitionConsistency.mem_eraseDups_iff ..).mp listed)
  obtain ⟨src,matchEarly⟩ := List.mem_filter.mp mem
  change (relevant e && !early.before e.knownOn) = true at matchEarly
  simp only [Bool.and_eq_true,Bool.not_eq_true] at matchEarly
  have visible : early.before e.knownOn = false := by simpa using matchEarly.2
  have seen := DatedObservations.le_trans visible dates
  have included : n ∈ reports ev late := List.mem_map.mpr ⟨e,List.mem_filter.mpr
    ⟨kept e src,by simp [matchEarly.1,seen]⟩,eq⟩
  have value := (PortionPartitionConsistency.mem_eraseDups_iff ..).mpr included
  rw [two] at value
  cases v : f id <;> simp_all [Option.toList]

private theorem relax_classification {r : CollectionRule} {early late : K → Option Nat}
    {xs : List (K × AtOld)} {n : Nat} (h : PossibleBalance r late xs n)
    (kept : ∀ id lot, (id,lot) ∈ xs → ∀ v, early id = some v → late id = some v) :
    PossibleBalance r early xs n := by
  induction h with
  | empty => exact .empty
  | receipt bound agrees _ ih =>
    exact .receipt bound (fun v yes => agrees v (kept _ _ (.head _) v yes))
      (ih (fun id lot mem => kept id lot (by simp [mem])))

/-- При пополнении доказательств на неизменном журнале поздняя квалификация
сохраняет установленные суммы. Обе оценки должны допускать согласованные сведения. -/
theorem later_balance_range (h : History K P I face) (ev : List (Attribution K P)) (f : K → Option Nat)
    (early late : Surety.Moment) (dates : late.before early = false)
    (kept : ∀ e ∈ h.evidence, e ∈ ev) (first : supported h early)
    (last : supported {h with evidence := ev, classified := f} late) :
    ∃ a b, turnover h.account h.file h.evidence early = .ok a ∧
      turnover h.account h.file ev late = .ok b ∧
      a.least ≤ b.least ∧ b.least ≤ b.most ∧ b.most ≤ a.most ∧
      (∀ n, a.balance = .ok n → b.balance = .ok n) := by
  let updated := {h with evidence := ev, classified := f}
  let a := totals h.file.collectionRule h.classified h.account.atOld
  let b := totals h.file.collectionRule f h.account.atOld
  have orderedB : b.least ≤ b.most := ordered ..
  have subset (n : Nat) (bounds : b.least ≤ n ∧ n ≤ b.most) : a.least ≤ n ∧ n ≤ a.most := by
    have later := (possible_balance_iff _ _ _ n (fun i l m => (last i l m).2)).mpr bounds
    exact (possible_balance_iff _ _ _ n (fun i l m => (first i l m).2)).mp
      (relax_classification later (observed_persists h ev f early late dates kept first last))
  have lower := (subset _ ⟨Nat.le_refl _,orderedB⟩).1
  have upper := (subset _ ⟨orderedB,Nat.le_refl _⟩).2
  refine ⟨a,b,turnover_result h early first,turnover_result updated late last,lower,orderedB,upper,?_⟩
  intro n eq
  simp only [Turnover.balance] at *
  split at eq
  · have same := Except.ok.inj eq
    have atLow : b.least = n := by omega
    have atHigh : b.most = n := by omega
    simp [atLow,atHigh]
  · contradiction

/-- Effects on the amount in a single receipt under the author's default rule.
Forwarding from either source reduces what remains owed exactly once. -/
theorem forwarded_conservation (lot : AtOld) (n : Nat) (paid : lot.handedFromMisdirected ≤ n) :
    remaining .all lot n + lot.forwarded = lot.credited + lot.handedFromCredited + n := by
  simp only [remaining,CollectionRule.share,AtOld.forwarded]
  omega

/-- Во всём журнале уже переданное и остаток вместе исчерпывают сумму,
полученную в счёт уступленного требования, когда принадлежность установлена. -/
theorem classified_conservation (xs : List (K × AtOld)) (qualified : K → Nat)
    (valid : ∀ id lot, (id,lot) ∈ xs → lot.handedFromMisdirected ≤ qualified id) :
    let out := totals .all (fun id => some (qualified id)) xs
    out.least = out.most ∧ out.least + out.handed =
      xs.foldr (fun entry rest => entry.2.credited + entry.2.handedFromCredited + qualified entry.1 + rest) 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨id,lot⟩ := x
    obtain ⟨eq,total⟩ := ih (fun i l mem => valid i l (by simp [mem]))
    have head := forwarded_conservation lot (qualified id) (valid id lot (by simp))
    simp only [totals,Option.getD_some,List.foldr_cons]
    constructor <;> omega

inductive Conclusion (P A : Type) where
  | account (value : Except Problem Turnover)
  | balance (value : Except Problem Nat)
  | forward (value : Except Problem (Option (Obligation P A)))

/-- Parties and acts in a forwarding order are read directly from the contract.
Only the receipt totals are shared between the three conclusions. -/
def model (K P I A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] (face : Nat) :
    Model (History K P I face) Unit (Book K P I × K) (I × (I → Nat → A)) (Conclusion P A) (P × P × Turnover) where
  admissible a := supported a.history a.knownThrough
  possible a o := let h := a.history
    o.1 = h.file.claim.creditor ∧ o.2.1 = h.file.proposal.move.toParty ∧
    o.2.2 = totals h.file.collectionRule h.classified h.account.atOld ∧ o.2.2.least ≤ o.2.2.most
  derives a query claim finding := let h := a.history
    let raw := turnover h.account h.file h.evidence a.knownThrough
    match finding with
    | .account v => v = raw
    | .balance v => v = raw.bind Turnover.balance
    | .forward v => ∃ p, query.1.rightAt query.2 a.cut a.knownThrough = .ok p ∧
        p.collected = raw ∧ query.1.contract.assignor = h.file.claim.creditor ∧
        query.1.contract.assignee = h.file.proposal.move.toParty ∧
        p.item = claim.1 ∧ v = query.1.forwardDuty query.2 a.cut a.knownThrough claim.2
  satisfies out claim finding := let o := out.2.2
    match finding with
    | .account v => v = .ok o
    | .balance v => v = (if o.least = o.most then .ok o.least else .error .classification)
    | .forward v => if o.least = o.most then
        v = .ok (Money.paymentDuty out.1 out.2.1 (claim.2 claim.1) o.least)
      else v = .error .classification
  gap _ _ := False

theorem turnover_realizable [DecidableEq I] : JointlyRealizable (model K P I A face) := by
  intro a valid
  let h := a.history
  let o := totals h.file.collectionRule h.classified h.account.atOld
  have computed : turnover h.account h.file h.evidence a.knownThrough = .ok o := turnover_result h _ valid
  refine ⟨(_,_,o),⟨rfl,rfl,rfl,ordered ..⟩,?_⟩
  intro query claim f rule
  cases f with
  | account v => exact rule.trans computed
  | balance v => rw [rule,computed]; rfl
  | forward v =>
    obtain ⟨p,pos,col,old,newHolder,act,rfl⟩ := rule
    change if o.least = o.most then _ else _
    split <;> rename_i eq
    · simp [Book.forwardDuty,pos,col,computed,Turnover.balance,eq,bind,Except.bind,pure,Except.pure,old,newHolder,act]
    · simp [Book.forwardDuty,pos,col,computed,Turnover.balance,eq,bind,Except.bind,pure,Except.pure]

theorem turnover_compatible [DecidableEq I] : Compatible (model K P I A face) :=
  joint_implies_compatible _ turnover_realizable

end Obligations.Audit.AssignmentTurnoverConsistency
