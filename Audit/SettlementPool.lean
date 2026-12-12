import Audit.SettlementDocuments
import Audit.MultipleSureties

namespace Obligations.Audit.SettlementPool
open Consistency Composition SettlementBook SettlementSecurity MultipleSureties
open SettlementPaths
open PaymentSuretyBook (History Outcome)

variable {I K P : Type} [DecidableEq I]

/-- Новые записи добавляются в начало выписки. Разбор идёт от ранних к
поздним, поэтому повторная копия не меняет очередь поручителей. -/
def payments : List (Entry I) → List (Payment I)
  | [] => []
  | p :: ps =>
    if (ps.map Entry.receipt).any (fun q => q.id == p.receipt.id) then payments ps
    else payments ps ++ [⟨p.claim,0,p.receipt.cash⟩]

theorem append (f : α → Nat) (xs : List α) (x : α) :
    total f (xs ++ [x]) = total f xs + f x := by
  induction xs <;> simp_all [total,Nat.add_assoc]

theorem amounts (ps : List (Entry I)) (ok : Consistent ps) :
    total Payment.cash (payments ps) = bank ps ∧ total Payment.debtor (payments ps) = 0 ∧
    ∀ i, offered (payments ps) i = cash ps i := by
  induction ps with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨money,zero,all⟩ := ih (fun x hx y hy => ok x (.tail _ hx) y (.tail _ hy))
    rw [payments,update _ _ ok]
    have eq : bank (p :: ps) = bank ps + increment p ps := rfl
    rw [eq]
    unfold increment
    split
    · exact ⟨money,zero,fun i => by simp [all]⟩
    · refine ⟨by rw [append,money],by rw [append,zero]; rfl,?_⟩
      intro i
      unfold offered byPayer at *
      rw [append,all]

def rows (b : Nat) (room : I → Nat) (ps : List (Entry I)) :=
  MultipleSureties.journal b room (payments ps)

theorem noDebtor (b : Nat) (room : I → Nat) (ps : List (Payment I))
    (h : total Payment.debtor ps = 0) :
    total Row.fromDebtor (MultipleSureties.journal b room ps) = 0 := by
  induction ps generalizing b room with
  | nil => rfl
  | cons p ps ih =>
    rw [total] at h
    rw [MultipleSureties.journal,total,ih _ _ (by omega)]
    change min b p.debtor + 0 = 0
    omega

def Balanced (b : Nat) (room : I → Nat) (ps : List (Entry I)) (rs : List (Row I)) :=
  total Row.credit rs + left b rs = b ∧
  total Row.credit rs + total Row.extra rs = bank ps ∧
  (∀ i, paid rs i ≤ min (room i) (cash ps i)) ∧
  (0 < left b rs → ∀ i, paid rs i = min (room i) (cash ps i))

theorem balance (b : Nat) (room : I → Nat) (ps : List (Entry I)) (ok : Consistent ps) :
    Balanced b room ps (rows b room ps) := by
  obtain ⟨money,zero,all⟩ := amounts ps ok
  have data := balanced b room (payments ps)
  simp only [noDebtor b room _ zero,zero,money,all,Nat.zero_add] at data
  exact ⟨data.1,data.2.1,data.2.2.1,fun h => (data.2.2.2 h).2⟩

def Supported (t : Date) (r : Row I) :=
  Witness SuretyConsistency.repeatModel ⟨r.question,t.cut,t.knownThrough,()⟩ r.split ∧
  Witness PaymentConsistency.distribution (pay r.question.afterDebtor t r.credit)
    (shares r.question.afterDebtor r.question.cash) ∧
  Witness PaymentDischargeConsistency.settlement (pay r.question.afterDebtor t r.question.cash)
    (settled r.question.afterDebtor r.question.cash)

theorem supported (b : Nat) (room : I → Nat) (ps : List (Entry I))
    (t : Date) (clock : t.knownThrough.before t.cut = false) :
    ∀ r ∈ rows b room ps, Supported t r := by
  intro r mem
  have ord := ordered b room (payments ps) r mem
  obtain ⟨s,w⟩ := SuretyConsistency.repeat_realizable ⟨r.question,t.cut,t.knownThrough,()⟩ ord
  have eq : s = r.split := (SuretyConsistency.repeat_iff _ ord _).mp w.1
  exact ⟨eq ▸ w,dist _ _ _ clock,SettlementPaths.final _ _ _ clock⟩

structure Cover (K P : Type) where
  terms : Surety.Terms K P
  demand : Surety.DemandFacts
  hearing : Option (Surety.Hearing K P)
  bounds : SuretyConsistency.FilingBounds

variable [DecidableEq K] [DecidableEq P]
  (a : Assessment (History K P) Unit) (ns : SettlementDocuments.Numbers)
  (ps : List (Entry I)) (covers : I → Cover K P) (is : List I) (k : I → Nat)

def posted (es : List PaymentSuretyReplay.Entry) :=
  PaymentSuretyHistory.withPostings a.history.file a.history.other
    (es.map PaymentSuretyReplay.Entry.toPosting)

def collectible (es : List PaymentSuretyReplay.Entry) (c : Cover K P) :=
  let f := {posted a es with terms := c.terms}
  f.collectiblePrincipal a.cut.day c.demand c.hearing .securedFirstByAgreement

def room (i : I) := choose (covers i).bounds (k i)

def limits (es : List PaymentSuretyReplay.Entry) :=
  ∀ i, (covers i).bounds.lower ≤ (covers i).bounds.upper ∧
    collectible a es (covers i) = .ok (covers i).bounds.collectible ∧
    ∀ j, (covers j).terms.id = (covers i).terms.id → j = i

def checkLimits (es : List PaymentSuretyReplay.Entry) :=
  is.all fun i =>
    decide ((covers i).bounds.lower ≤ (covers i).bounds.upper) &&
    (match collectible a es (covers i) with
      | .ok cap => decide (cap = (covers i).bounds.collectible)
      | .error _ => false) &&
    is.all fun j => decide ((covers j).terms.id = (covers i).terms.id → j = i)

theorem limits_iff (roster : Roster is) (es : List PaymentSuretyReplay.Entry) :
    checkLimits a covers is es = true ↔ limits a covers es := by
  have every (f : I → Bool) : is.all f = true ↔ ∀ i, f i = true :=
    ⟨fun h i => List.all_eq_true.mp h i (SettlementBook.covers is roster i),
      fun h => List.all_eq_true.mpr (fun i _ => h i)⟩
  simp only [checkLimits,every,Bool.and_eq_true,decide_eq_true_eq,limits,and_assoc]
  apply forall_congr'
  intro i
  cases collectible a es (covers i) <;> simp

def Clean := SettlementDocuments.Fresh a ns ps ∧ Consistent ps ∧
  a.knownThrough.before a.cut = false ∧ a.history.other.id ≠ a.history.file.loan.id

def cleanCheck :=
  SettlementDocuments.check a ns ps && SettlementBook.check ps &&
    !a.knownThrough.before a.cut && decide (a.history.other.id ≠ a.history.file.loan.id)

theorem clean_iff : cleanCheck a ns ps = true ↔ Clean a ns ps := by
  simp [cleanCheck,Clean,SettlementDocuments.check_iff,SettlementBook.check_iff,and_assoc]

def opening (es : List PaymentSuretyReplay.Entry) := principal (posted a es) a.cut.day

def execute : Option (List (Row I)) :=
  if cleanCheck a ns ps then
    match SettlementSecurity.journal a with
    | .error _ => none
    | .ok es => if checkLimits a covers is es then some (rows (opening a es) (room covers k) ps) else none
  else none

def Joint (loan : Outcome) (rs : List (Row I)) :=
  let b := opening a loan.entries
  Clean a ns ps ∧ Witness (PaymentSuretyBook.model K P) a loan ∧
  limits a covers loan.entries ∧ rs = rows b (room covers k) ps ∧
  Balanced b (room covers k) ps rs ∧
  (∀ r ∈ rs, Supported (date a) r) ∧
  ∀ i, Witness SuretyConsistency.filingModel
    ⟨(covers i).bounds,a.cut,a.knownThrough,()⟩ (room covers k i) ∧
    room covers k i ≤ b

theorem limitWitness (es : List PaymentSuretyReplay.Entry) (ok : limits a covers es) (i : I) :
    Witness SuretyConsistency.filingModel
      ⟨(covers i).bounds,a.cut,a.knownThrough,()⟩ (room covers k i) ∧
    room covers k i ≤ opening a es := by
  have range := (SettlementSecurity.range _ (ok i).1 (room covers k i)).mpr ⟨k i,rfl⟩
  simp only [SettlementReview.fits,decide_eq_true_eq] at range
  obtain ⟨x,w,eq⟩ := (filing_iff (room covers k i) (date a) (covers i).bounds).mpr range
  have same : x = room covers k i := Option.some.inj eq
  have cap := (PaymentSuretyHearing.collectible_bounds
    {posted a es with terms := (covers i).terms} a.cut.day (covers i).demand (covers i).hearing
    (covers i).bounds.collectible (ok i).2.1).2.2
  exact ⟨same ▸ w,Nat.le_trans (Nat.le_trans range.2 (Nat.min_le_left ..)) cap⟩

theorem exact (roster : Roster is) (rs : List (Row I)) :
    execute a ns ps covers is k = some rs ↔ ∃ loan, Joint a ns ps covers k loan rs := by
  constructor
  · intro test
    unfold execute at test
    split at test
    · rename_i clean
      have h := (clean_iff ..).mp clean
      cases run : SettlementSecurity.journal a with
      | error err => rw [run] at test; contradiction
      | ok es =>
        rw [run] at test
        dsimp only at test
        split at test
        · rename_i good
          have ok := (limits_iff a covers is roster es).mp good
          have valid : (PaymentSuretyBook.model K P).admissible a :=
            ⟨h.2.2.1,h.2.2.2,(PaymentSuretyReplay.admissible_iff_trace ..).mpr
              ⟨es,(PaymentSuretyReplay.replay_iff_trace ..).mp run⟩⟩
          obtain ⟨loan,w⟩ := PaymentSuretyBook.book_realizable a valid
          have actual : SettlementSecurity.journal a = .ok loan.entries :=
            (PaymentSuretyReplay.replay_iff_trace ..).mpr w.1.1
          have eq := Except.ok.inj (run.symm.trans actual)
          subst es
          cases test
          exact ⟨loan,h,w,ok,rfl,balance _ _ _ h.2.1,supported _ _ _ _ h.2.2.1,
            limitWitness a covers k _ ok⟩
        · contradiction
    · contradiction
  · rintro ⟨loan,clean,w,ok,rfl,_⟩
    have run : SettlementSecurity.journal a = .ok loan.entries :=
      (PaymentSuretyReplay.replay_iff_trace ..).mpr w.1.1
    simp only [execute,(clean_iff ..).mpr clean,if_true,run,(limits_iff a covers is roster _).mpr ok]

theorem allChoices (clean : Clean a ns ps) (loan : Outcome)
    (w : Witness (PaymentSuretyBook.model K P) a loan) (ok : limits a covers loan.entries) :
    ∀ choices : I → Nat, ∃ rs, Joint a ns ps covers choices loan rs := by
  intro choices
  exact ⟨_,clean,w,ok,rfl,balance _ _ _ clean.2.1,supported _ _ _ _ clean.2.2.1,
    limitWitness a covers choices _ ok⟩

theorem grouped (roster : Roster is) (rs : List (Row I)) :
    sum (paid rs) is = total Row.credit rs := by
  induction rs with
  | nil =>
    clear roster
    induction is with
    | nil => rfl
    | cons i is ih => rw [sum,ih]; rfl
  | cons r rs ih =>
    have eq : paid (r :: rs) = fun i => paid rs i + if r.payment.payer = i then r.credit else 0 := by
      funext i
      exact Nat.add_comm _ _
    rw [eq,SettlementBook.add,roster,Nat.mul_one,ih,total,Nat.add_comm]

theorem sum_le (is : List I) (f g : I → Nat) (le : ∀ i, f i ≤ g i) :
    sum f is ≤ sum g is := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih => exact Nat.add_le_add (le i) ih

theorem strict (j : I) (is : List I) (f g : I → Nat) (le : ∀ i, f i ≤ g i)
    (mem : j ∈ is) (lt : f j < g j) : sum f is < sum g is := by
  induction is with
  | nil => cases mem
  | cons i is ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.add_lt_add_of_lt_of_le lt (sum_le _ _ _ le)
    · exact Nat.add_lt_add_of_le_of_lt (le i) (ih m)

/-- Ровно в этом случае раздельно рассчитанные зачисления могут все
сохраниться при обращении к одному остатку капитала. -/
theorem independent (roster : Roster is) (b : Nat) (cap : I → Nat)
    (rs : List (Row I)) (ok : Balanced b cap ps rs) :
    (∀ i, paid rs i = min (cap i) (cash ps i)) ↔
      sum (fun i => min (cap i) (cash ps i)) is ≤ b := by
  have eq := grouped is roster rs
  obtain ⟨bal,_,le,full⟩ := ok
  constructor
  · intro all
    rw [← funext all,eq]; omega
  · intro within i
    by_cases h : 0 < left b rs
    · exact full h i
    apply Nat.le_antisymm (le i)
    apply Nat.le_of_not_gt
    intro lt
    have lower := strict i is (paid rs) (fun j => min (cap j) (cash ps j)) le
      (SettlementBook.covers is roster i) lt
    omega

def records (i : I) := SettlementReview.Record.filed (covers i).bounds
def choices (i : I) := some (room covers k i)

theorem comparison (roster : Roster is) (loan : Outcome) (rs : List (Row I))
    (ok : Joint a ns ps covers k loan rs) :
    (∃ o, Witness (SettlementBook.model (records covers) is ps (choices covers k)) (date a) o ∧
      ∀ i, (o i).1 .credited = some (paid rs i)) ↔
      sum (fun i => min (room covers k i) (cash ps i)) is ≤ opening a loan.entries := by
  obtain ⟨clean,_,lim,_,bal,_⟩ := ok
  have line (o) (w : Witness (SettlementBook.model (records covers) is ps (choices covers k)) (date a) o)
      (i) : (o i).1 .credited = some (min (room covers k i) (cash ps i)) := by
    have item := ((assemble _ _ _ _ roster (date a) o).mp w).2 i
    rw [exactLedger _ _ _ _ _ item,Nat.min_comm]
    rfl
  rw [← independent ps is roster _ _ rs bal]
  constructor
  · rintro ⟨o,w,eq⟩ i
    exact Option.some.inj ((eq i).symm.trans (line o w i))
  · intro same
    have test : audit (records covers) is ps (choices covers k) (date a) = true := by
      rw [audit,Bool.and_eq_true,SettlementBook.check_iff,List.all_eq_true]
      refine ⟨clean.2.1,?_⟩
      intro i _
      rw [Bool.and_eq_true]
      constructor
      · exact (SettlementReview.eligible_iff ..).mpr ⟨clean.2.2.1,(lim i).1⟩
      · exact (SettlementSecurity.range _ (lim i).1 _).mpr ⟨k i,rfl⟩
    obtain ⟨o,w⟩ := ((audit_iff _ _ _ _ roster (date a)).mp test).2
    exact ⟨o,w,fun i => (line o w i).trans (congrArg some (same i).symm)⟩

abbrev Result (I : Type) := Outcome × List (Row I)

def parts : Option I → Family.Part (History K P) Unit (Result I)
  | none => Family.part (PaymentSuretyBook.model K P) Projection.identity Prod.fst
  | some i => Family.part SuretyConsistency.filingModel
      ⟨fun _ => (covers i).bounds,id⟩ (fun _ => room covers k i)

def domain :=
  Clean a ns ps ∧ (PaymentSuretyBook.model K P).admissible a ∧
  ∃ es, SettlementSecurity.journal a = .ok es ∧ limits a covers es

def possible (o : Result I) :=
  let b := opening a o.1.entries
  o.2 = rows b (room covers k) ps ∧ Balanced b (room covers k) ps o.2 ∧
  (∀ r ∈ o.2, Supported (date a) r) ∧ ∀ i, room covers k i ≤ b

def model := Family.model (parts covers k) (fun t => domain t ns ps covers)
  (fun t => possible t ps covers k)

theorem witness (loan : Outcome) (rs : List (Row I)) (ok : Joint a ns ps covers k loan rs) :
    Witness (model ns ps covers k) a (loan,rs) := by
  obtain ⟨_,w,_,eq,bal,steps,all⟩ := ok
  apply (Family.witness_iff ..).mpr
  refine ⟨⟨eq,bal,steps,fun i => (all i).2⟩,?_⟩
  intro i _
  cases i with
  | none => exact w
  | some i => exact (all i).1

theorem realizable : JointlyRealizable (model ns ps covers k) := by
  rintro t ⟨clean,valid,es,run,good⟩
  obtain ⟨loan,w⟩ := PaymentSuretyBook.book_realizable t valid
  have actual : SettlementSecurity.journal t = .ok loan.entries :=
    (PaymentSuretyReplay.replay_iff_trace ..).mpr w.1.1
  cases Except.ok.inj (run.symm.trans actual)
  obtain ⟨rs,j⟩ := allChoices t ns ps covers clean loan w good k
  exact ⟨(loan,rs),witness t ns ps covers k loan rs j⟩

theorem execute_iff (roster : Roster is) (rs : List (Row I)) :
    execute a ns ps covers is k = some rs ↔ (model ns ps covers k).admissible a ∧
      ∃ loan, Witness (model ns ps covers k) a (loan,rs) := by
  rw [SettlementPool.exact a ns ps covers is k roster]
  constructor
  · rintro ⟨loan,h⟩
    have clean := h.1
    have tr := h.2.1.1.1
    exact ⟨⟨clean,⟨clean.2.2.1,clean.2.2.2,
      (PaymentSuretyReplay.admissible_iff_trace ..).mpr ⟨loan.entries,tr⟩⟩,
      loan.entries,(PaymentSuretyReplay.replay_iff_trace ..).mpr tr,h.2.2.1⟩,
      loan,witness a ns ps covers k loan rs h⟩
  · rintro ⟨⟨clean,_,es,run,good⟩,loan,w⟩
    obtain ⟨p,partsOk⟩ := (Family.witness_iff ..).mp w
    have u : Witness (PaymentSuretyBook.model K P) a loan := partsOk none trivial
    have actual : SettlementSecurity.journal a = .ok loan.entries :=
      (PaymentSuretyReplay.replay_iff_trace ..).mpr u.1.1
    cases Except.ok.inj (run.symm.trans actual)
    exact ⟨loan,clean,u,good,p.1,p.2.1,p.2.2.1,fun i => ⟨partsOk (some i) trivial,p.2.2.2 i⟩⟩

end Obligations.Audit.SettlementPool
