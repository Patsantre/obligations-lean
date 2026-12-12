import Audit.AssumedSetoffLimitation
import Audit.AssumedDefenceConsistency
import Obligations.DebtAssumptionExamples
import Audit.SetoffTargetBalance

namespace Obligations.Audit.AssumedSetoffBalance
open DebtAssumption PluralObligation Recourse

def extinction (standing : SetoffStanding) (effect : Bool) (principal counter declared : Nat) :=
  if standing = .ownClaim ∧ effect = true then min (min counter declared) principal else 0

/-- Все режимы перевода долга. Из одной успешной проверки на срезе
извлекается одна сумма прекращения для основного и встречного требований. -/
theorem balances [DecidableEq K] [DecidableEq P] [DecidableEq I] (f : File K P I)
    (who : P) (counter : ClaimTransfer.Claim K P I) (declared : Nat) (effect : Bool)
    (cut known : Surety.Moment) (s : Running K P f.debt.claim.quantity) (d : Decision)
    (state : f.atTime cut known = .ok (s,d)) (o : SetoffReview)
    (review : f.setoff who counter declared effect cut known = .ok o) :
    let posted := extinction o.standing effect s.account.remaining counter.quantity declared
    o.principalLeft + posted = s.account.remaining ∧ o.counterLeft + posted = counter.quantity := by
  unfold File.setoff at review
  simp only [state,bind,Except.bind] at review
  generalize (if !(who == f.agreement.ref.original && d.mode.owesOriginal) && !(who == f.agreement.ref.incoming && d.mode.owesIncoming) then SetoffStanding.notADebtor else _) = standing at review
  let amount := min counter.quantity declared
  let member : Fin 2 := if who == f.agreement.ref.incoming && d.mode.owesIncoming then 1 else 0
  have cap : s.account.creditable member amount = min amount s.account.remaining := by
    simp [Account.creditable,Account.claimAmount]
  have conserved := s.account.conserved member amount
  rw [cap] at conserved
  have bound : amount ≤ counter.quantity := Nat.min_le_left ..
  cases standing <;> cases effect <;>
    simp [pure,Except.pure] at review <;> subst o <;> simp [extinction]
  change (s.account.post member amount).remaining + min amount s.account.remaining = _ ∧
    counter.quantity - amount + (amount - s.account.creditable member amount) + min amount s.account.remaining = _
  rw [cap]
  omega

/-- Сверка обеих сумм с проводками по указанному заявлению. -/
theorem posted_iff [DecidableEq K] [DecidableEq P] [DecidableEq I] (f : File K P I)
    (who : P) (counter : ClaimTransfer.Claim K P I) (declared : Nat) (effect : Bool)
    (cut known : Surety.Moment) (s : Running K P f.debt.claim.quantity) (d : Decision)
    (state : f.atTime cut known = .ok (s,d)) (o : SetoffReview)
    (review : f.setoff who counter declared effect cut known = .ok o)
    (r : Setoff.Result P) (id : String) :
    (o.principalLeft + r.applied id = s.account.remaining ∧
      o.counterLeft + r.applied id = counter.quantity) ↔
      r.applied id = extinction o.standing effect s.account.remaining counter.quantity declared := by
  obtain ⟨p,c⟩ := balances f who counter declared effect cut known s d state o review
  constructor
  · intro both
    exact Nat.add_left_cancel (both.1.trans p.symm)
  · rintro eq
    exact eq ▸ ⟨p,c⟩

/-- Две проверяемые книги на общей дате. Восстанавливаем исходный
размер основного требования с учётом всех предыдущих зачислений. -/
theorem whole_journal_iff [DecidableEq K] [DecidableEq P] [DecidableEq I] (f : File K P I)
    (who : P) (counter : ClaimTransfer.Claim K P I) (declared : Nat) (effect : Bool)
    (cut known : Surety.Moment) (s : Running K P f.debt.claim.quantity) (d : Decision)
    (state : f.atTime cut known = .ok (s,d)) (o : SetoffReview)
    (review : f.setoff who counter declared effect cut known = .ok o)
    (r : Setoff.Result P) (id : String) :
    let prior := (AssumedCreditJournal.entries s).foldr (fun row total => row.amount + total) 0
    (prior + o.principalLeft + r.applied id = f.debt.claim.quantity ∧
      o.counterLeft + r.applied id = counter.quantity) ↔
      r.applied id = extinction o.standing effect s.account.remaining counter.quantity declared := by
  intro prior
  have history := AssumedCreditJournal.exported_balance f cut known s d state
  change prior + s.account.remaining = f.debt.claim.quantity at history
  rw [← posted_iff f who counter declared effect cut known s d state o review r id]
  omega

/-- Расчёт с указанием обеих обязанностей. Идентификаторы долга, стороны
и договор основного требования берутся из дела о переводе. -/
theorem target_journal_iff [DecidableEq P] [DecidableEq I] (f : File String P I)
    (who : P) (counter : ClaimTransfer.Claim String P I) (counterContract : String)
    (declared : Nat) (effect : Bool) (cut known : Surety.Moment)
    (s : Running String P f.debt.claim.quantity) (d : Decision)
    (state : f.atTime cut known = .ok (s,d)) (o : SetoffReview)
    (review : f.setoff who counter declared effect cut known = .ok o)
    (book : Discharge.Book String P) (ns : List (Setoff.Notice P)) (r : Setoff.Result P)
    (run : Setoff.evaluate book ns known = .ok r) (id : String) (listed : id ∈ ns.eraseDups.map (·.id))
    (different : counter.id ≠ f.agreement.ref.debt) :
    let a : Discharge.Target String P := ⟨counterContract,counter.id,counter.debtor,counter.creditor⟩
    let p : Discharge.Target String P := ⟨f.agreement.ref.contract,f.agreement.ref.debt,who,f.agreement.ref.creditor⟩
    let prior := (AssumedCreditJournal.entries s).foldr (fun row total => row.amount + total) 0
    let expected := extinction o.standing effect s.account.remaining counter.quantity declared
    (prior + o.principalLeft + r.applied id = f.debt.claim.quantity ∧
      o.counterLeft + r.applied id = counter.quantity ∧
      SetoffTargetBalance.postedTo r id a = r.applied id ∧ SetoffTargetBalance.postedTo r id p = r.applied id) ↔
      (SetoffTargetBalance.postedTo r id a = expected ∧ SetoffTargetBalance.postedTo r id p = expected ∧
        SetoffTargetBalance.elsewhere r id a p = 0) := by
  intro a p prior expected
  have separate : a ≠ p := fun eq => different (congrArg Discharge.Target.duty eq)
  have funds := whole_journal_iff f who counter declared effect cut known s d state o review r id
  have targets := SetoffTargetBalance.accounts_exact book ns known r run id listed a p separate expected
  dsimp only at funds
  change (prior + o.principalLeft + r.applied id = _ ∧ o.counterLeft + r.applied id = _) ↔ r.applied id = expected at funds
  rw [← targets]
  omega

namespace Example
open Discharge

private def file := DebtAssumptionExamples.automobileAssumption .release
private def ref := file.agreement.ref
private def debt : Target String String := ⟨ref.contract,ref.debt,ref.incoming,ref.creditor⟩
private def counter : Target String String := ⟨"возврат","аванс",ref.creditor,ref.incoming⟩
private def day (n : Nat) : Surety.Moment := ⟨n,18⟩
private def duty (k : Target String String) (opens due : Surety.Moment) (amount : Nat)
    (payments : List Delay.Entry) : Duty String String :=
  ⟨{schedule := ⟨⟨k.contract,k.duty,"срок",k.debtor,k.creditor,due⟩,opens,amount,
    [⟨due,amount⟩],payments,day 25⟩},true⟩

private def claim : ClaimTransfer.Claim String String String :=
  ⟨counter.duty,counter.debtor,counter.creditor,file.debt.claim.item,1500,true,.ordinary⟩

private def notice (cap : Nat) : Setoff.Notice String := {
  id := "зачёт после перевода", declarant := ref.incoming, recipient := ref.creditor,
  delivery := .received 22, limit := some cap
  active := ⟨counter,.money claim.item,.dated [⟨⟨22,0⟩,claim.quantity⟩],.whole,.ordinary,.decided false (day 18)⟩
  passive := ⟨debt,.money file.debt.claim.item,.dated [⟨day 20,file.debt.claim.quantity⟩],.whole,.ordinary,.decided false (day 18)⟩ }

private def delivery : Surety.Moment := ⟨22,0⟩

example (cap : Nat) : (notice cap).delivered = some delivery := rfl

private def ledger (f : DebtAssumption.File String String String) (cap : Nat) := do
  let (s,_) ← (f.atTime delivery (day 25)).mapError Sum.inl
  let payments := AssumedCreditJournal.entries s
  let principal := duty debt f.debt.time (day 20) f.debt.claim.quantity payments
  let cross := duty counter (day 18) ⟨22,0⟩ claim.quantity []
  let book : Discharge.Book String String := {duties := [principal,cross]}
  let r ← (Setoff.evaluate book [notice cap] (day 25)).mapError Sum.inr
  let before ← (book.remaining debt delivery (day 25)).mapError Sum.inr
  let left ← (r.remaining debt delivery).mapError Sum.inr
  let counterLeft ← (r.remaining counter delivery).mapError Sum.inr
  return (before,left,counterLeft,r.applied (notice cap).id)

private def review (f : DebtAssumption.File String String String) (cap : Nat) :=
  f.setoff ref.incoming claim cap true delivery (day 25)

private def payment (stamp : Surety.Moment) (amount : Nat) :
    ClaimTransfer.Entry String (Posting String String String) :=
  ⟨ref.debt,"платёж нового должника",stamp,.external ⟨ref.incoming,ref.creditor,claim.item,amount,.principal⟩⟩

private def paid := {file with journal := [payment (day 21) 3100]}

example : review file 1100 = .ok ⟨.ownClaim,2900,400⟩ ∧ ledger file 1100 = .ok (4000,2900,400,1100) ∧
    review file 2000 = .ok ⟨.ownClaim,2500,0⟩ ∧ ledger file 2000 = .ok (4000,2500,0,1500) ∧
    review paid 1100 = .ok ⟨.ownClaim,0,600⟩ ∧ ledger paid 1100 = .ok (900,0,600,900) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    let duplicate := {file with journal := [payment (day 21) 3100,payment (day 21) 3100]}
    let later := {file with journal := [payment (day 22) 3100]}
    let conflict := {file with journal := [payment (day 21) 3100,payment (day 21) 3000]}
    ledger duplicate 1100 = .ok (900,0,600,900) ∧ review duplicate 1100 = .ok ⟨.ownClaim,0,600⟩ ∧
    ledger later 1100 = .ok (4000,2900,400,1100) ∧ review later 1100 = .ok ⟨.ownClaim,2900,400⟩ ∧
    ledger conflict 1100 = .error (.inl (.ledger .conflict)) ∧ review conflict 1100 = .error (.ledger .conflict) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def otherDebt := {debt with contract := "другой договор"}

private def compareTargets (useOther : Bool) := do
  let n := notice 1100
  let selected := if useOther then otherDebt else debt
  let n := {n with passive := {n.passive with target := selected,term := .dated [⟨day 20,4000⟩]}}
  let b : Discharge.Book String String := {duties := [duty debt (day 18) (day 20) 4000 [],
    duty otherDebt (day 18) (day 20) 4000 [], duty counter (day 18) ⟨22,0⟩ 1500 []]}
  let later := {n with id := "второе заявление",delivery := .received 23, passive := {n.passive with target := otherDebt}}
  let r ← Setoff.evaluate b [n,later] (day 25)
  return (r.applied n.id,r.applied later.id,SetoffTargetBalance.postedTo r n.id debt,
    SetoffTargetBalance.elsewhere r n.id counter debt,← r.remaining debt delivery)

example : compareTargets false = .ok (1100,400,1100,0,2900) ∧
    compareTargets true = .ok (1100,400,0,1100,4000) := by exact ⟨rfl,rfl⟩

private def formerCase : Consistency.Assessment (AssumedForeignSetoff.File String String) Unit :=
  let (state,decision) := ((file.atTime delivery (day 25)).toOption).get (by decide)
  let old := {counter with creditor := ref.original}
  let n := notice 1100
  let cross := {claim with creditor := ref.original}
  let book : Discharge.Book String String := {duties := [duty old (day 18) delivery cross.quantity [],
    duty debt file.debt.time (day 20) file.debt.claim.quantity (AssumedCreditJournal.entries state)]}
  ⟨⟨⟨file,cross,state,decision,⟨14,10⟩⟩,book,{n with active := {n.active with target := old}}⟩,
    delivery,day 25,()⟩

example : ∃ o, Consistency.Composition.Witness (AssumedForeignSetoff.registeredCase String String) formerCase o ∧
    o.1.2 = (4000,1500) ∧ o.2.entries = [] := by
  have valid : AssumedForeignSetoff.domain formerCase := by
    exact ⟨⟨rfl,rfl,rfl,by decide,rfl⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨o,w⟩ := AssumedForeignSetoff.joint formerCase valid
  exact ⟨o,w,w.1.1.2,w.1.2.2.2.1⟩

private def signed : Surety.Moment := ⟨14,10⟩
private def threePartyFile : DebtAssumption.File String String String :=
  let agreement := {file.agreement with signers := .three,clause := .ordinary}
  {file with agreement, facts := {completeThrough := day 25,assents := agreement.simultaneous signed}}

private def signedCase : Consistency.Assessment (AssumedForeignSetoff.AgreementFile String String) Unit :=
  let (state,decision) := ((threePartyFile.atTime delivery (day 25)).toOption).get (by decide)
  let h := formerCase.history
  let shared := {h with defence := {h.defence with file := threePartyFile,state,decision,start := signed}}
  ⟨⟨shared,signed,none,none⟩,delivery,day 25,()⟩

private theorem signedValid : (AssumedForeignSetoff.agreementCase String String).admissible signedCase := by
  constructor
  · refine ⟨rfl,rfl,by decide,by decide,by decide,rfl,rfl,rfl,?_⟩
    refine ⟨?_,⟨rfl,rfl⟩⟩
    intro t eq
    change none = some t at eq
    cases eq
  · exact ⟨⟨rfl,rfl,rfl,by decide,rfl⟩,rfl,rfl,rfl,rfl⟩

example : ∃ o, Consistency.Composition.Witness (AssumedForeignSetoff.agreementCase String String) signedCase o ∧
    o.1.mode = .replacement ∧ o.1.effective = some signed ∧ o.2.1.2 = (4000,1500) ∧ o.2.2.entries = [] := by
  obtain ⟨o,w⟩ := AssumedForeignSetoff.agreement_joint signedCase signedValid
  exact ⟨o,w,w.1.2.2.2.1,w.1.2.2.2.2,w.1.2.1.1.2,w.1.2.1.2.2.2.1⟩

private def familyCase : Consistency.Assessment (AssumedSetoffFamily.History String String) Unit :=
  let h := signedCase.history
  let own := {counter with duty := "самостоятельное требование"}
  let book := {h.book with duties := duty own (day 18) delivery 1500 [] :: h.book.duties}
  let n := notice 1500
  let second := {n with id := "второе заявление",active := {n.active with target := own}}
  ⟨⟨{h with book},second⟩,signedCase.cut,signedCase.knownThrough,()⟩

example : ∃ o, Consistency.Composition.Witness (AssumedSetoffFamily.model String String) familyCase o ∧
    o.first.entries = [] ∧ o.batch.applied familyCase.history.second.id = 1500 ∧
    ∀ q, Consistency.Composition.Witness (AssumedSetoffFamily.model String String) familyCase q → q = o := by
  have valid : AssumedSetoffFamily.domain familyCase := ⟨signedValid,by decide,_,rfl⟩
  obtain ⟨o,w,unique⟩ := AssumedSetoffFamily.unique_outcome familyCase valid
  have run := w.1.1.2.2.2.2 _ (.head _)
  have read := congrArg (Except.map (fun (r : Setoff.Result String) => r.applied familyCase.history.second.id)) run
  change Except.ok 1500 = Except.ok (o.batch.applied familyCase.history.second.id) at read
  exact ⟨o,w,w.1.1.2.2.2.1,(Except.ok.inj read).symm,unique⟩

private def beforeLimitation :=
  let h := familyCase.history
  ((Setoff.evaluate h.agreement.book [h.agreement.notice,h.second] familyCase.knownThrough).toOption).get (by decide)

private def limitationCase : Consistency.Assessment (AssumedSetoffFamily.History String String) Unit :=
  let h := familyCase.history
  let second := {h.second with active := {h.second.active with limitationExpired := .decided true (day 25)}}
  {familyCase with history := ⟨{h.agreement with book := beforeLimitation.book},second⟩}

example : beforeLimitation.applied familyCase.history.second.id = 1500 ∧
    ∃ o, Consistency.Composition.Witness (AssumedSetoffLimitation.model String String) limitationCase o ∧
      o.batch.applied familyCase.history.second.id = 0 ∧
      o.batch.book = (Setoff.sourceBook beforeLimitation.book
        [familyCase.history.agreement.notice.id,familyCase.history.second.id]).throughDate (day 25) := by
  obtain ⟨o,w,empty,book,_⟩ := AssumedSetoffLimitation.expired_book limitationCase signedValid (by decide) rfl
  exact ⟨rfl,o,w,by simp [Setoff.Result.applied,empty],book⟩

private def consented := day 16
private def deferred : Surety.Moment := ⟨18,3⟩
private def delayedFile : DebtAssumption.File String String String :=
  let agreement := {file.agreement with signers := .debtors,clause := .ordinary,notBefore := some deferred}
  {file with agreement, facts := {completeThrough := day 25,assents := agreement.simultaneous signed, messages := [agreement.directConsent consented]}}

private def delayedAt (cut : Surety.Moment) (ran : (delayedFile.atTime cut (day 25)).toOption.isSome) :
    Consistency.Assessment (AssumedForeignSetoff.AgreementFile String String) Unit :=
  let (state,decision) := ((delayedFile.atTime cut (day 25)).toOption).get ran
  let h := formerCase.history
  let shared := {h with defence := {h.defence with file := delayedFile,state,decision,start := deferred}}
  ⟨⟨shared,signed,some consented,none⟩,cut,day 25,()⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
example :
    let before := delayedAt ⟨18,2⟩ (by decide)
    let after := delayedAt deferred (by decide)
    before.history.defence.decision.finding = .notYetEffective ∧
    ¬ (AssumedForeignSetoff.agreementCase String String).admissible before ∧
    ∃ o, Consistency.Composition.Witness (AssumedForeignSetoff.agreementCase String String) after o ∧
      o.1.effective = some deferred ∧ o.2.2.entries = [] := by
  intro before after
  refine ⟨rfl,fun valid => ?_,?_⟩
  · have mode := valid.2.1.2.1
    change Mode.originalOnly = .replacement at mode
    cases mode
  · have valid : (AssumedForeignSetoff.agreementCase String String).admissible after := by
      constructor
      · refine ⟨rfl,rfl,(by decide : ref.original ≠ ref.creditor),(by decide : ref.original ≠ ref.incoming),
          (by decide : ref.creditor ≠ ref.incoming),rfl,rfl,rfl,?_,rfl,rfl⟩
        intro t eq
        change some consented = some t at eq
        cases eq
        rfl
      · exact ⟨⟨rfl,rfl,rfl,(by decide : ref.original ≠ ref.incoming),rfl⟩,rfl,rfl,rfl,rfl⟩
    obtain ⟨o,w⟩ := AssumedForeignSetoff.agreement_joint after valid
    exact ⟨o,w,w.1.2.2.2.2,w.1.2.1.2.2.2.1⟩

/- В обоих срезах расчёт использует один архив с датой осведомлённости 25.
Отсутствие проводок по заявлению совместимо с изменением статуса перевода. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
example :
    let h := (delayedAt deferred (by decide)).history
    ∃ r, Setoff.evaluate h.book [h.notice] (day 25) = .ok r ∧ r.entries = [] ∧
      ∀ t ∈ [⟨18,2⟩,deferred], ∃ s d, delayedFile.atTime t (day 25) = .ok (s,d) ∧
        ((t = deferred) ↔ ∃ x, Consistency.Composition.Witness
          (AssumedForeignSetoff.agreementCase String String) (AssumedForeignSetoff.onDate h t (day 25) s d) (d,x,r)) := by
  intro h
  let early : Surety.Moment := ⟨18,2⟩
  let dates := [early,deferred]
  have atDate (t) (ht : t ∈ dates) : t = early ∨ t = deferred := by
    simpa [dates] using ht
  obtain ⟨r,book,empty,all⟩ := AssumedForeignSetoff.across_dates h (day 25) dates
    (by intro t ht; rcases atDate t ht with rfl | rfl <;> exact ⟨_,_,rfl⟩)
    (by
      intro t ht
      rcases atDate t ht with rfl | rfl <;>
        refine ⟨rfl,rfl,(by decide : ref.original ≠ ref.creditor),(by decide : ref.original ≠ ref.incoming),
          (by decide : ref.creditor ≠ ref.incoming),rfl,rfl,rfl,?_,rfl,rfl⟩
      all_goals intro u eq; change some consented = some u at eq; cases eq; rfl)
    rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide : ref.original ≠ ref.incoming)
  refine ⟨r,book,empty,?_⟩
  intro t ht
  obtain ⟨s,d,ran,_,_,calendar⟩ := all t ht
  refine ⟨s,d,ran,?_⟩
  constructor
  · rintro rfl
    exact calendar.mp ⟨rfl,rfl,rfl⟩
  · rintro ⟨x,w⟩
    have reached := (calendar.mpr ⟨x,w⟩).2.2
    rcases atDate t ht with rfl | rfl
    · change true = false at reached
      contradiction
    · rfl

private def evidenceDay : Surety.Moment := ⟨24,5⟩
private def lateEvidence : AssumedForeignSetoff.File String String :=
  let consent := {delayedFile.agreement.directConsent consented with provedOn := evidenceDay}
  let source := {delayedFile with facts := {delayedFile.facts with messages := [consent]}}
  let h := formerCase.history
  {h with defence := {h.defence with file := source}}

private def evidenceAt (cut known : Surety.Moment) :=
  (AssumedSetoffEvidence.assess lateEvidence cut known).map (Option.map fun h =>
    (h.defence.start,h.defence.state.account.remaining,h.defence.counter.quantity))

example : evidenceAt (day 15) evidenceDay = .ok none ∧
    evidenceAt deferred ⟨24,4⟩ = .error .delivery ∧
    evidenceAt ⟨18,2⟩ evidenceDay = .ok none ∧
    evidenceAt deferred evidenceDay = .ok (some (deferred,4000,1500)) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    let early := AssumedSetoffPartialReview.review lateEvidence deferred ⟨24,4⟩
    let later := AssumedSetoffPartialReview.review lateEvidence deferred evidenceDay
    early.1 = .error .delivery ∧ early.2.map Setoff.Result.entries = .ok [] ∧
      later.1.toOption.bind (Option.map (fun h => h.defence.start)) = some deferred ∧
      later.2.map Setoff.Result.entries = .ok [] := by exact ⟨rfl,rfl,rfl,rfl⟩

/-- В книгу сначала внесён зачёт по первому заявлению. При пересмотре
установлена принадлежность встречного требования прежнему должнику.
Второе заявление касается собственного требования нового должника. -/
private def replayTwo (reverse : Bool) (known := day 25) := do
  let first := notice 1100
  let principal := duty debt file.debt.time (day 20) file.debt.claim.quantity []
  let cross := duty counter (day 18) delivery claim.quantity []
  let b : Discharge.Book String String := {duties := [principal,cross]}
  let prior ← Setoff.evaluate b [first] (day 25)
  let foreign := {first with active := {first.active with target := {counter with creditor := ref.original}}}
  let second := {first with id := "собственное требование",limit := some 1500,delivery := .received 23}
  let withoutReview ← Setoff.evaluate prior.book [second] (day 25)
  let result ← Setoff.evaluate prior.book (if reverse then [second,foreign] else [foreign,second]) known
  return (prior.applied first.id,withoutReview.applied second.id,result.applied first.id,result.applied second.id,← result.remaining counter known)

example : replayTwo false = .ok (1100,400,0,1500,0) ∧ replayTwo true = .ok (1100,400,0,1500,0) := by
  exact ⟨rfl,rfl⟩

/-- При пересмотре до доставки второго заявления обе очередности снимают
старые проводки, а встречное требование на 1500 полностью доступно. -/
example : replayTwo false (day 22) = .ok (1100,400,0,0,1500) ∧
    replayTwo true (day 22) = .ok (1100,400,0,0,1500) := by
  exact ⟨rfl,rfl⟩

end Example
end Obligations.Audit.AssumedSetoffBalance
