import Obligations.DefaultInterest
import Audit.JointComposition

namespace Obligations.Audit.DefaultInterestConsistency
open Damages Damages.DefaultInterest Consistency
open Surety (Moment)

structure History (K P : Type) where
  account : Account K P
  file : File K P
  accrual : Accrued
  loss : Loss
  restored : List (Receipt K P)
  interestRows : List (Receipt K P)
  damageRows : List (Receipt K P)

variable [DecidableEq K] [DecidableEq P]

theorem credit_cons (row : Receipt K P) (rows : List (Receipt K P)) (kind : Credit K) :
    sumCredits (row :: rows) kind =
      (if row.credit == kind then row.amount else 0) + sumCredits rows kind := by
  let step := fun (n : Nat) (r : Receipt K P) => if r.credit == kind then n+r.amount else n
  have shift (xs : List (Receipt K P)) (n m : Nat) :
      xs.foldl step (n+m) = n + xs.foldl step m := by
    induction xs generalizing m with
    | nil => rfl
    | cons x xs ih =>
      cases h : x.credit == kind <;> simp only [List.foldl_cons,step,h,if_false,if_true,Nat.add_assoc] <;> apply ih
  unfold sumCredits
  change rows.foldl step (step 0 row) = _ + rows.foldl step 0
  simpa [step,Nat.zero_add] using shift rows (step 0 row) 0

/-- Отбор и устранение дубликатов могут только уменьшить сумму по одному виду оплаты. -/
theorem entries_credit_bound (f : File K P) (cut known : Moment) (includeCredit : Credit K → Bool)
    (out : List (Receipt K P)) (kind : Credit K) (run : f.entries cut known includeCredit = .ok out) :
    sumCredits out kind ≤ sumCredits (f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)) kind := by
  let rows := f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)
  have bounded (step : Receipt K P → List (Receipt K P) → Except (Damages.Issue K) (ForInStep (List (Receipt K P))))
      (shape : ∀ row seen, (∃ e, step row seen = .error e) ∨ step row seen = .ok (.yield seen) ∨
        step row seen = .ok (.yield (row :: seen)))
      (xs seen : List (Receipt K P)) (ok : List.forIn.loop step xs seen = .ok out) :
      sumCredits out kind ≤ sumCredits seen kind + sumCredits xs kind := by
    induction xs generalizing seen with
    | nil => cases ok; simp [sumCredits]
    | cons x xs ih =>
      rcases shape x seen with ⟨err,fail⟩ | keep | add
      · simp [List.forIn.loop,fail,bind,Except.bind] at ok
      · simp [List.forIn.loop,keep,bind,Except.bind] at ok
        have := ih seen ok
        rw [credit_cons]
        omega
      · simp [List.forIn.loop,add,bind,Except.bind] at ok
        have total := ih (x::seen) ok
        rw [credit_cons] at total ⊢
        omega
  have fromRun (step : Receipt K P → List (Receipt K P) → Except (Damages.Issue K) (ForInStep (List (Receipt K P))))
      (ok : (List.forIn.loop step rows []).bind (fun rs => .ok rs) = .ok out)
      (shape : ∀ row seen, (∃ e, step row seen = .error e) ∨ step row seen = .ok (.yield seen) ∨
        step row seen = .ok (.yield (row :: seen))) : sumCredits out kind ≤ sumCredits rows kind := by
    cases actual : List.forIn.loop step rows [] with
    | error err => simp [actual,Except.bind] at ok
    | ok picked =>
      simp [actual,Except.bind] at ok
      subst picked
      simpa [sumCredits] using bounded step shape rows [] actual
  apply fromRun _ run
  intro row seen
  dsimp only
  repeat' first | split | simp only [bind,Except.bind,pure,Except.pure] | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr rfl) | exact Or.inl ⟨_,rfl⟩
  all_goals simp

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let a := h.account
  let f := h.file
  f.ref = a.ref ∧ a.currency = f.market.currency ∧ known.before cut = false ∧ f.completeThrough.before cut = false ∧
  a.accrued cut known = .ok h.accrual ∧ cut.before a.ref.occurred = false ∧
  (a.incident.breachOn a.ref.occurred.day).getD 0 ≠ 0 ∧ f.penalty = none ∧
  a.responsible cut.day known = .ok true ∧ f.limit = .full ∧ f.limitTerms = none ∧
  f.entries cut known (fun c => c matches .restored _) = .ok h.restored ∧
  f.entries cut known (· == .paidInterest395) = .ok h.interestRows ∧
  f.entries cut known (· == .paidDamages) = .ok h.damageRows ∧
  f.assessLoss h.restored cut known = .ok h.loss

/-- Выплата сначала уменьшает указанное требование. Сумма сверх него
засчитывается в оставшееся требование по тому же эпизоду. -/
def applyPayments (due paid : Nat × Nat) : Nat × Nat :=
  (due.1-paid.1-(paid.2-due.2),due.2-paid.2-(paid.1-due.1))

theorem payments_compose (due first second : Nat × Nat) :
    applyPayments (applyPayments due first) second =
      applyPayments due (first.1+second.1,first.2+second.2) := by
  apply Prod.ext <;> simp only [applyPayments] <;> omega

/-- Все возможные разбивки известной общей выплаты между процентами
и убытками при фиксированных исходных требованиях. -/
theorem payment_split_range (due : Nat × Nat) (paid i d : Nat) :
    (∃ pi pd, pi+pd = paid ∧ applyPayments due (pi,pd) = (i,d)) ↔
      i ≤ due.1 ∧ d ≤ due.2 ∧ i+d = due.1+due.2-paid := by
  constructor
  · rintro ⟨pi,pd,rfl,eq⟩
    obtain ⟨one,two⟩ := Prod.mk.inj eq
    change due.1-pi-(pd-due.2) = i at one
    change due.2-pd-(pi-due.1) = d at two
    omega
  · intro ⟨hi,hd,sum⟩
    by_cases beyond : due.1+due.2 ≤ paid
    · refine ⟨paid,0,by omega,?_⟩
      apply Prod.ext <;> simp only [applyPayments] <;> omega
    · refine ⟨due.1-i,due.2-d,by omega,?_⟩
      apply Prod.ext <;> simp only [applyPayments] <;> omega

theorem split_irrelevant_iff (due : Nat × Nat) (paid : Nat) :
    (∀ pi pd, pi+pd = paid → applyPayments due (pi,pd) = applyPayments due (paid,0)) ↔
      paid = 0 ∨ due.1 = 0 ∨ due.2 = 0 ∨ due.1+due.2 ≤ paid := by
  constructor
  · intro all
    have eq := congrArg Prod.fst (all 0 paid (Nat.zero_add _))
    simp only [applyPayments] at eq
    omega
  · intro bounds pi pd sum
    apply Prod.ext <;> simp only [applyPayments] <;> omega

/-- Начисленные проценты и дополнительные убытки до выплат, а также
наблюдаемые остатки этих требований на одном срезе. -/
structure PaymentObservation where
  due : Nat × Nat
  balance : Nat × Nat

namespace PaymentObservation

def consistent (s : PaymentObservation) (paid : Nat) : Bool :=
  s.balance.1 ≤ s.due.1 && s.balance.2 ≤ s.due.2 &&
    s.balance.1 + s.balance.2 == s.due.1 + s.due.2 - paid

def leastInterest (s : PaymentObservation) :=
  if s.balance.2 = 0 then 0 else s.due.1-s.balance.1

def mostInterest (s : PaymentObservation) (paid : Nat) :=
  if s.balance.1 = 0 then paid else min paid (s.due.1-s.balance.1)

theorem explains_iff (s : PaymentObservation) (paid pi : Nat) :
    (pi ≤ paid ∧ applyPayments s.due (pi,paid-pi) = s.balance) ↔
      s.consistent paid = true ∧ s.leastInterest ≤ pi ∧ pi ≤ s.mostInterest paid := by
  obtain ⟨⟨a,b⟩,⟨i,d⟩⟩ := s
  simp only [applyPayments,Prod.mk.injEq,consistent,leastInterest,mostInterest,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  split <;> split <;> omega

end PaymentObservation

/-- Пересечение допустимых назначений одной и той же выплаты на всех срезах.
Пустой список оставляет весь диапазон от нуля до выплаченной суммы. -/
def interestPaymentRange (paid : Nat) : List PaymentObservation → Option (Nat × Nat)
  | [] => some (0,paid)
  | s :: rest => do
    let (lo,hi) ← interestPaymentRange paid rest
    let l := max lo s.leastInterest
    let u := min hi (s.mostInterest paid)
    if s.consistent paid && l ≤ u then some (l,u) else none

private theorem range_ordered (paid : Nat) (xs : List PaymentObservation) (lo hi : Nat)
    (found : interestPaymentRange paid xs = some (lo,hi)) : lo ≤ hi ∧ hi ≤ paid := by
  induction xs generalizing lo hi with
  | nil => cases found; exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | cons s xs ih =>
    cases prev : interestPaymentRange paid xs with
    | none => simp [interestPaymentRange,prev] at found
    | some bounds =>
      obtain ⟨a,b⟩ := bounds
      have prior := ih _ _ prev
      simp only [interestPaymentRange,prev,bind,Option.bind] at found
      split at found
      · rename_i valid
        simp at valid
        cases found
        omega
      · contradiction

theorem interest_payment_range_exact (paid pi : Nat) (xs : List PaymentObservation) :
    (∃ lo hi, interestPaymentRange paid xs = some (lo,hi) ∧ lo ≤ pi ∧ pi ≤ hi) ↔
      pi ≤ paid ∧ ∀ s ∈ xs, applyPayments s.due (pi,paid-pi) = s.balance := by
  have inside (a b : Nat) : (∃ lo hi, some (a,b) = some (lo,hi) ∧ lo ≤ pi ∧ pi ≤ hi) ↔
      a ≤ pi ∧ pi ≤ b := by
    constructor
    · rintro ⟨_,_,eq,l,u⟩
      cases eq
      exact ⟨l,u⟩
    · exact fun both => ⟨a,b,rfl,both⟩
  induction xs with
  | nil => simp only [interestPaymentRange,inside]; simp
  | cons s xs ih =>
    have step := s.explains_iff paid pi
    simp only [List.mem_cons,forall_eq_or_imp]
    cases prev : interestPaymentRange paid xs with
    | none => simp [interestPaymentRange,prev] at ih ⊢; exact fun cap _ => ih cap
    | some bounds =>
      obtain ⟨a,b⟩ := bounds
      simp only [prev,inside] at ih
      simp only [interestPaymentRange,prev,bind,Option.bind]
      split
      · rename_i ok
        simp at ok
        rw [inside]
        constructor
        · intro limits
          obtain ⟨cap,rest⟩ := ih.mp (by omega)
          exact ⟨cap,(step.mpr ⟨ok.1,by omega,by omega⟩).2,rest⟩
        · rintro ⟨cap,head,tail⟩
          have one := step.mp ⟨cap,head⟩
          have rest := ih.mpr ⟨cap,tail⟩
          constructor <;> omega
      · rename_i bad
        constructor
        · rintro ⟨_,_,contra,_,_⟩; contradiction
        · rintro ⟨cap,head,tail⟩
          have one := step.mp ⟨cap,head⟩
          have rest := ih.mpr ⟨cap,tail⟩
          simp [one.1] at bad
          omega

theorem interest_payment_range_exists (paid : Nat) (xs : List PaymentObservation) :
    (interestPaymentRange paid xs).isSome = true ↔
      ∃ pi, pi ≤ paid ∧ ∀ s ∈ xs, applyPayments s.due (pi,paid-pi) = s.balance := by
  constructor
  · intro ok
    cases h : interestPaymentRange paid xs with
    | none => simp [h] at ok
    | some bounds =>
      obtain ⟨lo,hi⟩ := bounds
      exact ⟨lo,(interest_payment_range_exact paid lo xs).mp
        ⟨lo,hi,h,Nat.le_refl _,(range_ordered paid xs lo hi h).1⟩⟩
  · rintro ⟨pi,good⟩
    obtain ⟨lo,hi,h,_,_⟩ := (interest_payment_range_exact paid pi xs).mpr good
    simp [h]

/-- Всякую несовместимость назначений на конечной истории можно локализовать
до двух наблюдений. Одно ошибочное наблюдение может фигурировать дважды. -/
theorem payment_conflict_iff_pair (paid : Nat) (xs : List PaymentObservation) :
    interestPaymentRange paid xs = none ↔
      ∃ s ∈ xs, ∃ t ∈ xs, interestPaymentRange paid [s,t] = none := by
  have two (s t : PaymentObservation) : (interestPaymentRange paid [s,t]).isSome = true ↔
      ∃ v, v ≤ paid ∧ applyPayments s.due (v,paid-v) = s.balance ∧
        applyPayments t.due (v,paid-v) = t.balance := by
    rw [interest_payment_range_exists]
    simp
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    let I := { s : PaymentObservation // s ∈ xs }
    let p (s : I) (v : Nat) := v ≤ paid ∧ applyPayments s.val.due (v,paid-v) = s.val.balance
    have convex (s : I) : NatInterval (p s) := by
      intro l m u lm mu left right
      have low := (s.val.explains_iff paid l).mp left
      have high := (s.val.explains_iff paid u).mp right
      exact (s.val.explains_iff paid m).mpr ⟨low.1,by omega,by omega⟩
    obtain ⟨v,cap,all⟩ := shared_nat_of_pairs p paid convex (fun s t => by
      cases h : interestPaymentRange paid [s.val,t.val] with
      | none => exact False.elim (absent ⟨s.val,s.property,t.val,t.property,h⟩)
      | some b =>
        obtain ⟨w,cap,h1,h2⟩ := (two s.val t.val).mp (by simp [h])
        exact ⟨w,cap,⟨cap,h1⟩,cap,h2⟩)
    have ok := (interest_payment_range_exists paid xs).mpr
      ⟨v,cap,fun s mem => (all ⟨s,mem⟩).2⟩
    simp [no] at ok
  · rintro ⟨s,hs,t,ht,no⟩
    cases whole : interestPaymentRange paid xs with
    | none => rfl
    | some b =>
      obtain ⟨v,cap,all⟩ := (interest_payment_range_exists paid xs).mp (by simp [whole])
      have ok := (two s t).mpr ⟨v,cap,all s hs,all t ht⟩
      simp [no] at ok

private def remaining (h : History K P) : Nat × Nat :=
  applyPayments (h.accrual.amount,h.loss.net-h.accrual.amount)
    (sumCredits h.interestRows .paidInterest395,sumCredits h.damageRows .paidDamages)

private theorem remaining_sum (h : History K P) :
    (remaining h).1 + (remaining h).2 = max h.accrual.amount h.loss.net -
      (sumCredits h.interestRows .paidInterest395 + sumCredits h.damageRows .paidDamages) := by
  simp only [remaining,applyPayments]
  omega

private def report (h : History K P) : Claims K P :=
  ⟨h.account.ref,h.account.currency,h.accrual,.ok (remaining h).1,.ok (remaining h).2⟩

theorem claims_result (h : History K P) (cut known : Moment) (valid : supported h cut known) :
    h.account.claims h.file cut known = .ok (report h) := by
  obtain ⟨ref,currency,clock,complete,accrued,afterStart,delay,penalty,liable,full,terms,r,i,d,loss⟩ := valid
  have sums := PenaltyRecovery.interest_settlement h.file cut known h.accrual.amount h.loss _ _ _
    full terms r i d (entries_credit_bound _ _ _ _ _ _ i) loss
  obtain ⟨charge,damage⟩ := sums
  simp [Account.claims,ref,currency,clock,complete,accrued,afterStart,delay,penalty,liable,Except.mapError,
    charge,damage,report,remaining,applyPayments,pure,Except.pure,bind,Except.bind]

/-- Расчёт по одному делу. Для каждой даты и момента осведомлённости
чистые убытки устанавливаются по материалам этого же дела. Ошибка расчёта передаётся вызывающему. -/
def claimObservations (account : Account K P) (file : File K P) :
    List (Moment × Moment) → Except (DefaultInterest.Issue K) (List PaymentObservation)
  | [] => .ok []
  | (cut,known) :: rest => do
    let r ← account.claims file cut known
    let interest ← r.interest
    let damages ← r.damages
    let restored ← (file.entries cut known (fun c => c matches .restored _)).mapError DefaultInterest.Issue.damages
    let loss ← (file.assessLoss restored cut known).mapError DefaultInterest.Issue.damages
    let later ← claimObservations account file rest
    return ⟨(r.accrued.amount,loss.net-r.accrued.amount),(interest,damages)⟩ :: later

/-- Если на каждом срезе одного дела подтверждены одни и те же суммы выплат
по видам требований, их действительное распределение входит в общий интервал. -/
theorem claims_share_payment_designation (account : Account K P) (file : File K P)
    (dates : List (Moment × Moment)) (pi pd : Nat)
    (verified : ∀ t ∈ dates, ∃ h : History K P, h.account = account ∧ h.file = file ∧
      supported h t.1 t.2 ∧
      sumCredits h.interestRows .paidInterest395 = pi ∧ sumCredits h.damageRows .paidDamages = pd) :
    ∃ xs lo hi, claimObservations account file dates = .ok xs ∧
      interestPaymentRange (pi+pd) xs = some (lo,hi) ∧ lo ≤ pi ∧ pi ≤ hi := by
  suffices reports : ∃ xs, claimObservations account file dates = .ok xs ∧
      ∀ s ∈ xs, applyPayments s.due (pi,pd) = s.balance by
    obtain ⟨xs,run,each⟩ := reports
    have exactRange := (interest_payment_range_exact (pi+pd) pi xs).mpr
      ⟨by omega,by rwa [show pi+pd-pi = pd by omega]⟩
    obtain ⟨lo,hi,bounds,l,u⟩ := exactRange
    exact ⟨xs,lo,hi,run,bounds,l,u⟩
  induction dates with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons t rest ih =>
    obtain ⟨cut,known⟩ := t
    obtain ⟨h,acc,f,valid,i,d⟩ := verified _ (List.mem_cons_self ..)
    have assessed := claims_result h cut known valid
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,restored,_,_,loss⟩ := valid
    rw [acc,f] at assessed
    rw [f] at restored loss
    obtain ⟨xs,run,each⟩ := ih (fun t m => verified t (List.mem_cons_of_mem _ m))
    let obs : PaymentObservation := ⟨(h.accrual.amount,h.loss.net-h.accrual.amount),remaining h⟩
    refine ⟨obs::xs,?_,?_⟩
    · simp [claimObservations,assessed,report,restored,loss,Except.mapError,run,obs,bind,Except.bind,pure,Except.pure]
    · intro s m
      rcases List.mem_cons.mp m with eq | tail
      · subst s
        change applyPayments _ _ = remaining h
        simp [obs,remaining,i,d]
      · exact each s tail

/-- При фиксированных начислении и чистом убытке дополнительные подтверждённые
выплаты применяются к уже установленному остатку. -/
theorem claims_after_payments (before after : History K P) (cut known nextCut nextKnown : Moment)
    (earlier : supported before cut known) (later : supported after nextCut nextKnown)
    (episode : before.account.ref = after.account.ref) (currency : before.account.currency = after.account.currency)
    (accrual : before.accrual.amount = after.accrual.amount) (loss : before.loss.net = after.loss.net)
    (extra : Nat × Nat)
    (interest : sumCredits after.interestRows .paidInterest395 = sumCredits before.interestRows .paidInterest395 + extra.1)
    (damages : sumCredits after.damageRows .paidDamages = sumCredits before.damageRows .paidDamages + extra.2) :
    ∃ a b old, before.account.claims before.file cut known = .ok a ∧
      after.account.claims after.file nextCut nextKnown = .ok b ∧
      a.ref = b.ref ∧ a.currency = b.currency ∧ a.interest = .ok old.1 ∧ a.damages = .ok old.2 ∧
      b.interest = .ok (applyPayments old extra).1 ∧ b.damages = .ok (applyPayments old extra).2 := by
  have next : remaining after = applyPayments (remaining before) extra := by
    unfold remaining
    rw [payments_compose,interest,damages,accrual,loss]
  refine ⟨_,_,remaining before,claims_result before cut known earlier,
    claims_result after nextCut nextKnown later,episode,currency,rfl,rfl,?_,?_⟩ <;> simp [report,next]

/-- На новом срезе совокупный остаток ограничивает каждое из двух
требований. Назначение прежних выплат учитывается и при переоценке. -/
theorem claims_revalued (h : History K P) (cut known : Moment) (valid : supported h cut known) :
    let pi := sumCredits h.interestRows .paidInterest395
    let pd := sumCredits h.damageRows .paidDamages
    let total := max h.accrual.amount h.loss.net - (pi+pd)
    ∃ r, h.account.claims h.file cut known = .ok r ∧
      r.interest = .ok (min total (h.accrual.amount-pi)) ∧
      r.damages = .ok (min total (h.loss.net-h.accrual.amount-pd)) := by
  refine ⟨_,claims_result h cut known valid,?_,?_⟩ <;>
    simp only [report,remaining,applyPayments,Except.ok.injEq] <;> omega

/-- Если на обоих срезах убытки покрывают проценты, рост процентов
перераспределяет фиксированный остаток между двумя требованиями. -/
theorem interest_growth_within_loss (a b : History K P) (cut known nextCut nextKnown : Moment)
    (earlier : supported a cut known) (later : supported b nextCut nextKnown)
    (episode : a.account.ref = b.account.ref) (currency : a.account.currency = b.account.currency)
    (loss : a.loss.net = b.loss.net) (growth : a.accrual.amount ≤ b.accrual.amount)
    (within : b.accrual.amount ≤ b.loss.net)
    (interest : sumCredits a.interestRows .paidInterest395 = sumCredits b.interestRows .paidInterest395)
    (damages : sumCredits a.damageRows .paidDamages = sumCredits b.damageRows .paidDamages) :
    ∃ old next i d shift, a.account.claims a.file cut known = .ok old ∧
      b.account.claims b.file nextCut nextKnown = .ok next ∧ old.ref = next.ref ∧ old.currency = next.currency ∧
      old.interest = .ok i ∧ old.damages = .ok d ∧ next.interest = .ok (i+shift) ∧
      next.damages = .ok (d-shift) ∧ shift ≤ d ∧ shift ≤ b.accrual.amount-a.accrual.amount := by
  refine ⟨_,_,(remaining a).1,(remaining a).2,(remaining b).1-(remaining a).1,
    claims_result a cut known earlier,claims_result b nextCut nextKnown later,episode,currency,rfl,rfl,?_,?_,?_,?_⟩ <;>
    simp only [report,remaining,applyPayments,Except.ok.injEq] <;> omega

/-- При неизменных выплатах общая сумма после изменения начислений или
чистых убытков сохраняется ровно при совпадении максимумов либо полном покрытии обоих. -/
theorem revalued_total_iff (a b : History K P) (cut known nextCut nextKnown : Moment)
    (earlier : supported a cut known) (later : supported b nextCut nextKnown)
    (paid : sumCredits a.interestRows .paidInterest395 + sumCredits a.damageRows .paidDamages =
      sumCredits b.interestRows .paidInterest395 + sumCredits b.damageRows .paidDamages) :
    let total := fun (r : Claims K P) => do return (← r.interest) + (← r.damages)
    (a.account.claims a.file cut known).bind total = (b.account.claims b.file nextCut nextKnown).bind total ↔
      max a.accrual.amount a.loss.net = max b.accrual.amount b.loss.net ∨
      max (max a.accrual.amount a.loss.net) (max b.accrual.amount b.loss.net) ≤
        sumCredits a.interestRows .paidInterest395 + sumCredits a.damageRows .paidDamages := by
  dsimp only
  rw [claims_result a cut known earlier,claims_result b nextCut nextKnown later]
  simp only [report,Except.bind,bind,pure,Except.pure,Except.ok.injEq,remaining_sum,← paid]
  omega

inductive Finding (K P : Type) where
  | report (v : Except (DefaultInterest.Issue K) (Claims K P))
  | interest (v : Except (DefaultInterest.Issue K) Nat)
  | damages (v : Except (DefaultInterest.Issue K) Nat)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Unit (Finding K P) (Claims K P) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a out := let h := a.history
    out = report h ∧ ∃ i d, out.interest = .ok i ∧ out.damages = .ok d ∧
      i+d = max h.accrual.amount h.loss.net - (sumCredits h.interestRows .paidInterest395 + sumCredits h.damageRows .paidDamages)
  derives a _ _ f := let h := a.history
    let assessment := h.account.claims h.file a.cut a.knownThrough
    match f with
    | .report v => v = assessment
    | .interest v => v = assessment.bind Claims.interest
    | .damages v => v = assessment.bind Claims.damages
  satisfies out _ f := match f with
    | .report v => v = .ok out
    | .interest v => v = out.interest
    | .damages v => v = out.damages
  gap _ _ := False

theorem interest_realizable : JointlyRealizable (model K P) := by
  intro a valid
  let h := a.history
  have assessed := claims_result h a.cut a.knownThrough valid
  refine ⟨report h,⟨rfl,⟨(remaining h).1,(remaining h).2,rfl,rfl,?_⟩⟩,?_⟩
  · exact remaining_sum h
  · intro _ _ f rule
    cases f with
    | report _ => exact rule.trans assessed
    | interest _ | damages _ => rw [rule,assessed]; rfl

theorem interest_compatible : Compatible (model K P) := joint_implies_compatible _ interest_realizable

end Obligations.Audit.DefaultInterestConsistency
