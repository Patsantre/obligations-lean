import Audit.SettlementTransfer
import Audit.CoSuretyAllocation

namespace Obligations.Audit.SettlementContribution
open Consistency Surety PluralObligation SettlementPool MultipleSureties
open RecourseAllocation Reimbursement
open PaymentSuretyBook (History Outcome)

variable {n b : Nat}

abbrev AccountFor (n b : Nat) := JointAccount (JointCoverage.whole (n := n) (face := b))

/-- В книгу совместного поручительства переносится только зачисленная
часть каждой квитанции. Сумма до начала этой серии уже уменьшена на
предыдущие платежи должника. -/
def replay (acc : AccountFor n b) : List (Row (Fin n)) → AccountFor n b
  | [] => acc
  | r :: rs => replay (acc.post (.surety r.payment.payer) r.credit) rs

def account (b : Nat) (rs : List (Row (Fin n))) : AccountFor n b :=
  replay (JointAccount.start .whole) rs

theorem replay_exact (acc : AccountFor n b) (rs : List (Row (Fin n)))
    (room : total Row.credit rs ≤ acc.external.remaining) :
    (replay acc rs).external.remaining + total Row.credit rs = acc.external.remaining ∧
    ∀ i, (replay acc rs).outlay i = acc.outlay i + paid rs i := by
  induction rs generalizing acc with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons r rs ih =>
    rw [total] at room
    let next := acc.post (.surety r.payment.payer) r.credit
    have accepted : acc.external.creditable r.payment.payer r.credit = r.credit := by
      change min r.credit (min acc.external.remaining acc.external.remaining) = _
      omega
    have step : next.external.remaining + r.credit = acc.external.remaining := by
      have fact := acc.external.conserved r.payment.payer r.credit
      rw [accepted] at fact
      exact fact
    obtain ⟨remaining,each⟩ := ih next (by omega)
    rw [replay,total]
    change (replay next rs).external.remaining + _ = _ ∧ _
    refine ⟨by omega,?_⟩
    intro i
    change (replay next rs).outlay i = acc.outlay i +
      ((if r.payment.payer = i then r.credit else 0) + paid rs i)
    rw [each,← Nat.add_assoc]
    simp only [next,JointAccount.post,JointAccount.outlay,Source.index,accepted]

theorem paid_total (rs : List (Row (Fin n))) :
    sumMembers n (paid rs) = total Row.credit rs := by
  induction rs with
  | nil => exact (sumConstant n 0).trans (Nat.mul_zero n)
  | cons r rs ih =>
    have single : sumMembers n (fun i => if r.payment.payer = i then r.credit else 0) = r.credit := by
      have h := replaced_sum r.payment.payer (fun _ => 0) r.credit
      simpa [sumConstant,eq_comm] using h
    change sumMembers n (fun i => (if r.payment.payer = i then r.credit else 0) + paid rs i) = _
    rw [sum_add,single,ih,total]

variable {K P : Type} [DecidableEq K] [DecidableEq P]
  (a : Assessment (History K P) Unit) (ns : SettlementDocuments.Numbers)
  (ps : List (SettlementBook.Entry (Fin n))) (cs : Fin n → Cover K P)
  (k : Fin n → Nat) (loan : Outcome) (rs : List (Row (Fin n)))

theorem reconcile (ok : Joint a ns ps cs k loan rs) :
    let b := opening a loan.entries
    let acc := account b rs
    acc.external.remaining = left b rs ∧ acc.outlay = paid rs ∧
      sumMembers n acc.outlay + acc.external.remaining = b := by
  intro b acc
  have bal : total Row.credit rs + left b rs = b := ok.2.2.2.2.1.1
  let start : AccountFor n b := JointAccount.start .whole
  have initial : start.external.remaining = b := rfl
  obtain ⟨rem,each⟩ := replay_exact start rs (by rw [initial]; omega)
  change acc.external.remaining + total Row.credit rs = _ at rem
  have amounts : acc.outlay = paid rs := by
    funext i
    exact (each i).trans (Nat.zero_add _)
  rw [amounts,paid_total]
  exact ⟨by omega,rfl,by omega⟩

def need (shares : Fin n → Nat) (i : Fin n) := paid rs i - shares i
def capacity (shares : Fin n → Nat) (i : Fin n) := shares i - paid rs i

def allMembers : {m : Nat} → (Fin m → Bool) → Bool
  | 0,_ => true
  | _+1,f => f 0 && allMembers (fun i => f i.succ)

theorem all_iff (f : Fin n → Bool) : allMembers f = true ↔ ∀ i, f i = true := by
  clear ps cs k rs
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    rw [allMembers,Bool.and_eq_true,ih]
    exact ⟨fun h => Fin.cases h.1 h.2,fun h => ⟨h 0,fun j => h j.succ⟩⟩

variable (regime : Undertakings) (shares : Fin n → Nat) (prior : Payments n n)

/-- Установленный режим и конечная разбивка расходов задаются отдельно.
Проверка не выбирает ни доли, ни единственную матрицу за участников. -/
def check (b : Nat) :=
  decide (regime = .joint) && decide (left b rs = 0) &&
  decide (sumMembers n shares = total Row.credit rs) &&
  allMembers (fun i => decide (receivedBy prior i ≤ need rs shares i)) &&
  allMembers (fun j => decide (paidBy prior j ≤ capacity rs shares j))

def Admits (b : Nat) :=
  let acc := account b rs
  regime = .joint ∧ acc.external.remaining = 0 ∧
  ∃ division : Division n (sumMembers n acc.outlay), division.amount = shares ∧
    ∃ p : CoSuretyAllocation.Settlement acc division, ∀ i j, prior i j ≤ p.amount i j

theorem equalTotals (complete : sumMembers n shares = total Row.credit rs) :
    sumMembers n (need rs shares) = sumMembers n (capacity rs shares) := by
  have h := SolidaryPaymentHistory.share_differences (paid rs) shares
  rw [paid_total,complete] at h
  unfold need capacity
  omega

theorem check_iff (ok : Joint a ns ps cs k loan rs) :
    check rs regime shares prior (opening a loan.entries) = true ↔
      Admits rs regime shares prior (opening a loan.entries) := by
  obtain ⟨rem,each,_⟩ := reconcile a ns ps cs k loan rs ok
  simp only [check,Admits,Bool.and_eq_true,decide_eq_true_eq,all_iff,rem]
  constructor
  · rintro ⟨⟨⟨⟨joint,closed⟩,full⟩,received⟩,spent⟩
    have d : sumMembers n shares = sumMembers n (account (opening a loan.entries) rs).outlay :=
      by rw [each,paid_total,full]
    refine ⟨joint,closed,⟨shares,d⟩,rfl,?_⟩
    have has := (compatible_iff prior (need rs shares) (capacity rs shares)
      (Nat.le_of_eq (equalTotals rs shares full))).mpr ⟨received,spent⟩
    unfold need capacity at has
    rw [← each] at has
    exact has
  · rintro ⟨joint,closed,d,rfl,p,covered⟩
    have full := d.covers.trans ((congrArg (sumMembers n) each).trans (paid_total rs))
    have fits := fits_of_covered prior p covered
    simp only [each] at fits
    exact ⟨⟨⟨⟨joint,closed⟩,full⟩,fits.1⟩,fits.2⟩

def interval (i j : Fin n) :=
  cellRange (netNeed prior (need rs shares)) (netCap prior (capacity rs shares)) i j

theorem interval_exact (openAmount : Nat) (accepted : check rs regime shares prior openAmount = true)
    (i j : Fin n) (z : Nat) :
    (∃ p : Allocation (need rs shares) (capacity rs shares),
      (∀ x y, prior x y ≤ p.amount x y) ∧ p.amount i j - prior i j = z) ↔
      (interval rs shares prior i j).low ≤ z ∧ z ≤ (interval rs shares prior i j).high := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,all_iff] at accepted
  obtain ⟨⟨⟨_,full⟩,received⟩,spent⟩ := accepted
  exact outstanding_range prior _ _ (Nat.le_of_eq (equalTotals rs shares full))
    ⟨received,spent⟩ i j z

def participants :=
  2 ≤ n ∧ (∀ i j, (cs i).terms.surety = (cs j).terms.surety → i = j) ∧
  ∀ i, (cs i).terms.surety ≠ a.history.file.loan.creditor ∧
       (cs i).terms.surety ≠ a.history.file.loan.debtor

def partiesCheck := decide (2 ≤ n) &&
  allMembers (fun i => allMembers fun j => decide ((cs i).terms.surety = (cs j).terms.surety → i = j)) &&
  allMembers (fun i => decide ((cs i).terms.surety ≠ a.history.file.loan.creditor ∧
    (cs i).terms.surety ≠ a.history.file.loan.debtor))

theorem parties_iff : partiesCheck a cs = true ↔ participants a cs := by
  simp only [partiesCheck,participants,Bool.and_eq_true,decide_eq_true_eq,all_iff,and_assoc]

def whole (es : List PaymentSuretyReplay.Entry) :=
  ∀ i, (cs i).terms.route = .solidary ∧ room cs k i = opening a es ∧
    (SettlementTransfer.view cs (posted a es) i []).paid a.cut.day = 0

def wholeCheck (es : List PaymentSuretyReplay.Entry) :=
  allMembers fun i => decide ((cs i).terms.route = .solidary ∧ room cs k i = opening a es ∧
    (SettlementTransfer.view cs (posted a es) i []).paid a.cut.day = 0)

theorem whole_iff (es : List PaymentSuretyReplay.Entry) :
    wholeCheck a cs k es = true ↔ whole a cs k es := by
  simp only [wholeCheck,whole,all_iff,decide_eq_true_eq]

variable (is : List (Fin n))

/-- Реконструкция для установленного совместного поручительства по всему
остатку без внешнего деления на доли. Предшествующие платежи должника
учтены в остатке, а расходы этой группы начинаются с текущей серии. -/
def review :=
  if partiesCheck a cs then
    match SettlementSecurity.journal a, execute a ns ps cs is k with
    | .ok es,some lines => wholeCheck a cs k es && check lines regime shares prior (opening a es)
    | _,_ => false
  else false

theorem review_iff (roster : SettlementBook.Roster is) :
    review a ns ps cs k regime shares prior is = true ↔
      participants a cs ∧ ∃ o lines, Joint a ns ps cs k o lines ∧
        whole a cs k o.entries ∧ Admits lines regime shares prior (opening a o.entries) := by
  constructor
  · intro test
    unfold review at test
    split at test
    · rename_i h
      refine ⟨(parties_iff ..).mp h,?_⟩
      cases run : execute a ns ps cs is k with
      | none =>
        rw [run] at test
        split at test <;> contradiction
      | some lines =>
        obtain ⟨o,w⟩ := (SettlementPool.exact a ns ps cs is k roster lines).mp run
        have journal : SettlementSecurity.journal a = .ok o.entries :=
          (PaymentSuretyReplay.replay_iff_trace ..).mpr w.2.1.1.1
        rw [run,journal] at test
        rw [Bool.and_eq_true,whole_iff] at test
        exact ⟨o,lines,w,test.1,(check_iff a ns ps cs k o lines regime shares prior w).mp test.2⟩
    · contradiction
  · rintro ⟨p,o,lines,w,all,adm⟩
    have journal : SettlementSecurity.journal a = .ok o.entries :=
      (PaymentSuretyReplay.replay_iff_trace ..).mpr w.2.1.1.1
    have run := (SettlementPool.exact a ns ps cs is k roster lines).mpr ⟨o,w⟩
    rw [review,if_pos ((parties_iff ..).mpr p),journal,run]
    rw [Bool.and_eq_true,whole_iff]
    exact ⟨all,(check_iff a ns ps cs k o lines regime shares prior w).mpr adm⟩

variable (events : List (Transfer n n)) (horizon : Moment)

theorem monotone (t : Moment) (le : horizon.before t = false) (i j : Fin n) :
    atCut events t i j ≤ atCut events horizon i j := by
  induction events with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have visible : t.before e.when = false → horizon.before e.when = false := by
      intro earlier
      simp [Moment.before] at earlier le ⊢
      omega
    change (if !t.before e.when && e.recipient == i && e.sender == j
      then e.amount + atCut es t i j else atCut es t i j) ≤
      (if !horizon.before e.when && e.recipient == i && e.sender == j
      then e.amount + atCut es horizon i j else atCut es horizon i j)
    split
    · rename_i h
      simp at h
      simp [visible h.1.1,h.1.2,h.2]
      exact Nat.add_le_add_left ih _
    · split <;> omega

/-- Дата среза внешнего счёта задаёт начало последующей серии.
Переводы до этой даты нельзя приписать погашению нового сальдо. -/
def through :=
  decide (horizon.before a.cut = false) &&
  events.all (fun e => !(e.when.before a.cut)) &&
  review a ns ps cs k regime shares (atCut events horizon) is

theorem through_iff (roster : SettlementBook.Roster is) :
    through a ns ps cs k regime shares is events horizon = true ↔
      horizon.before a.cut = false ∧ (∀ e ∈ events, e.when.before a.cut = false) ∧
      participants a cs ∧ ∃ o lines, Joint a ns ps cs k o lines ∧
        whole a cs k o.entries ∧ regime = .joint ∧
        let acc := account (opening a o.entries) lines
        acc.external.remaining = 0 ∧
        ∃ d : Division n (sumMembers n acc.outlay), d.amount = shares ∧
          ∃ p : CoSuretyAllocation.Settlement acc d,
            ∀ t, t.before a.cut = false → horizon.before t = false →
            ∀ i j, atCut events t i j + (p.amount i j - atCut events t i j) = p.amount i j := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [through,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,neg,
    review_iff _ _ _ _ _ _ _ _ _ roster,Admits]
  constructor
  · rintro ⟨⟨date,valid⟩,people,o,lines,w,h,mode,closed,d,eq,p,cap⟩
    refine ⟨date,valid,people,o,lines,w,h,mode,closed,d,eq,p,?_⟩
    intro t _ le i j
    exact Nat.add_sub_of_le (Nat.le_trans (monotone events horizon t le i j) (cap i j))
  · rintro ⟨date,valid,people,o,lines,w,h,mode,closed,d,eq,p,all⟩
    refine ⟨⟨date,valid⟩,people,o,lines,w,h,mode,closed,d,eq,p,?_⟩
    intro i j
    have last := all horizon date (by simp [Moment.before]) i j
    omega

end Obligations.Audit.SettlementContribution
