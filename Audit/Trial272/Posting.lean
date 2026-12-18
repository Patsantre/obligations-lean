import Audit.Trial272.Transfer

/-!
На четырёх срезах дела проверяется одна операция по журналу supply/price.
Применимость определяется входными данными. В частности, успешность расчёта,
количество совпадений и списанные суммы не являются условиями допуска.
-/
namespace Obligations.Audit.Trial272.Posting
open Transfer
open Cession (admission principal book declaration offsetId)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12288

structure Story where
  file : Cession.Input
  ground : Nat
  maturity : Nat

def Story.origin (s : Story) := {Cession.basis s.file with arisen := atDay s.ground}

def Story.issue (s : Story) (c : AssignedSetoff.Case Nat) :=
  let n := declaration s.file c
  if s.maturity == 0 then n else
    {n with active := {n.active with term := .dated [⟨atDay s.maturity,50⟩]}}

def Story.post (s : Story) := runBill s.file s.ground s.maturity

def Story.row (s : Story) : Record :=
  match s.post with
  | .ok p => recordBill s.file p
  | .error _ => []

def Story.calculated (s : Story) (p : Cession.Raw) :=
  let a := s.file
  (admission a).review a.cut = .ok p.1 ∧
  ∃ f, (admission a).fileThrough a.cut a.cut = .ok f ∧
    AssignedSetoff.assess (principal f) (book a) s.origin (s.issue (principal f)) a.reading =
      .ok (some p.2)

theorem evaluated (s : Story) (p : Cession.Raw) (ok : s.post = .ok p) :
    s.calculated p := by
  let a := s.file
  have generic (a : Cession.Input) (g : AssignedSetoff.Basis Nat) (u : Setoff.Notice Nat → Setoff.Notice Nat)
      (res : Cession.execute a (admission a) (book a) g u = .ok p) :
      (admission a).review a.cut = .ok p.1 ∧
      ∃ f, (admission a).fileThrough a.cut a.cut = .ok f ∧
        AssignedSetoff.assess (principal f) (book a) g (u (declaration a (principal f))) a.reading =
          .ok (some p.2) := by
    unfold Cession.execute at res
    cases e : (admission a).review a.cut with
    | error => simp [e,Except.mapError,bind,Except.bind] at res
    | ok v =>
      cases k : (admission a).fileThrough a.cut a.cut with
      | error => simp [e,k,Except.mapError,bind,Except.bind] at res
      | ok f =>
        cases l : AssignedSetoff.assess (principal f) (book a) g (u (declaration a (principal f))) a.reading with
        | error => simp [e,k,l,Except.mapError,bind,Except.bind] at res
        | ok x =>
          cases x with
          | none => simp [e,k,l,Except.mapError,bind,Except.bind,throw,MonadExceptOf.throw] at res
          | some r =>
            simp [e,k,l,Except.mapError,bind,Except.bind,pure,Except.pure] at res
            subst p
            exact ⟨rfl,f,rfl,l⟩
  exact generic a s.origin (fun n => if s.maturity == 0 then n else
    {n with active := {n.active with term := .dated [⟨atDay s.maturity,50⟩]}}) ok

def Story.attached (s : Story) (p : Cession.Raw) :=
  let a := s.file
  let n := p.2.notice
  (admission a).review a.cut = .ok p.1 ∧
  p.2.basis = s.origin ∧ n.id = offsetId ∧ n.active.target = (Cession.duty a).target ∧
  n.declarant = Cession.debtor ∧ n.recipient = Cession.buyer ∧ n.limit = some a.history.cap ∧
  p.2.ledger.PairedToSource (book a) [n] ∧
  ∃ f, (admission a).fileThrough a.cut a.cut = .ok f ∧
    let c := principal f
    n = s.issue c ∧ AssignedSetoff.FromAccount c n s.origin p.2 ∧
    AssignedSetoff.GrantTrace c.denominated (book a) n p.2 ∧
    AssignedSetoff.Targets (book a) c.price.target n p.2.ledger

theorem identified (s : Story) (p : Cession.Raw) (ok : s.post = .ok p) :
    s.attached p := by
  obtain ⟨v,f,file,assess⟩ := evaluated s p ok
  let c := principal f
  let n := s.issue c
  have account := AssignedSetoff.assessed_account _ _ _ _ _ _ _ _ assess
  have saved := account
  obtain ⟨t,_,delivered,_,notice,source,_⟩ := account
  have raw : AssignedSetoff.assessOn c.denominated (book s.file) s.origin n s.file.reading =
      .ok (some p.2) := assess
  have paired := ((AssignedSetoff.assessed_details _ _ _ _ _ _ _ _ raw).2 t delivered).2
  have targets := AssignedSetoff.assessed_targets _ _ _ _ _ _ _ _ raw
  have trace := AssignedSetoff.assessed_grant _ _ _ _ _ _ _ _ raw
  refine ⟨v,source,?_,?_,?_,?_,?_,?_,f,file,notice,?_,?_,?_⟩
  · rw [notice]; unfold Story.issue; split <;> rfl
  · rw [notice]; unfold Story.issue; split <;> rfl
  · rw [notice]; unfold Story.issue; split <;> rfl
  · rw [notice]; unfold Story.issue; split <;> rfl
  · rw [notice]; unfold Story.issue; split <;> rfl
  · rw [notice]; exact paired
  · rw [notice]; exact saved
  · rw [notice]; exact trace
  · rw [notice]; exact targets


def Story.timed (s : Story) (ev : Input) : Bool :=
  s.file.history.face == 100 && s.file.history.counter == 50 &&
  s.file.cut == ev.cut && s.file.knownThrough == ev.knownThrough &&
  decide (s.file.reading = readAs ev.reading) &&
  s.ground ≤ s.file.history.arisen &&
  (s.maturity == 0 || s.file.history.arisen ≤ s.maturity)

def Story.balanced (s : Story) (z : Record) : Bool :=
  match z with
  | [_,passed,used,old,now,active,price,count,entries] =>
    s.file.history.paid + old + now + used == s.file.history.face &&
    active + used == s.file.history.counter && now + used == passed &&
    price == old + now && used ≤ s.file.history.cap && count ≤ 1 && entries == 2*count
  | _ => false

structure Family where
  trial : Trial
  project : Input → Story
  check : trial.Checked
  formula : ∀ ev, trial.applyRules ev = one (project ev).row
  test : trial.docket.all (fun ev =>
    (project ev).timed ev && (trial.independent ev).all (project ev).balanced) = true

def coordinates (ev : Input) (i : Nat) := ev.history.2.getD i 0

private theorem liftBill (g o m w msg cap part pre law spec limit consent mode : Nat) :
    one (bill g o m w msg cap part pre law spec limit consent mode) =
    one (Story.row ⟨billInput o w msg cap part pre law spec limit consent mode,g,m⟩) := by
  unfold bill Story.row Story.post
  dsimp only
  cases runBill (billInput o w msg cap part pre law spec limit consent mode) g m <;> rfl

def sender : Family :=
  ⟨P171.trial, fun ev =>
      let n := coordinates ev
      ⟨billInput (n 1) (n 0) (n 2) 40 60 10 0 0 0 0 0,n 1,0⟩,
    P171.checked,fun ev => let n := coordinates ev; liftBill (n 1) (n 1) 0 (n 0) (n 2) 40 60 10 0 0 0 0 0,rfl⟩

def permission : Family :=
  ⟨P177.trial, fun ev =>
      let n := coordinates ev
      ⟨billInput 9 20 1 40 60 10 (n 0) (n 1) (n 2) (n 3) 0,9,0⟩,
    P177.checked,fun ev => let n := coordinates ev; liftBill 9 9 0 20 1 40 60 10 (n 0) (n 1) (n 2) (n 3) 0,rfl⟩

def volume : Family :=
  ⟨P257.trial, fun ev =>
      let n := coordinates ev
      ⟨billInput 9 20 1 (n 0) (n 1) (n 2) 0 0 0 0 0,9,0⟩,
    P257.checked,fun ev => let n := coordinates ev; liftBill 9 9 0 20 1 (n 0) (n 1) (n 2) 0 0 0 0 0,rfl⟩

def chronology : Family :=
  ⟨P259.trial, fun ev =>
      let n := coordinates ev
      ⟨billInput (n 1) 20 1 40 60 10 0 0 0 0 ev.reading,n 0,n 2⟩,
    P259.checked,fun ev => let n := coordinates ev; liftBill (n 0) (n 1) (n 2) 20 1 40 60 10 0 0 0 0 ev.reading,rfl⟩

theorem applies (f : Family) (ev : Input) (h : ev ∈ f.trial.docket) :
    (f.project ev).timed ev = true ∧
    ∃ p, (f.project ev).post = .ok p ∧ (f.project ev).attached p ∧
      f.trial.applyRules ev = one (recordBill (f.project ev).file p) ∧
      f.trial.independent ev = one (recordBill (f.project ev).file p) ∧
      (f.project ev).balanced (recordBill (f.project ev).file p) = true := by
  have ok := List.all_eq_true.mp f.test ev h
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  have same := (f.trial.results f.check ev h).2.2.1
  have eq := (f.formula ev).symm.trans same
  have mem : (f.project ev).row ∈ f.trial.independent ev := by rw [← eq]; exact List.Mem.head _
  have bal := ok.2 _ mem
  refine ⟨ok.1,?_⟩
  unfold Story.row at bal eq
  cases run : (f.project ev).post with
  | error e =>
    rw [run] at bal
    cases bal
  | ok p =>
    rw [run] at bal eq
    exact ⟨p,rfl,identified _ _ run,same.trans eq.symm,eq.symm,bal⟩


private theorem once (xs : List Setoff.Match) (h : xs.length ≤ 1) (side : Bool) (i : Nat) :
    Setoff.Match.unitCount xs side i ≤ 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x tail =>
    cases tail with
    | nil => simp [Setoff.Match.unitCount,List.filter]; split <;> simp
    | cons y ys => simp at h

private theorem read_valid {E : Type} (v : Except E Nat) (want : Nat) (small : want < 999)
    (answer : v.toOption.getD 999 = want) : v = .ok want := by
  cases v with
  | error => change 999 = want at answer; omega
  | ok n => change n = want at answer; rw [answer]

/-- Одна и та же пара записей поддерживает все определённые выводы дела.
Кроме арифметической суммы проверены адресация, принадлежность доли и
неповторность самого зачёта по каждой единице на обеих сторонах. -/
theorem joint (f : Family) (ev : Input) (h : ev ∈ f.trial.docket) :
    let s := f.project ev
    s.timed ev = true ∧
    ∃ p, s.post = .ok p ∧ s.attached p ∧
      (∀ row, f.trial.model.possible ev row ↔ row = recordBill s.file p) ∧
      (∀ r q n, f.trial.model.derives ev r q n →
        f.trial.model.satisfies (recordBill s.file p) q n) ∧
      (let z := Cession.totals s.file p
       s.file.history.paid + z.old + z.new + z.applied = s.file.history.face ∧
       z.active + z.applied = s.file.history.counter ∧
       p.2.ledger.remaining p.2.notice.active.target s.file.cut = .ok z.active ∧
       p.2.ledger.remaining p.2.notice.passive.target s.file.cut = .ok (z.old + z.new) ∧
       z.new + z.applied = z.transferred ∧ z.applied ≤ s.file.history.cap) ∧
      SetoffPostingConsistency.volume offsetId p.2.ledger.book.records = 2 * p.2.applied ∧
      (∀ side i, Setoff.Match.unitCount p.2.ledger.entries side i ≤ 1) ∧
      ∀ m ∈ p.2.ledger.entries, SetoffPostingConsistency.UnitsExcluded p.2.ledger m := by
  obtain ⟨timed,p,ok,attached,obs,_,bal⟩ := applies f ev h
  have unique (row : Record) : f.trial.model.possible ev row ↔ row = recordBill (f.project ev).file p := by
    change row ∈ f.trial.applyRules ev ↔ _
    rw [obs]
    simp [one]
  have key := (f.trial.results f.check ev h).1
  have valid : f.trial.model.admissible ev := ⟨key,h⟩
  have every := (f.trial.sound f.check ev valid _ ((unique _).mpr rfl)).2
  obtain ⟨_,_,oid,_,_,_,_,paired,_⟩ := attached
  simp only [Story.balanced,recordBill,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bal
  obtain ⟨⟨⟨⟨⟨⟨total,active⟩,shares⟩,other⟩,cap⟩,atMostOne⟩,_⟩ := bal
  have limits := timed
  simp only [Story.timed,Bool.and_eq_true,beq_iff_eq] at limits
  obtain ⟨⟨⟨⟨⟨⟨face,counter⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := limits
  let s := f.project ev
  let z := Cession.totals s.file p
  have residual : z.active = s.file.history.counter - z.applied := rfl
  have activeBill : s.file.history.counter = 50 := counter
  have passiveBill : s.file.history.face = 100 := face
  refine ⟨timed,p,ok,identified _ _ ok,unique,every,⟨total,?_,?_,?_,shares,cap⟩,?_,
    once _ atMostOne,?_⟩
  · change z.active + z.applied = s.file.history.counter
    change _ + z.applied = s.file.history.counter at active
    omega
  · change _ + z.applied = s.file.history.counter at active
    exact read_valid _ z.active (by omega) (by omega)
  · change _ + z.old + z.new + z.applied = s.file.history.face at total
    exact read_valid _ (z.old + z.new) (by omega) other
  · rw [← oid]
    exact SetoffPostingConsistency.public_volume _ _ _ paired p.2.notice.id (List.Mem.head _)
  · exact fun m mem => SetoffPostingConsistency.paired_units_excluded _ _ _ paired m mem

theorem tested :
    [sender,permission,volume,chronology].map (fun f => f.trial.docket.length) = [8,7,7,102] := by rfl

end Obligations.Audit.Trial272.Posting
