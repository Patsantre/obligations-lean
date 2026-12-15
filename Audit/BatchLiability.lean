import Audit.BatchWitness
import Audit.DefaultInterestConsistency
import Obligations.DelayMoney

namespace Obligations.Audit.BatchLiability
open Discharge Consistency Composition Damages
open Damages.DefaultInterest (Account Claims)
open Surety (Moment)
variable {P I : Type} [DecidableEq P]

structure Query (P : Type) where
  terms : Account String P
  file : File String P
  cut : Moment
  order : Nat → Nat := fun _ => 0

def Query.key (q : Query P) := Target.ofRef q.terms.ref

abbrev Output (P : Type) := Nat × Claims String P
abbrev History (P : Type) := DefaultInterestConsistency.History String P

variable (l : Setoff.Result P) (known : Moment) (q : Query P)

/-- Основной долг и проценты читаются из одной истории после зачёта.
Данные о ставках и убытках относятся к проверяемому требованию. -/
def linked (h : History P) :=
  h.file = q.file ∧ ∃ c, l.book.history q.key q.cut known = .ok c ∧
    c.bindAccount q.terms q.order = .ok h.account

def supported :=
  (∃ n, l.book.remaining q.key q.cut known = .ok n) ∧
  ∃ h, linked l known q h ∧
    (DefaultInterestConsistency.model String P).admissible ⟨h,q.cut,known,()⟩

def answers (v : Output P) :=
  l.book.remaining q.key q.cut known = .ok v.1 ∧
  ∃ h, linked l known q h ∧
    (DefaultInterestConsistency.model String P).admissible ⟨h,q.cut,known,()⟩ ∧
    Witness (DefaultInterestConsistency.model String P) ⟨h,q.cut,known,()⟩ v.2

theorem single : supported l known q ↔ ∃ v, answers l known q v := by
  constructor
  · rintro ⟨⟨n,read⟩,h,bound,valid⟩
    obtain ⟨claims,w⟩ := DefaultInterestConsistency.interest_realizable ⟨h,q.cut,known,()⟩ valid
    exact ⟨(n,claims),read,h,bound,valid,w⟩
  · rintro ⟨v,read,h,bound,valid,_⟩
    exact ⟨⟨_,read⟩,h,bound,valid⟩

theorem read (v : Output P) (answer : answers l known q v) :
    ∃ c account, l.book.history q.key q.cut known = .ok c ∧
      c.bindAccount q.terms q.order = .ok account ∧
      account.claims q.file q.cut known = .ok v.2 ∧
      Target.ofRef v.2.ref = q.key := by
  obtain ⟨_,h,⟨file,c,hist,bound⟩,_,w⟩ := answer
  have result : h.account.claims h.file q.cut known = .ok v.2 :=
    w.2 () () (.report _) rfl
  rw [file] at result
  refine ⟨c,h.account,hist,bound,result,?_⟩
  have same : v.2.ref = h.account.ref := congrArg DefaultInterest.Claims.ref w.1.1
  rw [same]
  have ident : h.account.ref = q.terms.ref := by
    by_cases first : q.terms.ref = c.schedule.ref <;> cases second : q.terms.baseDuringDelay.isSome <;>
      simp [Delay.Case.bindAccount,first,second,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at bound
    rw [first]
    exact (congrArg Account.ref bound).symm
  rw [ident]
  rfl

theorem unique (v w : Output P) (x : answers l known q v) (y : answers l known q w) : v = w := by
  obtain ⟨c,a,h,b,r,_⟩ := read l known q v x
  obtain ⟨d,e,k,t,s,_⟩ := read l known q w y
  cases Except.ok.inj (h.symm.trans k)
  cases Except.ok.inj (b.symm.trans t)
  exact Prod.ext (Except.ok.inj (x.1.symm.trans y.1)) (Except.ok.inj (r.symm.trans s))

variable (b : Book String P) (ns : List (Setoff.Notice P)) (cut : Moment) (queries : I → Query P)

def joint (out : Setoff.Result P × (I → Output P)) :=
  Setoff.evaluate b ns known = .ok out.1 ∧ BatchWitness.common b ns cut known out.1 ∧
  ∀ i, answers out.1 known (queries i) (out.2 i)

theorem criterion :
    (∃ raw book, Setoff.noticeStages b ns known = .ok raw ∧
      Setoff.ReplayedInOrder b ns known (Setoff.byDecision raw) book ∧
      ∀ i, supported book known (queries i)) ↔ ∃ out, joint known b ns cut queries out := by
  constructor
  · rintro ⟨raw,book,plan,steps,valid⟩
    have run := (Setoff.evaluate_iff_steps ..).mpr ⟨raw,plan,steps⟩
    have every := fun i => (single book known (queries i)).mp (valid i)
    exact ⟨(book,fun i => Classical.choose (every i)),run,BatchWitness.joint b ns cut known book run,
      fun i => Classical.choose_spec (every i)⟩
  · rintro ⟨⟨book,v⟩,run,_,all⟩
    obtain ⟨raw,plan,steps⟩ := (Setoff.evaluate_iff_steps ..).mp run
    exact ⟨raw,book,plan,steps,fun i => (single ..).mpr ⟨v i,all i⟩⟩

theorem determined (x y : Setoff.Result P × (I → Output P))
    (left : joint known b ns cut queries x) (right : joint known b ns cut queries y) : x = y := by
  rcases x with ⟨l,v⟩
  rcases y with ⟨r,w⟩
  have eq : l = r := Except.ok.inj (left.1.symm.trans right.1)
  subst r
  exact Prod.ext rfl (funext fun i => unique l known (queries i) _ _ (left.2.2 i) (right.2.2 i))

theorem sameDebt (x : Setoff.Result P × (I → Output P)) (ok : joint known b ns cut queries x)
    (i j : I) (same : (queries i).key = (queries j).key) (time : (queries i).cut = (queries j).cut) :
    (x.2 i).1 = (x.2 j).1 := by
  have a := (ok.2.2 i).1
  rw [same,time] at a
  exact Except.ok.inj (a.symm.trans (ok.2.2 j).1)

end Obligations.Audit.BatchLiability
