import Audit.BookEarlyTranche
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PaymentAllocation RecipientPayment SplitTransferAccrual InstallmentTender TimingOfSale
variable {K P I : Type} {s : Sales K P I}

open SplitTransferParagraphs (Outcome)
variable [DecidableEq K] [DecidableEq P] (w : Starts)
def process (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) (e : Evidence) :
    Except (InstallmentTender.Issue K) (Outcome × State s) := do
  let (o,next) ← (SplitTransferAccrual.post st terms t).mapError .posting
  if ¬ accepts w .first t.received.day st next terms e then throw (.timing .first)
  if ¬ accepts w .second t.received.day st next terms e then throw (.timing .second)
  return (o,next)

theorem process_exact (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) (e : Evidence)
    (o : Outcome) (next : State s) :
    process w st terms t e = .ok (o,next) ↔ SplitTransferAccrual.post st terms t = .ok (o,next) ∧
      ∀ i, accepts w i t.received.day st next terms e := by
  cases run : SplitTransferAccrual.post st terms t with
  | error err => simp [process,run,Except.mapError,bind,Except.bind]
  | ok pair =>
    obtain ⟨v,b⟩ := pair
    by_cases first : accepts w .first t.received.day st b terms e <;>
      by_cases second : accepts w .second t.received.day st b terms e <;>
      simp [process,run,Except.mapError,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure,first,second]
    all_goals first
      | rintro rfl rfl i; cases i <;> assumption
      | rintro rfl rfl; exact ⟨.first,first⟩
      | rintro rfl rfl; exact ⟨.second,second⟩

def run (st : State s) (terms : Terms K) :
    List Offer → Except (InstallmentTender.Issue K) (List Outcome × State s)
  | [] => .ok ([],st)
  | (t,e) :: ts => do
    let (o,b) ← process w st terms t e
    let (os,c) ← run b terms ts
    return (o :: os,c)

theorem agrees_with_accrual (st : State s) (terms : Terms K) (ts : List Offer) (os) (c : State s)
    (ok : run w st terms ts = .ok (os,c)) :
    SplitTransferAccrual.replay st terms (ts.map Prod.fst) = .ok (os,c) := by
  induction ts generalizing st os with
  | nil => cases ok; rfl
  | cons pair ts ih =>
    obtain ⟨t,e⟩ := pair
    cases checked : process w st terms t e <;> simp [run,checked,bind,Except.bind] at ok
    rename_i row
    obtain ⟨o,b⟩ := row
    cases rest : run w b terms ts <;> simp [rest,pure,Except.pure] at ok
    rename_i last
    obtain ⟨ys,z⟩ := last
    obtain ⟨rfl,rfl⟩ := ok
    have posted := ((process_exact ..).mp checked).1
    simp [SplitTransferAccrual.replay,posted,ih b ys rest,bind,Except.bind,pure,Except.pure]


theorem point_step (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) (e : Evidence) :
    process point st terms t e = check st terms t e := by
  simp only [process,check,accepts,supported,required,needsConsent,point_exact]

theorem point_run (st : State s) (terms : Terms K) (ts : List Offer) :
    run point st terms ts = InstallmentTender.replay st terms ts := by
  induction ts generalizing st with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    simp only [run,InstallmentTender.replay,point_step,ih]

theorem old_results (st : State s) (terms : Terms K) (ts : List Offer) (os) (c : State s)
    (ok : InstallmentTender.replay st terms ts = .ok (os,c)) :
    run w st terms ts = .ok (os,c) := by
  induction ts generalizing st os with
  | nil => cases ok; rfl
  | cons pair ts ih =>
    obtain ⟨t,e⟩ := pair
    cases checked : check st terms t e <;> simp [InstallmentTender.replay,checked,bind,Except.bind] at ok
    rename_i row
    obtain ⟨o,b⟩ := row
    cases rest : InstallmentTender.replay b terms ts <;> simp [rest,pure,Except.pure] at ok
    rename_i last
    obtain ⟨ys,z⟩ := last
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨post,all⟩ := (check_exact ..).mp checked
    have step := (process_exact w st terms t e o b).mpr ⟨post,fun i => preserve w i _ _ _ _ _ (all i)⟩
    simp [run,step,ih b ys rest,bind,Except.bind,pure,Except.pure]

end Obligations.Audit.BookEarly
