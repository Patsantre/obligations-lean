import Audit.BookFillFinalRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]
variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
local notation "A" => f.account
local notation "N" => f.notice
local notation "B" => f.book
local notation "D" => f.date
local notation "V" => f.provider
local notation "E" => f.vote
variable (x : FinalAnswers P)
set_option maxHeartbeats 1500000

def finalLaw :=
  (x .support).balances .first = .ok f.account.rest ∧
  (x .support).balances .second = .ok (x .endings .beforeBoth).1 ∧
  (x .endings .beforeBoth).1 = f.account.due - f.account.rest ∧
  x .endings .afterBoth = (0,7) ∧
  (x .thing).1 = f.account.key.creditor ∧ ¬(x .thing).2 false ∧
  x .risk .award = .ok f.account.due ∧ x .risk .balance = .ok f.account.rest ∧
  (∀ stage, observe A (BookExit.reading r) f.part stage = .ok (liftPosition A (x .accord stage))) ∧
  (x .posting).applied f.notice.id = 0 ∧ x .bar = [] ∧
  (x .assigned).1 = f.assignment.applied ∧ (x .assigned).2 = f.assignment.holderRemaining ∧
  (x .title).owner = V ∧ (x .title).principalBalance = f.account.due ∧
  (x .title).coveredDue = f.account.rest ∧ (x .title).againstSurety = none ∧
  (∃ z b, changed A V E z ∧ x .novation (instrument A V) = .ok b ∧
    (instrument A V ∈ z.carried ↔ b = true)) ∧
  replay A f.objected f.intact = .ok (translate A (x .release)) ∧
  ((translate A (x .release)).2.2 < f.account.due ↔ f.objected = false ∧ f.intact = true)

theorem final_read (ok : FinalOK f r) (sol : finalSolved f t r x) : finalLaw f r x := by
  have same := final_equal f t r x ok sol
  obtain ⟨u,v,hu,hv,_,_,one,two,three,_,last⟩ :=
    (support_exact A f.sequence).mpr ⟨ok.first,ok.second,ok.diff⟩
  obtain ⟨_,m,hm,who,no⟩ := (race_exact A f.rival).mpr ok.priority
  obtain ⟨riskOut,hr,_,award,balance⟩ := (risk_exact A).mpr ⟨ok.contract,ok.award,ok.balance⟩
  obtain ⟨⟨a,ha,stages⟩,_⟩ :=
    (accord_exact A (BookExit.reading r) f.part _).mpr ⟨ok.accord,rfl⟩
  obtain ⟨z,run,empty⟩ := barred_run f r ok
  have posted : 2 * z.applied f.notice.id = 2 * (x .posting).applied f.notice.id :=
    (sol .posting).2 .entries f.notice.id _ ⟨.head _,z,run,rfl⟩
  have zero : z.applied f.notice.id = 0 := by simp [Setoff.Result.applied,empty]
  have share : (x .assigned).1 = f.assignment.applied := (sol .assigned).1.1
  have total : (x .assigned).1 + (x .assigned).2 = f.assignment.holderBefore :=
    (sol .assigned).1.2.1
  obtain ⟨b,hb,owner,face,cap,_,against⟩ :=
    (BookExit.title_exact A V f.rival 3 V (by decide) ok.outside).mpr ok.held
  obtain ⟨keep,vote⟩ := ok.consent
  obtain ⟨_,newBook,_,transition,_,_,carry⟩ :=
    (novation_exact A V E keep).mpr ⟨ok.outside,ok.changedDebt,vote⟩
  have passed : Except.ok keep = x .novation (instrument A V) :=
    (sol .novation).2 () _ _ ⟨ok.outside,vote.symm⟩
  obtain ⟨_,doc,hd,replayed,_,amount,smaller⟩ :=
    (release_exact A f.objected f.intact _).mpr ⟨ok.released,rfl⟩
  unfold finalLaw
  rw [same .support rfl hu,same .endings rfl hv,same .thing rfl hm,same .risk rfl hr,
    same .accord rfl ha,same .title rfl hb,same .release rfl hd]
  exact ⟨one,two,three,last,who,no,award,balance,stages,by omega,(sol .bar).1,share,
    by unfold AssignedSetoff.Result.holderRemaining; omega,owner,face,cap,
    by simpa using against,⟨newBook,keep,transition,passed.symm,carry⟩,replayed,by rw [← amount]; exact smaller⟩

end Obligations.Audit.BookFill
