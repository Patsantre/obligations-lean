import Audit.BookProceedsDecision
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def transferReport (d : Distribution) :=
  (document limited d provedIV endDate enteredIV).toOption.bind fun f =>
    f.onTransfer.toOption.map fun s => (s.finding.passes,s.holder,s.holderBalance)

theorem emptyDocument (d : Distribution) (zero : d.remaining.surety = 0) :
    transferReport d = some (false,"П",0) ∧ ¬ sameDocument limited d provedIV endDate enteredIV := by
  rcases d with ⟨_,_,_,_,n⟩
  change n = 0 at zero
  subst n
  refine ⟨rfl,fun h => ?_⟩
  have wrong : some "П" = some "Ц" :=
    congrArg (Option.map (fun x : ClaimTransferConsistency.Result String => x.holder)) h
  exact (by decide : (some "П" : Option String) ≠ some "Ц") wrong

theorem document_iff (e : Edit) (cash : Nat) :
    documented (allocation e cash) ↔ junior e cash < 1000 := by
  obtain ⟨cap,bal,_⟩ := amounts e cash
  constructor
  · rintro ⟨_,_,doc⟩
    apply Classical.byContradiction
    intro h
    exact (emptyDocument _ (by omega : (allocation e cash).remaining.surety = 0)).2 doc
  intro h
  exact evidenceOf _ (joinSpan paidDoc allDoc _ (by omega) (by omega))

theorem report_iff (e : Edit) (cash : Nat) :
    let d := allocation e cash
    transferReport d = if junior e cash < 1000 then some (true,"Ц",min 600 d.remaining.surety)
      else some (false,"П",0) := by
  let d := allocation e cash
  by_cases h : junior e cash < 1000
  · obtain ⟨acct,ok,matchDoc⟩ := (document_iff e cash).mpr h
    obtain ⟨_,_,_,_,_,_,_,_,f,s,read,moved,pass⟩ := ok.registration
    change document limited d provedIV endDate enteredIV = .ok f at read
    change atMove (document limited d provedIV endDate enteredIV) = some (assignedValue d provedIV) at matchDoc
    rw [read] at matchDoc
    simp only [atMove,Except.toOption,bind,Option.bind,moved,pure] at matchDoc
    have eq : (⟨s.holder,s.holderBalance,s.retained,s.otherUnapplied,s.discharged⟩ :
      ClaimTransferConsistency.Result String) = assignedValue d provedIV := Option.some.inj matchDoc
    have who : s.holder = "Ц" := congrArg ClaimTransferConsistency.Result.holder eq
    have amount : s.holderBalance = min 600 d.remaining.surety :=
      congrArg ClaimTransferConsistency.Result.holderLeft eq
    change transferReport d = _
    unfold transferReport
    rw [read,if_pos h]
    simp [Except.toOption,Option.bind,moved,pass,who,amount,d]
  have z : d.remaining.surety = 0 := by
    have eq := (amounts e cash).2.1
    dsimp only [d]
    omega
  dsimp only
  rw [if_neg h]
  exact (emptyDocument d z).1

end Obligations.Audit.BookEarlySale
