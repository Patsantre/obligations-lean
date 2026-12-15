import Audit.BookFillPathBlock
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open ClaimTransfer DebtAssumption
variable {P : Type} [DecidableEq P]
variable (path : DebtPath P) (price : BookDeposit.Ledger P) (j : BookCash.Attempt String P)
local notation "U" => path.change
local notation "E" => path.estate
local notation "B" => path.running
local notation "D" => path.decision
variable (t : BookReadings.Terms) (r : Profile)
local notation "J" => pathBlock P
local notation "I" => pathRows path price j

theorem path_legal (ok : PathOK path) (attempt : AttemptOK price j) :
    Block.valid t r J I := by
  have self (time : Moment) : time.before time = false := by simp [Moment.before]
  intro i
  cases i
  · exact ⟨ok.clock,self _,ok.distinct,ok.incoming,ok.different,rfl,rfl,rfl,ok.consent,rfl,rfl⟩
  · exact ⟨ok.posted,ok.mode,ok.time,ok.incoming,rfl⟩
  · exact ⟨ok.posted,rfl,rfl,rfl,rfl,rfl⟩
  · have clock : (E).cut.before (U).cut = false ∧ (E).occurred.before (U).cut = false ∧
        (E).occurred ≠ (U).cut ∧ (E).known.before (E).occurred = false := by
      have later := ok.later
      have occurred := ok.occurred
      have known := ok.knowledge
      simp [Moment.before] at later occurred known ⊢
      refine ⟨by omega,by omega,?_,by omega⟩
      intro eq
      rw [eq] at later
      omega
    refine ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,⟨ok.different,ok.creditor,ok.predecessor⟩,
      ⟨clock.1,ok.knowledge,clock.2.1,?_,self _,self _⟩,ok.accepted,ok.visible,clock.2.2.2⟩
    change (!false && (E).occurred == (U).cut) = false
    simp [clock.2.2.1]
  let f := (attemptInput price j).book
  let time := snapshot price
  have result := f.agreement.ordinary_decision f.facts time time time none (self _) (self _)
    attempt.sides attempt.buyer attempt.seller rfl rfl rfl rfl rfl (by intro z h; contradiction)
  have miss : ordinaryOutcome f.agreement.signers f.agreement.business time time none
      f.agreement.notBefore = (attemptInput price j).formation := by
    change ordinaryOutcome .debtors _ _ _ none none = _
    simp [ordinaryOutcome,self,Id.run,attemptInput,time]
  refine ⟨attempt.check,rfl,result.trans (congrArg Except.ok miss),rfl,rfl,rfl,rfl,?_,self _⟩
  intro bad; cases bad

theorem path_exists (ok : PathOK path) (attempt : AttemptOK price j) :
    ∃ answers, Block.solved t r J I answers := by
  have valid := path_legal path price j t r ok attempt
  have localW (i : PathKey) := ((J).cell i).registered.realizable (entry _).proved
    (Block.request t r J I i) (valid i)
  exact ⟨fun i => Classical.choose (localW i),fun i => Classical.choose_spec (localW i)⟩

end Obligations.Audit.BookFill
