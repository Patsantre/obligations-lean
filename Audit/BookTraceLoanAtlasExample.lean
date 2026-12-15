import Audit.BookTraceLoanAtlasVerdict
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Example.Compare
open Atlas
set_option maxHeartbeats 6000000
def entry (b : Bool) : Atlas.Input :=
  ⟨termsAt day10 7 1400 1600,some .afterLast,if b then .detailed else .original⟩

def query (b : Bool) : Request :=
  ⟨⟨if b then 200 else 500,0,0,200⟩,⟨7,0⟩,⟨8,0⟩,()⟩

def observation (b : Bool) : Protected := ⟨if b then 150 else 50,0⟩
def atDoc (_ : Bool) := ()
def locked (_ : Unit) := false
def cash (_ : Unit → Cash → Nat) := true


theorem queried (b : Bool) : Atlas.read (forms1 ()) (entry b) = some (query b) := by
  cases b <;>
    simp only [Atlas.read,Due.ready,Due.ask,selectedContract,entry,Linked.brief,
      Replay.capture,extractRequest,read1,decode_strip] <;> rfl

theorem ok : checked forms1 atDoc entry [false,true] = true := by
  apply List.all_eq_true.mpr
  intro b _
  change Due.ready (forms1 ()) (entry b).contract = true
  rw [← Atlas.read_some,queried]
  rfl

theorem request_eq : requests forms1 atDoc entry = query := by
  funext b
  simp [requests,atDoc,queried]

theorem same_interval : Atlas.canonical (query true) = Atlas.canonical (query false) := rfl

def outcome (r : Atlas.Reading) :=
  decideRange forms1 locked cash [()] atDoc entry observation [false,true] r () (entry true)

theorem comparison : outcome .full = .interval 150 150 ∧ outcome .interval = .conflict := by
  have yes : testCash forms1 locked [()] cash = true := by
    rw [testCash,(primary105 forms1 locked [()] (by simp)).mpr accepted]
    rfl
  simp only [outcome,decideRange,yes,ok,request_eq,queried,if_true]
  exact ⟨rfl,rfl⟩

def feasible (r : Atlas.Reading) :=
  ∃ g, joint forms1 locked cash atDoc entry observation g ∧ respects r g

theorem distinction : feasible .full ∧ ¬feasible .interval := by
  constructor
  · have eq := verdict_exact forms1 locked cash [()] atDoc entry observation [false,true] .full
      () (entry true) (by simp) (by intro j; cases j <;> simp) 150
    change Verdict.permits 150 (outcome .full) ↔ _ at eq
    rw [comparison.1] at eq
    obtain ⟨g,_,h,r,_⟩ := eq.mp ⟨Nat.le_refl _,Nat.le_refl _⟩
    exact ⟨g,h,r⟩
  rintro ⟨g,⟨k,rule,inside,money,h,obs⟩,same⟩
  obtain ⟨q,n,e,a,_⟩ := obs true
  have eq := verdict_exact forms1 locked cash [()] atDoc entry observation [false,true] .interval
    () (entry true) (by simp) (by intro j; cases j <;> simp) n
  change Verdict.permits n (outcome .interval) ↔ _ at eq
  rw [comparison.2] at eq
  exact eq.mpr ⟨g,q,⟨k,rule,inside,money,h,obs⟩,same,e,a⟩

end Example.Compare
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
