import Audit.BookOrderMixedInterHolderFormerJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
variable (s : Sale P) (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)
def separate (r : Relation) : Queue P → Option (Queue P × Queue P)
  | [] => some ([],[])
  | p :: ps => do
    let ok ← result s p r
    let (a,c) ← separate r ps
    if ok then some (p :: a,c) else some (a,p :: c)

theorem separate_exact (r : Relation) (paid wrong : Queue P) :
    separate s r xs = some (paid,wrong) ↔ Split s r xs paid wrong := by
  induction xs generalizing paid wrong with
  | nil =>
    constructor
    · simp [separate]; rintro rfl rfl; exact .nil
    intro m; cases m; rfl
  | cons p ps ih =>
    constructor
    · cases h : result s p r with
      | none => simp [separate,h]
      | some v =>
        cases k : separate s r ps with
        | none => simp [separate,h,k]
        | some z =>
          obtain ⟨a,c⟩ := z
          have m := (ih a c).mp k
          cases v <;> simp [separate,h,k] <;> rintro rfl rfl
          · exact .reject h m
          exact .keep h m
    intro m
    cases m with
    | keep h g | reject h g => simp [separate,h,(ih _ _).mpr g]

def fixed (r : Relation) (test : Record P → Bool) :=
  readySale s seen b xs && paths s seen &&
  match separate s r xs with
  | none => false
  | some (paid,wrong) =>
    (execute ns seen b paid.length [] paid fun ls out =>
      both (inspect b ns ls (chainFile s) (fun _ => s.id) [deed s])
        (both (scan s ns b [] ls) (constant (test ⟨paid,wrong,ls,out⟩)))).run r

theorem fixed_exact {r : Relation} (hr : chronological r) (test : Record P → Bool) :
    fixed s ns seen b xs r test = (replay s ns seen b xs test).run r := by
  apply Bool.eq_iff_iff.mpr
  rw [fixed,replay,sparse_exact _ hr]
  simp only [both,constant,Bool.and_eq_true,divide_exact _ hr,← separate_exact]
  cases h : separate s r xs with
  | none => simp
  | some z => cases z; simp [and_assoc]
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
