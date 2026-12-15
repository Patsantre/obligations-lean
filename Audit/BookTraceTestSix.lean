import Audit.BookTraceHearings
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


def fieldsOf (u : Request) :=
  [u.history.collectible,u.history.lower,u.history.upper,u.history.concurrent,
    u.cut.day,u.cut.withinDay,u.knownThrough.day,u.knownThrough.withinDay]

theorem fields_exact (u v : Request) : fieldsOf u = fieldsOf v ↔ u = v := by
  constructor
  · rcases u with ⟨⟨a,b,c,d⟩,⟨e,f⟩,⟨g,h⟩,⟨⟩⟩
    rcases v with ⟨⟨i,j,k,l⟩,⟨m,n⟩,⟨o,p⟩,⟨⟩⟩
    simp only [fieldsOf,List.cons.injEq,and_true]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl
  exact congrArg fieldsOf

variable {I J : Type}
def checkTargets (u : J → Request) (target : J → Nat) (js : List J) :=
  js.all (fun i => decide (minimum (u i) ≤ target i ∧ target i ≤ maximum (u i))) &&
  js.all (fun i => js.all (fun j => decide (fieldsOf (u i) = fieldsOf (u j) → target i = target j)))

theorem check_exact (u : J → Request) (target : J → Nat) (js : List J) (all : ∀ j, j ∈ js) :
    checkTargets u target js = true ↔ fitsTargets u target := by
  simp only [checkTargets,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,fields_exact, fitsTargets]
  exact ⟨fun h => ⟨fun i => h.1 i (all i),fun i j => h.2 i (all i) j (all j)⟩,
    fun h => ⟨fun i _ => h.1 i,fun i _ j _ => h.2 i j⟩⟩

variable (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (xs : J → Lawsuits String Party) (target : J → Nat)
  (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)

def testSix :=
  Desk.compact fs held sarbash ids &&
    (test (totals fs) && checkTargets (requestList fs atFile xs) target js)

theorem testSix_exact (allFiles : ∀ i, i ∈ ids) (allHearings : ∀ j, j ∈ js) :
    testSix fs held atFile xs target test ids js = true ↔
      withHearings fs held atFile xs target (fun x => test x = true) := by
  rw [testSix,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    check_exact _ _ _ allHearings,hearings_exact]

end OriginTrace
end Obligations.Audit.BookFill.Intake
