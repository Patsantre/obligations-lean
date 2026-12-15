import Audit.BookPackageTests
import Audit.SystematicLiability
namespace Obligations.Audit.BookRestored
open Damages
open Surety (Moment)

def date : Moment := ⟨25,0⟩
def ref := CoverDamageExamples.endWork.ref
def head (name : String) (n : Nat) : Head String :=
  ⟨name,date,.decided true date,.actual (.established n date)⟩

def file (a b p : Nat) : File String String :=
  {ref,market := {place := "Тула",currency := "рубль"},completeThrough := date,
   heads := [head "A" a,head "B" b,⟨"P",date,.decided true date,.estimatedProfit (.established p date)⟩]}

def restored (name : String) (amount : Nat) : Receipt String String :=
  ⟨ref,name,"рубль",date,date,.restored name,amount⟩

def net (a b p x y : Nat) :=
  ((file a b p).assessLoss [restored "A" x,restored "B" y] date date).map Loss.net

set_option maxRecDepth 8192
set_option maxHeartbeats 600000
theorem formula (a b p x y : Nat) :
    net a b p x y = .ok ((a-x)+(b-y)+p) := by
  let q := 0+0+0+p
  let full := max q 0
  change Except.ok (((0+a+b+0)-(0+min a (0+x)+min b (0+y)+min 0 0) + full) -
    (0+(full-max (q-0) 0))) = (Except.ok ((a-x)+(b-y)+p) : Except (Issue String) Nat)
  congr 1
  omega

end Obligations.Audit.BookRestored
