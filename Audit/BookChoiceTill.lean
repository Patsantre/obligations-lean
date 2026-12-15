import Audit.BookChoicePrepare
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def atCounter (t : BookSanctions.Terms String String) : Till String Nat :=
  {counter with file := {BookCashTests.d with sanction := t}}

theorem counter_open (t : BookSanctions.Terms String String)
    (kind : t = pending ∨ t = tiny ∨ t = policy) (valid : BookSanctions.valid (ctx t)) : TillLink (atCounter t) (ctx t) := by
  refine ⟨⟨rfl,?_,BookCashTests.separate,.head _,rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨u,v,w,a,b,c,d,e,k,l,m,old,n,o,p,q,s⟩ := BookCashTests.admitted
  refine ⟨u,v,w,a,b,c,d,e,k,l,m,?_,n,o,p,q,s⟩
  obtain ⟨_,f,g,h,i,j,y,_,z⟩ := valid
  refine ⟨old.1,f,g,h,i,j,y,?_,z⟩
  rcases kind with rfl | rfl | rfl <;> rfl

end Obligations.Audit.BookFill.ChargeTests
