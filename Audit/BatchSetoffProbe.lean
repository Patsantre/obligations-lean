import Audit.BatchSetoffSeries
import Audit.BatchAfterTests

namespace Obligations.Audit.BatchSetoffProbe
open BatchSetoffSeries BatchSetoffTrace BatchHandoverTests
open BatchRepaymentTests (source ids)
open BatchAfterTests (firstDocs)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def file (keys : List String) : File String Unit Nat :=
  ⟨plan,docs,source,keys,"наличные",cash,BatchAssignedTests.request 10 false,.sarbash⟩
def first : Filing := ⟨"1з",8,some 100⟩
def second : Filing := ⟨"2з",9,none⟩
def third : Filing := ⟨"3з",10,none⟩

noncomputable def summary (keys : List String) (fs : List Filing) :=
  (replay (file keys) 0 fs).map (fun bs => bs.map fun b => (b.amount,
    b.entries.map fun m => (m.activeStart,m.passiveStart,m.units)))

theorem two :
    summary firstDocs [first,second,third] =
      some [(100,[(0,400,100)]),(250,[(100,500,250)]),(0,[])] := by rfl

theorem paid :
    summary ids [first,second] = some [(100,[(0,400,100)]),(0,[])] := by rfl

end Obligations.Audit.BatchSetoffProbe
