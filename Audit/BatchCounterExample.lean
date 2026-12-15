import Audit.BatchCounterSeries
import Audit.BatchSetoffProbe

namespace Obligations.Audit.BatchCounterExample
open BatchCounterBands BatchCounterSeries BatchSetoffProbe
open BatchAssignedTests (advance)
open BatchAfterTests (firstDocs)
open BatchSetoffTrace
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def loan := Setoff.Claim.ofInstallments "заём" "рубль" advance
def rent := Setoff.Claim.ofInstallments "аренда" "рубль" advance
def gap : Discharge.Record String String :=
  ⟨loan.target,"оплата",⟨7,0⟩,.part ⟨50,100⟩,.decided true ⟨7,0⟩,
    .performance (.decided true ⟨7,0⟩) (.decided true ⟨7,0⟩)⟩

def book : Discharge.Book String String :=
  let duty := fun k => Discharge.Duty.mk
    {schedule := Delay.Schedule.ofInstallments k "просрочка" advance 8 ⟨10,0⟩} true
  {duties := [duty "заём",duty "аренда"],records := [gap]}

def f :=
  let x := BatchSetoffProbe.file firstDocs
  {x with template := {x.template with other := book}}

def dir : Directory String :=
  ⟨fun k => if k = loan.target then loan else rent,
    fun k => ⟨k.contract,k,⟨1,0⟩,true⟩⟩

def i1 : Instruction String := ⟨loan.target,first⟩
def i2 : Instruction String := ⟨rent.target,{second with limit := some 150}⟩
def i3 : Instruction String := ⟨loan.target,third⟩
def series := [i1,i2,i3]
def m (id : String) (day a b n : Nat) : Setoff.Match :=
  ⟨id,⟨7,0⟩,⟨day,0⟩,a,b,n,("подряд","цена")⟩
def v1 : Posting String :=
  ⟨loan.target,⟨"1з",8,[m "1з" 8 0 400 50,m "1з" 8 100 450 50]⟩⟩
def v2 : Posting String := ⟨rent.target,⟨"2з",9,[m "2з" 9 0 500 150]⟩⟩
def v3 : Posting String := ⟨loan.target,⟨"3з",10,[m "3з" 10 150 650 100]⟩⟩
def rows := [v1,v2,v3]

theorem firstRun : replay f dir [] 0 [i1] = some [v1] := by rfl
theorem run : replay f dir [] 0 series = some rows := by rfl

end Obligations.Audit.BatchCounterExample
