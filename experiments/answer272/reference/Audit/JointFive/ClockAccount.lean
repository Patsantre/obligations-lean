import Audit.JointFive.ClockBindings
namespace Obligations.Audit.JointFive.Replay
open Trial272

def stamp (day ordinal : Nat) : IndependentGuarantee.Commencement.Stamp :=
  ⟨day,if ordinal == 9 then none else some ordinal⟩

def givenCall (ev : Input) : Dispatch.Call :=
  ⟨stamp 14 (ev.history.2.getD 0 9),
    stamp ev.cut.day (ev.history.2.getD 1 9),.independent⟩

def presentation (ev : Input) : Outcomes :=
  let call := givenCall ev
  let limits := Dispatch.limits call 400
  match Clockwise.P133 ev,limits with
  | [[strict,wired,_,_]],[a] => one [strict,wired,a,a]
  | [[strict,wired,_,_]],[a,b] => one [strict,wired,min a b,max a b]
  | _,_ => []

/-- Крайние достройки одного и того же дня.
9 обозначает пропуск в исходной шкале точных мест 0..8.
Для двух пропусков рассматриваются оба порядка. -/
def timeArithmetic (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [sent,called] =>
    let earliest := if sent == 9 then 0 else sent
    let latest := if sent == 9 then 10 else sent
    let start := if called == 9 then 0 else called
    let stop := if called == 9 then 9 else called
    let certain := ev.cut.day > 14 || (ev.cut.day == 14 && latest ≤ start)
    let possible := ev.cut.day > 14 || (ev.cut.day == 14 && earliest ≤ stop)
    let value := if certain then 1 else if possible then 2 else 0
    one [value,value,400*bit certain,400*bit possible]
  | _ => []

end Obligations.Audit.JointFive.Replay
