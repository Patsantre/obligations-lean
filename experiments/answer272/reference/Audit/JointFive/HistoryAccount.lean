import Audit.JointFive.History

namespace Obligations.Audit.JointFive.Replay
open Trial272

def reciprocal (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [goods,paid,q,decl] =>
    let dec := if on decl then
        some (ReciprocalPerformance.Declaration.mk .suspend (.received 2) 10 none)
      else none
    match History.Delivery.collect (Exchange.journal goods paid) ev.cut.day q dec with
    | some x => one x
    | none => []
  | _ => []

def transfers (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [steps,deals,order] =>
    let raw := BookPair.history (History.Transfers.closed.moves.take steps)
    let h := if on order then raw else {raw with immediate := []}
    let ds := [BookPair.ab,BookPair.ba,BookPair.again].take deals
    let moment : Surety.Moment := ⟨14,2⟩
    let each := bit (BookPair.passed BookPair.g .withoutConsent moment h "фонд" ds)
    match History.Transfers.pay h ds with
    | some p => one [each,1,bit (p == "Б")]
    | none =>
      match BookPair.report BookPair.g .withoutConsent moment h "фонд" ds with
      | .ok .noOrderedPairing => one [each,2,2]
      | .ok (.refused ..) => one [each,3,2]
      | .error .inconsistentMainHistory => one [each,4,2]
      | _ => []
  | _ => []

end Obligations.Audit.JointFive.Replay
