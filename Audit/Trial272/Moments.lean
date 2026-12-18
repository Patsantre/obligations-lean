import Audit.Trial272.Posting

/-!
Гл. 4 § 4 и гл. 6 § 6. Три юридических события и одно письмо в течение дня 10.
0, 1, 2 — порядок событий внутри дня. Письмо вручено в момент 1.
У срока 3 обозначает вариант до востребования. Допуск по хронологии.
-/
namespace Obligations.Audit.Trial272.Moments
open Transfer
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000

def stamp (k : Nat) : Surety.Moment := ⟨10,k⟩
def caption := "supply/price и advance/refund в день уведомления"
def points := [0,1,2]
def inputs : List Input :=
  points.bind fun m => [20,30,40].bind fun author =>
  points.bind fun basis => points.bind fun opens =>
  [0,1,2,3].filterMap fun due =>
    if basis ≤ opens && opens ≤ due then
      some (hearing caption [author,basis,opens,due] 20 20 m)
    else none

def post (a : Cession.Input) (basis opens due : Nat) : Except Cession.Failure Cession.Raw :=
  let file := Cession.admission a
  let letter := {Cession.letter a.history (Cession.visible a) with delivery := .received (stamp 1)}
  let d := {file with ledger := {file.ledger with notices := [letter]}}
  let duty := Cession.duty a
  let first := {duty with case := {duty.case with schedule := {duty.case.schedule with opens := stamp opens}}}
  let b := {Cession.book a with duties := [first]}
  let g := {Cession.basis a with arisen := stamp basis}
  let dated := fun (n : Setoff.Notice Nat) =>
    if due == 3 then n else {n with active := {n.active with term := .dated [⟨stamp due,50⟩]}}
  Cession.execute a d b g dated

def actual (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [author,basis,opens,due] =>
    let a := billInput 10 author 1 40 60 10 0 0 0 0 ev.reading
    match post a basis opens due with
    | .ok p => one (recordBill a p)
    | .error _ => []
  | _ => []

def independent (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [author,basis,opens,due] =>
    let allowed := match ev.reading with
      | 0 => basis == 0 && opens ≤ 1 && (due == 3 || due == 0)
      | 1 => basis ≤ 1 && opens ≤ 1 && (due == 3 || due == 0)
      | _ => decide (basis ≤ 1)
    one (tally true 60 10 (if author == 40 || allowed then 40 else 0))
  | _ => []

def trial : Trial := ⟨caption,inputs,9,actual,independent,P259.balance⟩

theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl

theorem verified : trial.Verified := trial.verify checked

theorem size : inputs.length = 144 := by rfl

/-- Контроль отвергнутого нами порядка дат. Календарь исходной программы
нормализует срок 1 к открытию 2. Этот результат не расширяет область испытания. -/
def outOfOrder := hearing caption [20,0,2,1] 20 20 2

theorem excluded : outOfOrder ∉ inputs := by
  intro h
  have all : inputs.all (fun ev => ev.history.2 != outOfOrder.history.2) = true := by rfl
  have bad := List.all_eq_true.mp all _ h
  contradiction

theorem normalized :
    (post (billInput 10 20 1 40 60 10 0 0 0 0 2) 0 2 1).toOption.map
      (fun p => (p.2.applied,p.2.ledger.entries.map (fun m => (m.effective.day,m.effective.withinDay)))) =
      some (40, [(10,2)]) := by rfl

end Obligations.Audit.Trial272.Moments
