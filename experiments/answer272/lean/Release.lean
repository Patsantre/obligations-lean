import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P262. Для переноса поручительства требуется адресное согласие в срок. Из лимита уже израсходована часть. Чужой залог отдельно не перенесён. -/
def factsP262 (t : Time) (consent repair day explicitN prior : Nat) (q : Ask) : Gate :=
  let continues := on consent && on repair && on explicitN && atMost day 10
  openCase (rule [holds continues,left (put continues 50000) prior,zero,zero]) q
def axesP262 : List Row := [[1],[10],[0],[40],[0],[0],[0,1],[0,1],[8,10,11],[0,1],[20000,50000]]
def askP262 : Ask := inspectOne 1
def judgeP262 (t : Time) : Row → Gate
  | [consent,repair,day,explicitN,prior] => factsP262 t consent repair day explicitN prior askP262
  | _ => halt .shape
def P262 : Guard := wider axesP262 10 (fun x => between 0 x 50000) judgeP262

/-- P263. Права третьего лица проверяются при наличии иных условий прощения. Другой долг сохраняется, цена и штраф следуют одной судьбе. -/
def factsP263 (t : Time) (intact valid : Nat) (q : Ask) : Gate :=
  let uncertain := intact == 2 && on valid
  let leaf := fun ok => rule [holds uncertain,holds (ok && on valid),tie 1 (fun x => .rest 100000 (x*100000)),tie 1 (fun x => .rest 12000 (x*12000)),mark 25000]
  openCase (refineFact intact leaf) q
def axesP263 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1]]
def askP263 : Ask := inspectOne 2
def judgeP263 (t : Time) : Row → Gate
  | [intact,valid] => factsP263 t intact valid askP263
  | _ => halt .shape
def P263 : Guard := profile axesP263 judgeP263

/-- P264. Своевременность и надлежащий адресат проверяются к срезу знаний. Повторный расчёт должен восстановить обе суммы. -/
def factsP264 (t : Time) (day recipient : Nat) (q : Ask) : Gate :=
  let objection := on recipient && between 1 day 15 && visible t day
  let state := if objection then 3 else 1+bit (visible t 15)
  openCase (rule [mark state,due (!objection) 10,due objection 100000,due objection 12000,zero,tie 2 Term.recorded,tie 3 Term.recorded]) q
def axesP264 : List Row := [[1],[10],[0],[12,13,14,15,20],[0],[0],[0,13,15,16],[0,1]]
def askP264 : Ask := inspectOne 5
def judgeP264 (t : Time) : Row → Gate
  | [day,recipient] => factsP264 t day recipient askP264
  | _ => halt .shape
def P264 : Guard := profile axesP264 judgeP264

/-- P265. Каждая независимая неизвестность раскрывается обеими версиями. Достаточно одного пути либо временности для сохранения обязательства. -/
def factsP265 (t : Time) (personal ship permanent : Nat) (q : Ask) : Gate :=
  let possible := personal != 1 && ship != 1 && permanent != 0
  let assured := off personal && off ship && on permanent
  let leaf := fun a b c => rule [holds (possible && !assured),holds (a || b || !c),tie 1 Term.recorded]
  let doc := refineFact personal (fun a => refineFact ship (fun b => refineFact permanent (leaf a b)))
  openCase doc (inspectOne 2)
def axesP265 : List Row := [[1],[1],[0],[1],[0],[0],[0,1,2],[0,1,2],[0,1,2]]
def askP265 : Ask := restrict [(0,[1])] (inspectOne 2)
def judgeP265 (t : Time) : Row → Gate
  | [personal,ship,permanent] => factsP265 t personal ship permanent askP265
  | _ => halt .shape
def P265 : Guard := profile axesP265 judgeP265

/-- P266. Вина покупателя исключает возврат. Риск цены и самостоятельное основание ответственности проверяются отдельно. Расход уже возмещён частично. -/
def factsP266 (t : Time) (buyer retains lost other : Nat) (q : Ask) : Gate :=
  let destroyed := on lost
  let fault := on buyer && destroyed
  let claim := fault || (on other && destroyed)
  openCase (rule [holds claim,zero,holds (!destroyed),due fault 120000,due (destroyed && !fault && off retains) 120000,triggered 0 (18000-5000)]) q
def axesP266 : List Row := [[1],[20],[0],[30],[0],[0],[0,1],[0,1],[0,1],[0,1]]
def askP266 : Ask := inspectOne 4
def judgeP266 (t : Time) : Row → Gate
  | [buyer,retains,lost,other] => factsP266 t buyer retains lost other askP266
  | _ => halt .shape
def P266 : Guard := profile axesP266 judgeP266

/-- P267. Запрет охватывает четыре единицы при обязательности, действии и отсутствии пути. Ранние и поздние отгрузки вычитаются один раз. -/
def factsP267 (t : Time) (alternative binding obstruct : Nat) (q : Ask) : Gate :=
  let stops := live t 10 && on binding && on obstruct && off alternative
  let shipped := 2+put (live t 12) 3
  openCase (rule [holds (!stops),left 10 (shipped+put stops 4),tie 1 Term.recorded]) q
def axesP267 : List Row := [[1],[9,10,12],[0],[30],[0],[0],[0,1],[0,1],[0,1]]
def askP267 : Ask := inspectOne 1
def judgeP267 (t : Time) : Row → Gate
  | [alternative,binding,obstruct] => factsP267 t alternative binding obstruct askP267
  | _ => halt .shape
def P267 : Guard := profile axesP267 judgeP267

/-- P268. До подтверждения причины в день 14 допускаются обе версии при одинаковой возможности немедленной передачи. -/
def factsP268 (t : Time) (wrongful : Nat) (q : Ask) : Gate :=
  let known := visible t 14
  let leaf := fun bad => rule [holds (!known),holds bad,tie 1 (fun x => .recorded (1+4*x)),unit]
  openCase (refineFact (if known then wrongful else 2) leaf) (inspectOne 2)
def axesP268 : List Row := [[1],[12],[0],[13,14,30],[0],[0],[0,1]]
def askP268 : Ask := restrict [(0,[1])] (inspectOne 2)
def judgeP268 (t : Time) : Row → Gate
  | [wrongful] => factsP268 t wrongful askP268
  | _ => halt .shape
def P268 : Guard := profile axesP268 judgeP268

/-- P269. Сохранение из-за поведения должника отделено от восстановления после снятия запрета. Исключения значимы лишь для ранее прекращённой части. -/
def factsP269 (t : Time) (wrong excludes lift : Nat) (q : Ask) : Gate :=
  let lifted := live t 15 && on lift
  let leaf := fun blocked =>
    let stays := on wrong
    let returns := !stays && lifted && !blocked
    let reason := if !lifted then 5-bit stays else if stays then 1 else 2+bit blocked
    rule [mark reason,mark (1+put (stays || returns) 4),mark (1+put (lifted && (stays || returns)) 4)]
  openCase (refineFact excludes leaf) q
def axesP269 : List Row := [[1],[14,15],[0],[30],[0],[0],[0,1],[0,1,2],[0,1]]
def askP269 : Ask := inspectOne 1
def judgeP269 (t : Time) : Row → Gate
  | [wrong,excludes,lift] => factsP269 t wrong excludes lift askP269
  | _ => halt .shape
def P269 : Guard := profile axesP269 judgeP269

/-- P270. Оба признака личной связи проверяются с учётом даты смерти и доказательства. При пробеле числовые поля служебные. -/
def factsP270 (t : Time) (needs tied : Nat) (q : Ask) : Gate :=
  let occurred := live t 12
  let personal := on needs || on tied
  let independent := off needs && off tied
  let openN := occurred && (!visible t 14 || (!personal && !independent))
  let state := if openN then 3 else if occurred then 2-bit personal else 0
  let doc := rule [mark state,due (!occurred) 8,due (on state) 8,due (state == 2) 8]
  openCase doc q
def axesP270 : List Row := [[1],[11,12],[0],[13,14],[0],[0],[0,1,2],[0,1,2]]
def askP270 : Ask := restrict [(0,[3])] (inspectOne 3)
def judgeP270 (t : Time) : Row → Gate
  | [needs,tied] => factsP270 t needs tied askP270
  | _ => halt .shape
def P270 : Guard := profile axesP270 judgeP270

/-- P271. Выбранная роль определяет сторону смерти, восемь неисполненных единиц распределяются ровно один раз. -/
def factsP271 (t : Time) (who required linked : Nat) (q : Ask) : Gate :=
  let affected := who != 2
  let ends := on required || on linked
  let state := 2-bit ends
  openCase (rule [due (on who) state,due (off who) state,due (affected && ends) 8,due (affected && !ends) 8,sumLeft 8 2 3]) q
def axesP271 : List Row := [[1],[12],[0],[14],[0],[0],[0,1,2],[0,1],[0,1]]
def askP271 : Ask := restrict [(0,[3]),(1,[3])] (inspectOne 3)
def judgeP271 (t : Time) : Row → Gate
  | [who,required,linked] => factsP271 t who required linked askP271
  | _ => halt .shape
def P271 : Guard := profile axesP271 judgeP271

/-- P272. Ликвидация и исключение отличны от начала процедуры и реорганизации. Для специального плательщика обычный режим не разрешает сумму. -/
def factsP272 (t : Time) (kind ordinary entry noOther : Nat) (q : Ask) : Gate :=
  let relevant := before kind 2
  let pending := relevant && (!visible t 14 || (on entry && on kind && ordinary == 2))
  let applies := relevant && on entry && !pending
  let outside := applies && (off noOther || (on kind && off ordinary))
  let state := put pending 2 + put outside 3 + bit (applies && !outside)
  let doc := rule [mark state,due (off state) (10-2),due (on state) (10-2)]
  openCase doc (if outside then fun _ => .inapplicable else q)
def axesP272 : List Row := [[1],[12],[0],[13,14],[0],[0],[0,1,2,3],[0,1,2],[0,1],[0,1]]
def askP272 : Ask := restrict [(0,[2,3])] (inspectOne 1)
def judgeP272 (t : Time) : Row → Gate
  | [kind,ordinary,entry,noOther] => factsP272 t kind ordinary entry noOther askP272
  | _ => halt .shape
def P272 : Guard := profile axesP272 judgeP272

end Ledger
