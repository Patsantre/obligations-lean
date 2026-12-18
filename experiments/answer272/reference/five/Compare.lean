import Filed

/-!
Испытательный стенд. Первый результат даёт новая проверка.
Во втором, независимом вычислении применяются только прежние флаги
ширины и инварианта и отдельные проверки GuardCases.
Обработка старого контроля не вызывает новых ограничений и наоборот.
-/
namespace Experiment
open Whole Obligations.Audit Obligations.Audit.Trial272 Obligations.Audit.JointFive.Replay
set_option autoImplicit false

/-- Первая строка во входном пакете содержит только сведения дела.
Остальные строки являются предлагаемой ведомостью. -/
def now (f : Form) (file : Bool) : Sheet → Sheet
  | v::s => if file then screenOriginal f v s else screen f v s
  | [] => []

/-- На дополнительных входах это только локальный контроль строк,
без утверждения об их включении в исходную сетку Б.5. -/
def oldFlags (f : Form) (v : Row) (s : Sheet) : Row :=
  match f with
  | .interest => B5.flags 219 Charge.P219.trial v s
  | .transfer => B5.flags 259 revisedP259 (v.take 9) s
  | .examination => B5.flags 137 Review.P137.trial v s
  | .suspension => B5.flags 144 revisedP144 v s
  | .deposit => B5.flags 159 Reserve.P159.trial v s

def legacy (f : Form) (v : Row) (s : Sheet) : Row :=
  match f,s with
  | .examination,[r] => B5.GuardCases.evaluate ([137] ++ v.drop 6 ++ r)
  | .deposit,[r] => B5.GuardCases.evaluate ([159,v.getD 1 0] ++ v.drop 6 ++ r)
  | .suspension,rs =>
    if (rs.length == 1 || rs.length == 2) && rs.all (fun r => r.length == 3) then
      B5.GuardCases.evaluate ([144,v.getD 1 0] ++ v.drop 6 ++ rs.join)
    else []
  | _,_ => []

def previous (f : Form) : Sheet → Sheet
  | v::s => [oldFlags f v s,legacy f v s]
  | [] => []

end Experiment
