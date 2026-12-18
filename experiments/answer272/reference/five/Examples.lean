import GuardLinks
import Compare

/-! Названия в этом файле связывают уже заданные примеры с протоколом.
В предикаты передаются только факты получателя и предложенные строки. -/
namespace Trials
open Whole Experiment
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def early : Interest := ⟨true,none,3,0⟩
def late : Interest := ⟨true,none,4,0⟩
def low : Row := [2,200,200]
def high : Row := [2,201,201]

/-- Старый контроль пропускает одну строку. Каждая предъявленная
строка обоснована. Положительная версия осталась без строки. -/
theorem loss17744 :
    previous .interest [[1,4,0,4,0,0,1,2,3,0],low] = [[3],[]] ∧
    backed early.rule [low] = true ∧ covers early.rule [low] = false ∧
    screenOriginal .interest [1,4,0,4,0,0,1,2,3,0] [low] =
      [[4,0,1,0],[],[0,1],[1],[],[1,0]] ∧
    common early.rule.see [low] = some 200 ∧ answer early.prepare [low] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- На дне 4 строка 200 покрывает сразу обе версии. Добавление 201
не влияет на покрытие и нарушает обоснованность. -/
theorem extra17745 :
    previous .interest [[1,4,0,4,0,0,1,2,4,0],low,high] = [[3,1],[]] ∧
    backed late.rule [low,high] = false ∧ covers late.rule [low,high] = true ∧
    screenOriginal .interest [1,4,0,4,0,0,1,2,4,0] [low,high] =
      [[5,0,1,0],[],[0,1],[],[1],[1,1],[0,0]] ∧
    answer late.prepare [low] = some 200 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sets :
    classify early.prepare [] = .absent ∧
    classify early.prepare [low,low] = .missing ∧
    classify early.prepare [low,high] = .uncertain ∧
    classify early.prepare [high,low,high] = .uncertain ∧
    repeats [high,low,high] = true ∧
    answer (charge 1 2 3 100) [[2,200,100]] = some 100 ∧
    classify (charge 1 2 3 37) [low] = .precision ∧
    answer (charge 1 2 4 37) [[2,200,163]] = some 163 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem proofStatus :
    accepts (charge 1 0 3 0) [[0,200,200]] = true ∧
    accepts (charge 1 1 3 0) [[1,201,201]] = true ∧
    accepts (charge 1 1 3 0) [[1,200,200]] = false ∧
    accepts early.prepare [[0,200,200],[1,201,201]] = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def collapsed : Rule :=
  ⟨[false],fun _ r => early.fits false r || early.fits true r, early.rule.see⟩

/-- При преждевременном объединении версий даже двусторонняя проверка
может пропустить потерю 201. Условие Functional существенно. -/
theorem whySeparate :
    valid collapsed [low] = true ∧ ¬ Exact collapsed [low] ∧ ¬ Functional collapsed := by
  refine ⟨rfl,fun h => ?_,fun h => ?_⟩
  · exact (show high ∉ [low] by decide) ((h high).mpr ⟨false,by simp [collapsed],rfl⟩)
  · exact (show low ≠ high by decide) (h false (by simp [collapsed]) low high rfl rfl)

/-- Обе универсальные части истинны на пустых множествах. -/
theorem noVersion :
    let z := {early.rule with branches := []}
    backed z [] = true ∧ covers z [] = true ∧ valid z [] = false ∧
      classify (.ok z) [] = .noBranch := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def zero : Row := [1,60,0,30,60,50,90,0,0]
def used : Row := [1,60,40,30,20,10,50,1,2]
def future : Row := [1,60,0,30,60,0,90,0,0]

theorem deadline20688 :
    previous .transfer [[1,20,0,20,0,0,9,9,10],used] = [[3],[]] ∧
    screenOriginal .transfer [1,20,0,20,0,0,9,9,10] [used] =
      [[6,0,1,0],[],[0],[0],[0],[0]] ∧
    answer (account 9 9 10 10 20 20 20 .author) [zero] = some 60 ∧
    answer (account 9 9 10 10 20 20 20 .inclusive) [zero] = some 60 ∧
    answer (account 9 9 10 10 20 20 20 .other) [used] = some 20 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem ground20772 :
    previous .transfer [[1,20,0,20,0,0,9,10,0],zero] = [[3],[]] ∧
    screenOriginal .transfer [1,20,0,20,0,0,9,10,0] [zero] =
      [[6,0,1,0],[],[0],[0],[0],[0]] ∧
    answer (account 9 10 0 10 20 20 20 .author) [used] = some 20 ∧
    answer (account 10 10 0 10 20 20 20 .author) [zero] = some 60 ∧
    answer (account 10 10 0 10 20 20 20 .inclusive) [used] = some 20 ∧
    answer (account 9 11 0 10 20 20 20 .author) [zero] = some 60 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Опровержение чернового условия «всегда 50». На день 20 известная
будущая дата ещё не даёт актива. Старый локальный баланс отклоняет
верную расширенную строку. Узкий вопрос об остатке у цессионария
в двух записях даёт одинаковые 60. -/
theorem horizon :
    let f : Transfer := ⟨9,21,0,10,20,20,20,.other⟩
    Transfer.ledger true f.barred zero = true ∧
    Transfer.ledger true f.barred future = false ∧
    previous .transfer [[1,20,0,20,0,2,9,21,0],future] = [[1],[]] ∧
    previous .transfer [[1,20,0,20,0,2,9,21,0],zero] = [[3],[]] ∧
    f.rule.see zero = f.rule.see future ∧
    accepts f.prepare [zero] = false ∧
    answer f.prepare [future] = some 60 ∧
    answer (account 9 21 0 10 20 21 21 .other) [zero] = some 60 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- При одном наборе дат заявление 19-го и 20-го даёт разные решения.
Незнание на дату оценки и нарушение хронологии остаются отдельными. -/
theorem serviceAndClaim :
    answer (account 9 9 10 11 20 20 20 .author) [used] = some 20 ∧
    answer (account 9 12 20 10 19 20 20 .other) [zero] = some 60 ∧
    answer (account 9 12 20 10 20 20 20 .other) [used] = some 20 ∧
    classify (account 9 12 11 10 20 20 20 .other) [used] = .badOrder ∧
    classify (account 9 12 20 10 20 20 19 .other) [used] = .pending := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end Trials
