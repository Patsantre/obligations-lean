import Audit.JointFive.Clock
import Audit.JointFive.ClockGraph
import Audit.Trial272

/-! Независимая отметка события проверяется по Clock.checked.
Переиздаются все зависимые тела, включая функции, на которые можно
выйти несколькими путями. Исходные определения доступны одновременно. -/
open Lean Lean.Elab.Command
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

run_cmd liftCoreM <| JointCopy.paths JointCopy.clock `Clockwise `Obligations.Audit.JointFive.Clock.checked
