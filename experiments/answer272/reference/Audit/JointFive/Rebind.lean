import Lean

/-! Повторное применение существующих исполнимых определений с одним
новым правилом. Объявления исходной модели и их типы неизменны.
Каждое новое определение проходит addDecl ядра. -/
namespace JointCopy
open Lean

def key (s : String) : Name :=
  (s.splitOn ".").foldl (fun n f => match f.toNat? with
    | some i => Name.num n i
    | none => Name.str n f) .anonymous

def paths (nodes : List (String × String)) (ns replacement : Name) : CoreM Unit := do
  let mut renamed : NameMap Name := {}
  let mut initial := true
  for (src,name) in nodes do
    let id := key src
    let dest := ns ++ key name
    let .defnInfo old ← getConstInfo id | throwError "not executable {id}"
    unless old.safety == .safe && !(← getEnv).isProjectionFn id do
      throwError "cannot rebind {id}"
    let mut body := old.value
    if initial then
      let .defnInfo v ← getConstInfo replacement | throwError "no replacement"
      unless v.safety == .safe && old.levelParams.length == v.levelParams.length do
        throwError "wrong replacement {replacement}"
      body := .const replacement (old.levelParams.map Level.param)
      initial := false
    else
      body := body.replace fun e => match e with
        | .const n u => (renamed.find? n).map (fun next => Expr.const next u)
        | _ => none
      if body == old.value then throwError "no prior edge into {id}"
    let next := {old with name := dest,value := body,all := [dest]}
    addAndCompile (.defnDecl next)
    renamed := renamed.insert id dest

end JointCopy
