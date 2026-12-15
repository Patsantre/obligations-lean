#!/usr/bin/env bash
# Проверка рабочей модели по корням библиотеки Obligations из lakefile.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
lake_bin=${LAKE:-lake}
"$lake_bin" build
python3 - <<'PY' | "$lake_bin" env lean --stdin
from pathlib import Path
import re
lake = Path('lakefile.lean').read_text()
section = lake.split('lean_lib Obligations where', 1)[1].split('lean_lib ', 1)[0]
roots = list(dict.fromkeys(re.findall(r'`([A-Za-z0-9_.]+)', section)))
if not {'Obligations','Audit.SystematicSuccession','Audit.SellerJournalTests'} <= set(roots):
    raise SystemExit('Не удалось прочитать корни рабочей модели')
sources = [Path('Obligations.lean')]
for directory in ['Obligations', 'Audit']:
    sources.extend(sorted(p for p in Path(directory).rglob('*.lean')
                          if 'Baseline323d2da' not in p.parts))
expected = ['.'.join(p.with_suffix('').parts) for p in sources]
print('import Lean.Elab.Print')
for root in roots:
    print('import', root)
# Ограничиваем глубину литерала массива при проверке ядром Lean.
chunks = []
for i in range(0, len(expected), 128):
    name = f"expectedModules{i}"
    chunks.append(name)
    print("def", name, ": Array Lean.Name := #[" + ",".join("`"+n for n in expected[i:i+128]) + "]")
print(r"""
open Lean Lean.Elab.Command
open Obligations.Audit.Paragraphs
example : count .notion + count .performance + count .security + count .succession +
    count .liability + count .termination = 105 := rfl
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let loaded := env.header.moduleNames.foldl (fun (acc : NameSet) n => acc.insert n) {}
  for name in (EXPECTED) do
    unless loaded.contains name do throwError "В сборке отсутствует модуль {name}"
  let mut registry : CollectAxioms.State := {}
  for name in #[``Obligations.Audit.Paragraphs.entry,``Obligations.Audit.Paragraphs.book,
      ``Obligations.Audit.ParagraphSources.rootParts] do
    registry := ((CollectAxioms.collect name).run env).run registry |>.2
  for ax in registry.axioms do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      logError m!"Реестр использует {ax}"
  logInfo m!"Реестр 105 параграфов, зависимости {registry.axioms.toList}"
  let mut modules := 0
  let mut count := 0
  let mut checked := 0
  let mut unsafeCount := 0
  let mut state : CollectAxioms.State := {}
  for i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    unless name.getRoot == `Audit || name.getRoot == `Obligations do continue
    modules := modules + 1
    let some data := env.header.moduleData[i]? | throwError "Нет данных модуля {name}"
    for c in data.constants do
      if let .thmInfo _ := c then count := count + 1
      if c.isUnsafe then
        unsafeCount := unsafeCount + 1
        continue
      checked := checked + 1
      -- Проверяем также определения и аксиомы, до которых не доходят теоремы.
      let prev := state.axioms.size
      state := ((CollectAxioms.collect c.name).run env).run state |>.2
      for ax in state.axioms[prev:] do
        unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
          logError m!"{name}, {c.name} использует {ax}"
  if count == 0 then throwError "Теоремы не найдены"
  logInfo m!"Проверено объявлений {checked}, вне логического ядра (unsafe) {unsafeCount}"
  logInfo m!"Модулей {modules}, теорем {count}, зависимости {state.axioms.toList}"
""".replace("EXPECTED", " ++ ".join(chunks)))
PY
# Один объект доказательства объединяет реализацию реестра с отмеченными положениями.
python3 Audit/verify-points.py | cmp Audit/Points.md -
python3 Audit/verify-points.py --lean | "$lake_bin" env lean --stdin
