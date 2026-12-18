import Catalog
import Journals

/-! Испытание связи с приложенными записями. На входе новые данные,
которых в старых заголовках нет. Не применяется задним числом. -/
namespace Ledger.Journal
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Details := Row → List Pattern
def attach (m : Menu) (d : Details) : Family :=
  ⟨⟨m.first,d⟩,m.rest.map fun p => ⟨p,d⟩⟩

theorem project_attach (m : Menu) (d : Details) : (attach m d).project = m := by
  cases m with
  | mk a bs =>
    simp [Family.project,attach,List.map_map,Function.comp_def]

def check (g : Gate) (d : Details) (doc : List Packet) : Bool :=
  match g with
  | .stop .. => false
  | .ready m _ _ => packetOK (attach m d) doc

theorem to_summary (g : Gate) (d : Details) (doc : List Packet)
    (ok : check g d doc = true) : accepts g (doc.map Packet.heading) = true := by
  cases g with
  | stop => contradiction
  | ready m q b =>
    have h := header_law (attach m d) doc ok
    rw [project_attach] at h
    exact h

theorem lifted (g : Gate) (d : Details) :
    admissible g = true ↔ ∃ doc, doc ≠ [] ∧ check g d doc = true := by
  cases g with
  | stop => simp [admissible,check]
  | ready m q b =>
    obtain ⟨s,ok,non⟩ := packets_exist (attach m d)
    exact ⟨fun _ => ⟨s,non,ok⟩,fun _ => rfl⟩

theorem read_header (g : Gate) (d : Details) (doc : List Packet)
    (ok : check g d doc = true) :
    answer g (doc.map Packet.heading) ≠ none := by
  have a := to_summary _ _ _ ok
  cases g with
  | stop => contradiction
  | ready m q b =>
    change valid m _ = true at a
    simp [answer,a]

def fields (r : Row) : Pattern := r.map mark

/-- Основное право 0, гарантия 1. Номер перехода в подтверждённом
порядке, стороны и связи со своим основным переходом обязательны.
Без доказательства порядка только сводка числа событий без присвоения
спорных порядковых номеров. -/
def matching (moves transfers proof : Nat) : Details := fun r =>
  let leg := fun book i linked => fields [14,2,book,i+1,i%2,1-i%2,linked]
  if moves > 1 && proof == 0 then [fields [14,2,2,moves,transfers,4]]
  else (List.range moves).map (fun i => leg 0 i 0) ++
    (List.range transfers).map (fun i =>
      leg 1 i (if r.get? 1 == some 1 then i+1 else 0))

/-- Контрольные ключи обоих долгов задаются договором. При ненулевом
зачёте две стороны одной операции в порядке цены и встречного долга.
Последовательность сериализации техническая. -/
def legs (decl : Nat) : Details := fun r =>
  let amount := r.getD 2 0
  if amount == 0 then [] else
  [fields [decl,0,1,10,30,amount,r.getD 4 0],
   fields [decl,0,2,20,10,amount,r.getD 5 0]]

/-- Два расчёта P160 стартуют с одного остатка. Отдельны номера
сценариев, долг и событие, вид операции, сумма, оставшийся фонд. -/
def reserve : Details := fun r =>
  let leg := fun scene kind i free =>
    [mark 3,unit,mark 4,mark 5,mark scene,mark kind,mark (r.getD i 0),balance free 6]
  [leg 0 0 0 10,leg 0 1 1 (10-r.getD 0 0),
   leg 1 1 2 10,leg 1 0 3 (10-r.getD 2 0)]

/-- Ключ продажи 7. Роли и суммы привязаны к дню каждого события.
Две первые записи — установленный технический порядок представления
внутри дня 1. -/
def supply (goods paid requested hold : Nat) : Details := fun _ =>
  [fields [1,7,0,0,1,goods],fields [1,7,1,1,0,paid]] ++
    (if hold == 1 then [fields [2,7,2,1,0,10]] else []) ++
    [fields [2,7,3,0,1,requested]]

/-- Первые два значения — регистрация и предмет потери. При конфликте
номеров обе записи остаются в доказательствах, выплаты из них нет. -/
def damage (ref price earlier : Nat) : Details := fun _ =>
  (if earlier == 1 then
    [fields [if ref == 1 then 3 else 77,if ref == 1 then 1 else 2,24,26,0,600]]
  else []) ++ [fields [3,1,24,26,0,2*(price-1000)]]

def forForm (n : Nat) (v : Facts) : Option Details :=
  match n,v.drop 6 with
  | 81,[a,b,c,d] => some (supply a b c d)
  | 132,[a,b,c] => some (matching a b c)
  | 160,[_,_] => some reserve
  | 171,_ | 177,_ | 257,_ => some (legs 20)
  | 212,[a,b,c] => some (damage a b c)
  | 259,[_,_,_] => some (legs 20)
  | 259,[_,_,_,_,d] => some (legs d)
  | _,_ => none

def attached (k : Guard) (n : Nat) : Sheet → Sheet
  | v::h::entries =>
    let gate := k v
    match forForm n v with
    | none => [[0,0,0]]
    | some d => [[bit (admissible gate),bit (accepts gate [h]),bit (check gate d [⟨h,entries⟩])]]
  | _ => [[0,0,0]]

def twoLegs : Packet :=
  ⟨[1,60,40,30,20,10,50,1,2], [[20,0,1,10,30,40,20],[20,0,2,20,10,40,10]]⟩
def reversed : Packet := {twoLegs with lines := twoLegs.lines.reverse}

theorem collapsed_example :
    let v := [1,20,0,20,0,0,9,10,0]
    check (expanded259 v) (legs 20) [twoLegs] = true ∧
    check (expanded259 v) (legs 20) [reversed] = false ∧
    accepts (expanded259 v) [reversed.heading] = true :=
  ⟨rfl,rfl,rfl⟩

theorem unobservable :
    ¬∃ k : Sheet → Bool, ∀ x, k (x.map Packet.heading) =
       check (expanded259 [1,20,0,20,0,0,9,10,0]) (legs 20) x := by
  rintro ⟨k,h⟩
  have h1 := h [twoLegs]
  have h2 := h [reversed]
  change k [twoLegs.heading] = true at h1
  change k [twoLegs.heading] = false at h2
  rw [h1] at h2
  contradiction

theorem third_step :
    let insufficient := [1,14,0,14,0,0,2,3,1]
    let full := [1,14,0,14,0,0,3,3,1]
    let delivery := [[14,2,0,1,0,1,0],[14,2,0,2,1,0,0],[14,2,0,3,0,1,0],
                     [14,2,1,1,0,1,1],[14,2,1,2,1,0,2]]
    let last := fun i => delivery ++ [[14,2,1,3,0,1,i]]
    accepts (P132 insufficient) [[1,2,2]] = true ∧
    accepts (P132 insufficient) [[1,1,1]] = false ∧
    check (P132 full) (matching 3 3 1) [⟨[1,1,1],last 3⟩] = true ∧
    check (P132 full) (matching 3 3 1) [⟨[1,1,1],last 1⟩] = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end Ledger.Journal
