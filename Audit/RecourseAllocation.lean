import Audit.SolidaryPaymentHistory

/-! Расчётная реконструкция. Проверяем, какие распределения между адресатами
допускают одни только суммы в книге до внутренних возмещений. -/
namespace Obligations.Audit.RecourseAllocation
open PluralObligation Recourse
open PluralConsistency (ledger)

theorem split_capacity (cap : Fin n → Nat) (need : Nat) (fits : need ≤ sumMembers n cap) :
    ∃ used left : Fin n → Nat, sumMembers n used = need ∧
      (∀ j, used j + left j = cap j) ∧ sumMembers n left + need = sumMembers n cap := by
  induction n generalizing need with
  | zero =>
    have zero : need = 0 := Nat.eq_zero_of_le_zero fits
    subst need
    exact ⟨cap,cap,rfl,fun j => Fin.elim0 j,rfl⟩
  | succ n ih =>
    let head := min need (cap 0)
    have h₁ : head ≤ need := Nat.min_le_left ..
    have h₂ : head ≤ cap 0 := Nat.min_le_right ..
    change need ≤ cap 0 + sumMembers n (fun j => cap j.succ) at fits
    have room : need - head ≤ sumMembers n (fun j => cap j.succ) := by dsimp [head]; omega
    obtain ⟨used,left,spent,each,total⟩ := ih (fun j => cap j.succ) (need-head) room
    refine ⟨Fin.cases head used,Fin.cases (cap 0-head) left,?_,?_,?_⟩
    · change head + sumMembers n used = need
      omega
    · exact Fin.cases (by change head + (cap 0-head) = cap 0; omega) each
    · change (cap 0 - head) + sumMembers n left + need = cap 0 + sumMembers n (fun j => cap j.succ)
      omega

/-- Строки задают превышения плательщиков, столбцы — недоплаты адресатов.
Нераспределённая часть столбцов сохраняется для внешнего обязательства. -/
structure Allocation (need : Fin m → Nat) (cap : Fin n → Nat) where
  amount : Fin m → Fin n → Nat
  spare : Fin n → Nat
  rows : ∀ i, sumMembers n (amount i) = need i
  columns : ∀ j, sumMembers m (fun i => amount i j) + spare j = cap j
  remaining : sumMembers n spare + sumMembers m need = sumMembers n cap

theorem allocation_exists (need : Fin m → Nat) (cap : Fin n → Nat)
    (room : sumMembers m need ≤ sumMembers n cap) : Nonempty (Allocation need cap) := by
  induction m generalizing cap with
  | zero => exact ⟨⟨fun i => Fin.elim0 i,cap,fun i => Fin.elim0 i,fun _ => Nat.zero_add _,Nat.add_zero _⟩⟩
  | succ m ih =>
    change need 0 + sumMembers m (fun i => need i.succ) ≤ sumMembers n cap at room
    obtain ⟨first,left,row,col,rem⟩ := split_capacity cap (need 0) (by omega)
    obtain ⟨rest⟩ := ih (fun i => need i.succ) left (by omega)
    refine ⟨⟨Fin.cases first rest.amount,rest.spare,Fin.cases row rest.rows,?_,?_⟩⟩
    · intro j
      change first j + sumMembers m (fun i => rest.amount i j) + rest.spare j = cap j
      rw [Nat.add_assoc,rest.columns,col]
    · have kept := rest.remaining
      change sumMembers n rest.spare + (need 0 + sumMembers m (fun i => need i.succ)) = sumMembers n cap
      omega

theorem at_most_sum (x : Fin n → Nat) (i : Fin n) : x i ≤ sumMembers n x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (Nat.le_add_right ..) (fun j => ?_) i
    exact Nat.le_trans (ih (fun k => x k.succ) j) (Nat.le_add_left ..)

private def exceptAt (i : Fin n) (x : Fin n → Nat) (j : Fin n) := if j = i then 0 else x j

private theorem sum_except (i : Fin n) (x : Fin n → Nat) :
    sumMembers n (exceptAt i x) + x i = sumMembers n x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sumMembers,exceptAt,Fin.succ_ne_zero,Nat.add_comm]
    · have eq := ih j (fun k => x k.succ)
      simpa [sumMembers,exceptAt,Ne.symm (Fin.succ_ne_zero j),Nat.add_assoc] using congrArg (x 0 + ·) eq

theorem sum_le (x y : Fin n → Nat) (bound : ∀ i, x i ≤ y i) : sumMembers n x ≤ sumMembers n y := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (bound 0) (ih _ _ (fun j => bound j.succ))

theorem Allocation.cell_bounds {need : Fin m → Nat} {cap : Fin n → Nat} (p : Allocation need cap)
    (i : Fin m) (j : Fin n) :
    p.amount i j ≤ need i ∧ p.amount i j ≤ cap j ∧
      need i - p.amount i j ≤ sumMembers n (exceptAt j cap) := by
  have within (k) : p.amount i k ≤ cap k := by
    have row := at_most_sum (fun r => p.amount r k) i
    have col := p.columns k
    omega
  have row := p.rows i
  have one := at_most_sum (p.amount i) j
  have split := sum_except j (p.amount i)
  have rest := sum_le (exceptAt j (p.amount i)) (exceptAt j cap)
    (fun k => by by_cases h : k = j <;> simp [exceptAt,h,within])
  exact ⟨by omega,within j,by omega⟩

theorem replaced_sum (i : Fin n) (x : Fin n → Nat) (z : Nat) :
    sumMembers n (fun k => if k = i then z else x k) + x i = z + sumMembers n x := by
  let y (k : Fin n) := if k = i then z else x k
  have rest : exceptAt i y = exceptAt i x := by
    funext k
    by_cases h : k = i <;> simp [exceptAt,y,h]
  have a := sum_except i y
  rw [rest] at a
  have val : y i = z := by simp [y]
  rw [val] at a
  have b := sum_except i x
  change sumMembers n y + x i = _
  omega

theorem sum_remainder (x y : Fin n → Nat) (fits : ∀ j, x j ≤ y j) :
    sumMembers n (fun j => y j - x j) + sumMembers n x = sumMembers n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun j => x j.succ) (fun j => y j.succ) (fun j => fits j.succ)
    have head := fits 0
    change sumMembers n (fun j => y j.succ - x j.succ) + sumMembers n (fun j => x j.succ) = sumMembers n (fun j => y j.succ) at tail
    simp only [sumMembers]
    omega

private theorem with_row (need : Fin m → Nat) (cap : Fin n → Nat) (i : Fin m) (first : Fin n → Nat)
    (room : sumMembers m need ≤ sumMembers n cap) (row : sumMembers n first = need i)
    (fits : ∀ j, first j ≤ cap j) :
    ∃ p : Allocation need cap, p.amount i = first := by
  let left (j : Fin n) := cap j - first j
  have total : sumMembers n left + sumMembers n first = sumMembers n cap := sum_remainder _ _ fits
  have other := sum_except i need
  obtain ⟨rest⟩ := allocation_exists (exceptAt i need) left (by omega)
  let amount (k : Fin m) := if k = i then first else rest.amount k
  have zero (j) : rest.amount i j = 0 := by
    have le := at_most_sum (rest.amount i) j
    rw [rest.rows] at le
    simpa [exceptAt] using le
  refine ⟨⟨amount,rest.spare,?_,?_,?_⟩,by simp [amount]⟩
  · intro k
    by_cases h : k = i
    · simpa [amount,h] using row
    · simp [amount,h,rest.rows,exceptAt]
  · intro j
    have split := replaced_sum i (fun k => rest.amount k j) (first j)
    have eq : (fun k => amount k j) = (fun k => if k = i then first j else rest.amount k j) := by
      funext k
      by_cases h : k = i <;> simp [amount,h]
    rw [eq]
    have col := rest.columns j
    have capj := fits j
    change _ + rest.spare j = cap j - first j at col
    rw [zero j,Nat.add_zero] at split
    omega
  · have spare := rest.remaining
    omega

/-- Все целые значения отдельного требования между указанными границами
достижимы в таблице с теми же суммами строк и ёмкостями столбцов. -/
theorem attainable_iff (need : Fin m → Nat) (cap : Fin n → Nat)
    (room : sumMembers m need ≤ sumMembers n cap) (i : Fin m) (j : Fin n) (z : Nat) :
    (∃ p : Allocation need cap, p.amount i j = z) ↔
      z ≤ need i ∧ z ≤ cap j ∧ need i - z ≤ sumMembers n (exceptAt j cap) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact p.cell_bounds i j
  · intro ⟨row,col,space⟩
    obtain ⟨used,left,spent,each,_⟩ := split_capacity (exceptAt j cap) (need i-z) space
    have unused : used j = 0 := by
      have empty := each j
      simp [exceptAt] at empty
      omega
    let first (k : Fin n) := if k = j then z else used k
    have total := replaced_sum j used z
    have total' : sumMembers n first = need i := by
      change sumMembers n first + used j = _ at total
      omega
    obtain ⟨p,hp⟩ := with_row need cap i first room total' (fun k => by
      by_cases h : k = j
      · simpa [first,h] using col
      · have hk := each k
        simp [exceptAt,h] at hk
        simp [first,h]
        omega)
    exact ⟨p,by rw [hp]; simp [first]⟩

abbrev LedgerAllocation (h : PluralConsistency.History n) (cut : Surety.Moment) (shares : Division n h.face) :=
  Allocation (initialExcess (ledger h cut) shares) (fun j => shares.amount j - (ledger h cut).attributed j)

theorem allocations_for_history (h : PluralConsistency.History n) (cut : Surety.Moment)
    (shares : Division n h.face) : Nonempty (LedgerAllocation h cut shares) ∧
      ∀ p : LedgerAllocation h cut shares, sumMembers n p.spare = (ledger h cut).remaining := by
  have bal := SolidaryPaymentHistory.shortfalls_cover_excess h cut shares
  dsimp only at bal
  constructor
  · apply allocation_exists
    omega
  · intro p
    have total := p.remaining
    omega

structure Range where
  low : Nat
  high : Nat

def cellRange (need : Fin m → Nat) (cap : Fin n → Nat) (i : Fin m) (j : Fin n) : Range :=
  ⟨need i - sumMembers n (exceptAt j cap),min (need i) (cap j)⟩

theorem lower_from_total (need : Fin m → Nat) (cap : Fin n → Nat) (i : Fin m) (j : Fin n) :
    (cellRange need cap i j).low = need i - (sumMembers n cap - cap j) := by
  have split := sum_except j cap
  change need i - sumMembers n (exceptAt j cap) = _
  omega

theorem range_exact (need : Fin m → Nat) (cap : Fin n → Nat) (room : sumMembers m need ≤ sumMembers n cap)
    (i : Fin m) (j : Fin n) (z : Nat) :
    (∃ p : Allocation need cap, p.amount i j = z) ↔
      (cellRange need cap i j).low ≤ z ∧ z ≤ (cellRange need cap i j).high := by
  rw [attainable_iff _ _ room]
  simp only [cellRange]
  omega

theorem unique_cell_iff (need : Fin m → Nat) (cap : Fin n → Nat) (room : sumMembers m need ≤ sumMembers n cap)
    (i : Fin m) (j : Fin n) :
    (∀ p q : Allocation need cap, p.amount i j = q.amount i j) ↔
      (cellRange need cap i j).low = (cellRange need cap i j).high := by
  have bounds := range_exact need cap room i j
  obtain ⟨one⟩ := allocation_exists need cap room
  have ⟨lo,hi⟩ := (bounds _).mp ⟨one,rfl⟩
  have ordered := Nat.le_trans lo hi
  constructor
  · intro same
    obtain ⟨p,hp⟩ := (bounds _).mpr ⟨Nat.le_refl _,ordered⟩
    obtain ⟨q,hq⟩ := (bounds _).mpr ⟨ordered,Nat.le_refl _⟩
    exact hp.symm.trans ((same p q).trans hq)
  · intro fixed p q
    obtain ⟨lp,hp⟩ := (bounds _).mp ⟨p,rfl⟩
    obtain ⟨lq,hq⟩ := (bounds _).mp ⟨q,rfl⟩
    omega

open Consistency

structure File (n : Nat) extends PluralConsistency.History n where
  shares : Division n face

inductive Observation (n : Nat) where
  | payer (i : Fin n)
  | addressee (j : Fin n)
  | externalBalance
  | pair (i j : Fin n)

structure Table (n : Nat) where
  amount : Fin n → Fin n → Nat
  spare : Fin n → Nat

private def Table.read (o : Table n) : Observation n → Nat
  | .payer i => sumMembers n (o.amount i)
  | .addressee j => sumMembers n (fun i => o.amount i j) + o.spare j
  | .externalBalance => sumMembers n o.spare
  | .pair i j => o.amount i j

/-- Вывод о точной сумме между двумя лицами включается только при совпадении
обеих границ. Все общие суммы и такие точные выводы имеют единый исход. -/
def model (n : Nat) : Model (File n) Unit Unit (Observation n) Nat (Table n) where
  admissible a := PluralConsistency.solidary.admissible ⟨a.history.toHistory,a.cut,a.knownThrough,()⟩
  possible a o := ∃ p : LedgerAllocation a.history.toHistory a.cut a.history.shares,
    o.amount = p.amount ∧ o.spare = p.spare
  derives a _ key v :=
    let b := ledger a.history.toHistory a.cut
    let need := initialExcess b a.history.shares
    let cap := fun j => a.history.shares.amount j - b.attributed j
    match key with
    | .payer i => need i = v
    | .addressee j => cap j = v
    | .externalBalance => b.remaining = v
    | .pair i j => let r := cellRange need cap i j; r.low = v ∧ r.high = v
  satisfies o key v := o.read key = v
  gap a key := match key with
    | .pair i j =>
      let b := ledger a.history.toHistory a.cut
      let r := cellRange (initialExcess b a.history.shares) (fun k => a.history.shares.amount k - b.attributed k) i j
      r.low < r.high
    | _ => False

private theorem allocation_witness (a : Assessment (File n) Unit)
    (p : LedgerAllocation a.history.toHistory a.cut a.history.shares) :
    Composition.Witness (model n) a ⟨p.amount,p.spare⟩ := by
  let h := a.history
  let b := ledger h.toHistory a.cut
  let need := initialExcess b h.shares
  let cap := fun j => h.shares.amount j - b.attributed j
  obtain ⟨_,spare⟩ := allocations_for_history h.toHistory a.cut h.shares
  have room : sumMembers n need ≤ sumMembers n cap := by
    have eq := p.remaining
    change _ + sumMembers n need = sumMembers n cap at eq
    omega
  refine ⟨⟨p,rfl,rfl⟩,?_⟩
  intro _ key v law
  cases key with
  | payer i => exact (p.rows i).trans law
  | addressee j => exact (p.columns j).trans law
  | externalBalance => exact (spare p).trans law
  | pair i j =>
    have bounds := (range_exact need cap room i j (p.amount i j)).mp ⟨p,rfl⟩
    change (cellRange need cap i j).low = v ∧ (cellRange need cap i j).high = v at law
    change p.amount i j = v
    omega

theorem allocation_joint : JointlyRealizable (model n) := by
  intro a _
  obtain ⟨⟨p⟩,_⟩ := allocations_for_history a.history.toHistory a.cut a.history.shares
  exact ⟨_,allocation_witness a p⟩

namespace Reimbursement

abbrev Payments (m n : Nat) := Fin m → Fin n → Nat

def receivedBy (paid : Payments m n) (i : Fin m) := sumMembers n (paid i)
def paidBy (paid : Payments m n) (j : Fin n) := sumMembers m (fun i => paid i j)

theorem sum_add (x y : Fin n → Nat) :
    sumMembers n (fun i => x i + y i) = sumMembers n x + sumMembers n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i => x i.succ) (fun i => y i.succ)
    simp only [sumMembers]
    omega

theorem total_paid (paid : Payments m n) : sumMembers m (receivedBy paid) = sumMembers n (paidBy paid) := by
  induction m with
  | zero => exact ((sumConstant n 0).trans (Nat.mul_zero n)).symm
  | succ m ih =>
    change receivedBy paid 0 + sumMembers m (receivedBy (fun i => paid i.succ)) =
      sumMembers n (fun j => paid 0 j + paidBy (fun i => paid i.succ) j)
    rw [sum_add,ih]
    rfl

def Fits (paid : Payments m n) (need : Fin m → Nat) (cap : Fin n → Nat) :=
  (∀ i, receivedBy paid i ≤ need i) ∧ (∀ j, paidBy paid j ≤ cap j)

def netNeed (paid : Payments m n) (need : Fin m → Nat) (i : Fin m) := need i - receivedBy paid i
def netCap (paid : Payments m n) (cap : Fin n → Nat) (j : Fin n) := cap j - paidBy paid j

private theorem totals (paid : Payments m n) (fits : Fits paid need cap) :
    sumMembers m (netNeed paid need) + sumMembers m (receivedBy paid) = sumMembers m need ∧
    sumMembers n (netCap paid cap) + sumMembers m (receivedBy paid) = sumMembers n cap :=
  ⟨sum_remainder _ _ fits.1,by rw [total_paid]; exact sum_remainder _ _ fits.2⟩

theorem net_room (paid : Payments m n) (fits : Fits paid need cap) (room : sumMembers m need ≤ sumMembers n cap) :
    sumMembers m (netNeed paid need) ≤ sumMembers n (netCap paid cap) := by
  obtain ⟨rows,cols⟩ := totals paid fits
  omega

def gross (paid : Payments m n) (fits : Fits paid need cap)
    (net : Allocation (netNeed paid need) (netCap paid cap)) : Allocation need cap where
  amount i j := paid i j + net.amount i j
  spare := net.spare
  rows i := by
    rw [sum_add,net.rows]
    change receivedBy paid i + (need i - receivedBy paid i) = _
    have bound := fits.1 i
    omega
  columns j := by
    rw [sum_add,Nat.add_assoc,net.columns]
    change paidBy paid j + (cap j - paidBy paid j) = _
    have bound := fits.2 j
    omega
  remaining := by
    have r := net.remaining
    obtain ⟨rows,cols⟩ := totals paid fits
    omega

theorem fits_of_covered (paid : Payments m n) (p : Allocation need cap) (covered : ∀ i j, paid i j ≤ p.amount i j) :
    Fits paid need cap := by
  constructor
  · intro i
    exact Nat.le_trans (sum_le _ _ (covered i)) (Nat.le_of_eq (p.rows i))
  · intro j
    have h := sum_le _ _ (fun i => covered i j)
    have col := p.columns j
    change sumMembers m (fun i => paid i j) ≤ _
    omega

def outstanding {need : Fin m → Nat} {cap : Fin n → Nat} (p : Allocation need cap) (paid : Payments m n) (covered : ∀ i j, paid i j ≤ p.amount i j) :
    Allocation (netNeed paid need) (netCap paid cap) where
  amount i j := p.amount i j - paid i j
  spare := p.spare
  rows i := by
    have h := sum_remainder (paid i) (p.amount i) (covered i)
    rw [p.rows] at h
    change sumMembers n (fun j => p.amount i j - paid i j) = need i - sumMembers n (paid i)
    omega
  columns j := by
    have h := sum_remainder (fun i => paid i j) (fun i => p.amount i j) (fun i => covered i j)
    change sumMembers m (fun i => p.amount i j - paid i j) + sumMembers m (fun i => paid i j) = sumMembers m (fun i => p.amount i j) at h
    have col := p.columns j
    change sumMembers m (fun i => p.amount i j - paid i j) + p.spare j = cap j - sumMembers m (fun i => paid i j)
    omega
  remaining := by
    have fits := fits_of_covered paid p covered
    obtain ⟨rows,cols⟩ := totals paid fits
    have r := p.remaining
    omega

/-- Критерий для всех платежей одновременно. Факт выплаты по одной паре
резервирует соответствующую сумму и в строке, и в столбце. -/
theorem compatible_iff (paid : Payments m n) (need : Fin m → Nat) (cap : Fin n → Nat)
    (room : sumMembers m need ≤ sumMembers n cap) :
    (∃ p : Allocation need cap, ∀ i j, paid i j ≤ p.amount i j) ↔ Fits paid need cap := by
  constructor
  · rintro ⟨p,h⟩
    exact fits_of_covered paid p h
  · intro fits
    obtain ⟨net⟩ := allocation_exists _ _ (net_room paid fits room)
    exact ⟨gross paid fits net,fun _ _ => Nat.le_add_right ..⟩

theorem outstanding_range (paid : Payments m n) (need : Fin m → Nat) (cap : Fin n → Nat)
    (room : sumMembers m need ≤ sumMembers n cap) (fits : Fits paid need cap) (i : Fin m) (j : Fin n) (z : Nat) :
    (∃ p : Allocation need cap, (∀ a b, paid a b ≤ p.amount a b) ∧ p.amount i j - paid i j = z) ↔
      let r := cellRange (netNeed paid need) (netCap paid cap) i j
      r.low ≤ z ∧ z ≤ r.high := by
  have bounds := range_exact _ _ (net_room paid fits room) i j z
  constructor
  · rintro ⟨p,h,hz⟩
    exact bounds.mp ⟨outstanding p paid h,hz⟩
  · intro h
    obtain ⟨net,hz⟩ := bounds.mpr h
    refine ⟨gross paid fits net,fun _ _ => Nat.le_add_right ..,?_⟩
    change paid i j + net.amount i j - paid i j = z
    omega

structure Transfer (m n : Nat) where
  recipient : Fin m
  sender : Fin n
  amount : Nat
  when : Surety.Moment

def atCut (events : List (Transfer m n)) (cut : Surety.Moment) : Payments m n :=
  fun i j => events.foldr (fun e rest =>
    if !cut.before e.when && e.recipient == i && e.sender == j then e.amount + rest else rest) 0

/-- Книга до возмещения одновременно удовлетворяет всем ранее доказанным
выводам и покрывает каждую фактически уплаченную по этой паре сумму. -/
theorem witness_at_cut_iff (a : Assessment (File n) Unit) (events : List (Transfer n n)) :
    let b := ledger a.history.toHistory a.cut
    let paid := atCut events a.cut
    (∃ o, Composition.Witness (model n) a o ∧ ∀ i j, paid i j ≤ o.amount i j) ↔
      Fits paid (initialExcess b a.history.shares) (fun j => a.history.shares.amount j - b.attributed j) := by
  dsimp only
  constructor
  · rintro ⟨o,w,h⟩
    obtain ⟨p,eq,_⟩ := w.1
    rw [eq] at h
    exact fits_of_covered _ p h
  · intro fits
    obtain ⟨⟨q⟩,_⟩ := allocations_for_history a.history.toHistory a.cut a.history.shares
    have room := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq q.remaining)
    obtain ⟨p,covered⟩ := (compatible_iff _ _ _ room).mpr fits
    exact ⟨_,allocation_witness a p,covered⟩

end Reimbursement


/-- У одного лица не может быть одновременно недоплаты и превышения по одной
доле. Ни одна допустимая таблица не содержит требования к самому себе. -/
theorem diagonal_zero {h : PluralConsistency.History n} {cut : Surety.Moment} {shares : Division n h.face}
    (p : LedgerAllocation h cut shares) (i : Fin n) : p.amount i i = 0 := by
  have ⟨row,col,_⟩ := p.cell_bounds i i
  change p.amount i i ≤ (ledger h cut).attributed i - shares.amount i at row
  change p.amount i i ≤ shares.amount i - (ledger h cut).attributed i at col
  omega

namespace Pair

open SolidaryPaymentHistory (other pair_sum)
open SolidaryPaymentHistory.PartialRecourse (other_distinct)
open Reimbursement

theorem forced {h : PluralConsistency.History 2} {cut : Surety.Moment} {shares : Division 2 h.face}
    (p : LedgerAllocation h cut shares) (i : Fin 2) :
    p.amount i (other i) = initialExcess (ledger h cut) shares i := by
  have row := (pair_sum (p.amount i) i).trans (p.rows i)
  simpa [diagonal_zero p i] using row

private theorem same_or_other (i j : Fin 2) : j = i ∨ j = other i := by
  revert j
  refine Fin.cases ?_ (fun k => ?_) i
  · intro j
    by_cases h : j = 0
    · exact Or.inl h
    · exact Or.inr (Fin.ext (by change j.val = 1; have := j.isLt; have : j.val ≠ 0 := fun eq => h (Fin.ext eq); omega))
  · have eq : k = 0 := Fin.ext (by omega)
    subst k
    intro j
    by_cases h : j = 1
    · exact Or.inl h
    · exact Or.inr (Fin.ext (by change j.val = 0; have := j.isLt; have : j.val ≠ 1 := fun eq => h (Fin.ext eq); omega))

theorem same_table {h : PluralConsistency.History 2} {cut : Surety.Moment} {shares : Division 2 h.face}
    (p q : LedgerAllocation h cut shares) : p.amount = q.amount ∧ p.spare = q.spare := by
  have eq : p.amount = q.amount := by
    funext i j
    rcases same_or_other i j with eqj | eqj <;> subst j
    · exact (diagonal_zero p i).trans (diagonal_zero q i).symm
    · exact (forced p i).trans (forced q i).symm
  refine ⟨eq,?_⟩
  funext j
  have l := p.columns j
  rw [eq] at l
  exact Nat.add_left_cancel (l.trans (q.columns j).symm)

theorem fits_iff {h : PluralConsistency.History 2} {cut : Surety.Moment} (shares : Division 2 h.face)
    (paid : Payments 2 2) :
    let b := ledger h cut
    Fits paid (initialExcess b shares) (fun j => shares.amount j - b.attributed j) ↔
      ∀ i, paid i i = 0 ∧ paid i (other i) ≤ initialExcess b shares i := by
  obtain ⟨⟨p⟩,_⟩ := allocations_for_history h cut shares
  have room := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq p.remaining)
  constructor
  · intro fits i
    obtain ⟨q,hq⟩ := (compatible_iff paid _ _ room).mpr fits
    exact ⟨Nat.eq_zero_of_le_zero ((diagonal_zero q i) ▸ hq i i),(forced q i) ▸ hq i (other i)⟩
  · intro bounds
    apply fits_of_covered paid p
    intro i j
    rcases same_or_other i j with eqj | eqj <;> subst j
    · rw [(bounds i).1]
      exact Nat.zero_le _
    · rw [forced p i]
      exact (bounds i).2

theorem net_claim {h : PluralConsistency.History 2} {cut : Surety.Moment} {shares : Division 2 h.face}
    (parties : Parties P 2) (p : LedgerAllocation h cut shares) (paid : Payments 2 2)
    (covered : ∀ i j, paid i j ≤ p.amount i j) (i : Fin 2) :
    betweenTwo (ledger h cut) shares parties id i (other i) (receivedBy paid i) =
      Money.paymentDuty (parties.member (other i)) (parties.member i) id ((outstanding p paid covered).amount i (other i)) := by
  have noSelf : paid i i = 0 := Nat.eq_zero_of_le_zero ((diagonal_zero p i) ▸ covered i i)
  have receipt := (pair_sum (paid i) i).symm
  change receivedBy paid i = _ at receipt
  simp only [noSelf,Nat.zero_add] at receipt
  simp only [betweenTwo,other_distinct,if_false,outstanding,forced,receipt]

structure History (P : Type) extends File 2 where
  parties : Parties P 2
  payments : List (Transfer 2 2)

private def allocated (a : Assessment (History P) Unit) : Assessment (File 2) Unit :=
  ⟨a.history.toFile,a.cut,a.knownThrough,()⟩

private def partialReading (a : Assessment (History P) Unit) :
    Assessment (SolidaryPaymentHistory.PartialRecourse.File P) Unit :=
  ⟨⟨a.history.toHistory,a.history.parties,a.history.shares,
    receivedBy (atCut a.history.payments a.cut)⟩,a.cut,a.knownThrough,()⟩

theorem shared_claims (a : Assessment (History P) Unit) (valid : (model 2).admissible (allocated a))
    (fits : let h := a.history
            let b := ledger h.toHistory a.cut
            Fits (atCut h.payments a.cut) (initialExcess b h.shares) (fun j => h.shares.amount j - b.attributed j)) :
    let h := a.history
    let paid := atCut h.payments a.cut
    ∃ (tab : Table 2), ∃ o, Composition.Witness (model 2) (allocated a) tab ∧
      Composition.Witness (SolidaryPaymentHistory.PartialRecourse.model P) (partialReading a) o ∧
      (∀ i j, paid i j ≤ tab.amount i j) ∧
      ∀ i, (SolidaryPaymentHistory.PartialRecourse.model P).satisfies o (.inr i)
        (.inr (Money.paymentDuty (h.parties.member (other i)) (h.parties.member i) id
          (tab.amount i (other i) - paid i (other i)))) := by
  obtain ⟨tab,wt,covered⟩ := (witness_at_cut_iff (allocated a) a.history.payments).mpr fits
  have legal := (SolidaryPaymentHistory.PartialRecourse.same_admissible (partialReading a)).mpr valid
  obtain ⟨o,possible,laws⟩ := SolidaryPaymentHistory.PartialRecourse.partial_recourse_joint _ legal
  refine ⟨tab,o,wt,⟨possible,laws⟩,covered,?_⟩
  obtain ⟨p,hp,_⟩ := wt.1
  intro i
  apply laws (.inr ()) (.inr i)
  change Money.paymentDuty _ _ id _ = betweenTwo _ _ _ id _ _ _
  rw [hp] at covered ⊢
  exact (net_claim a.history.parties p _ covered i).symm

private def dated (cut : Nat) : Assessment (History (Option (Fin 2))) Unit :=
  let h : History (Option (Fin 2)) := {
    multiple := by decide,face := 10,grounds := {solidarityByLawOrContract := true},
    events := [(⟨1,0⟩,.satisfied 0 4),(⟨3,0⟩,.satisfied 0 4)],
    facts := fun _ => ⟨True,False,False⟩,commonDefence := False,shares := Division.equal 2 5,
    parties := ⟨by decide,some,fun _ _ hp => Option.some.inj hp,none,fun _ hp => by cases hp⟩,
    payments := [⟨0,1,2,⟨2,0⟩⟩]}
  ⟨h,⟨cut,0⟩,⟨3,0⟩,()⟩

private def supported (day : Nat) :=
  let a := dated day
  let paid := atCut a.history.payments a.cut
  ∃ tab, Composition.Witness (model 2) (allocated a) tab ∧ ∀ i j, paid i j ≤ tab.amount i j

theorem later_payment_does_not_validate_earlier_cut : ¬ supported 2 ∧ supported 3 := by
  constructor
  · intro w
    have bound := ((witness_at_cut_iff (allocated (dated 2)) _).mp w).1 0
    exact (by decide : ¬ (2 ≤ 0)) bound
  · apply (witness_at_cut_iff (allocated (dated 3)) _).mpr
    constructor <;> decide

theorem dated_remaining_claim :
    let a := dated 3
    let h := a.history
    let b := ledger h.toHistory a.cut
    b.remaining = 2 ∧ betweenTwo b h.shares h.parties id 0 1 (receivedBy (atCut h.payments a.cut) 0) =
      some ⟨some 1,some 0,.perform 1⟩ := ⟨rfl,rfl⟩

end Pair

private def mixed : PluralConsistency.History 4 :=
  ⟨by decide,8,{solidarityByLawOrContract := true},
    [(⟨1,0⟩,.satisfied 0 4),(⟨2,0⟩,.satisfied 1 4)],fun _ => ⟨True,False,False⟩,False⟩

/-- При полностью погашенном внешнем долге 8 и четырёх равных долях
первые двое внесли по 4. Для одной пары достижимы в точности 0, 1, 2. -/
theorem four_members (z : Nat) :
    (∃ p : LedgerAllocation mixed ⟨2,0⟩ (Division.equal 4 2), p.amount 0 2 = z) ↔ z ≤ 2 := by
  have bounds := range_exact (initialExcess (ledger mixed ⟨2,0⟩) (Division.equal 4 2))
    (fun j => 2 - (ledger mixed ⟨2,0⟩).attributed j) (by decide) 0 2 z
  exact bounds.trans (by change (0 ≤ z ∧ z ≤ 2) ↔ z ≤ 2; omega)

/-- Две попарно достижимые верхние границы одной строки одновременно
потребовали бы возмещения 4 при превышении плательщика 2. -/
theorem incompatible_pair_choices :
    (∃ p : LedgerAllocation mixed ⟨2,0⟩ (Division.equal 4 2), p.amount 0 3 = 2) ∧
    ¬ (∃ p : LedgerAllocation mixed ⟨2,0⟩ (Division.equal 4 2), p.amount 0 2 = 2 ∧ p.amount 0 3 = 2) := by
  constructor
  · apply (range_exact _ _ (by decide) 0 3 2).mpr
    decide
  · intro ⟨p,l,r⟩
    have row := p.rows 0
    change p.amount 0 0 + (p.amount 0 1 + (p.amount 0 2 + (p.amount 0 3 + 0))) = 2 at row
    omega

private def mixedAt (slot : Nat) : Assessment (File 4) Unit :=
  ⟨⟨mixed,Division.equal 4 2⟩,⟨3,slot⟩,⟨3,2⟩,()⟩

private def payments : List (Reimbursement.Transfer 4 4) :=
  [⟨0,2,2,⟨3,1⟩⟩,⟨1,2,1,⟨3,2⟩⟩]

private def covers (slot : Nat) :=
  ∃ o, Composition.Witness (model 4) (mixedAt slot) o ∧
    ∀ i j, Reimbursement.atCut payments ⟨3,slot⟩ i j ≤ o.amount i j

theorem reimbursement_chronology : covers 0 ∧ covers 1 ∧ ¬ covers 2 := by
  have check (slot) := Reimbursement.witness_at_cut_iff (mixedAt slot) payments
  refine ⟨(check 0).mpr ?_,(check 1).mpr ?_,?_⟩
  · constructor <;> decide
  · constructor <;> decide
  · intro valid
    have excess := ((check 2).mp valid).2 2
    exact (by decide : ¬ (3 ≤ 2)) excess

theorem payment_fixes_other_pair (z : Nat) :
    let a := mixedAt 1
    let paid := Reimbursement.atCut payments a.cut
    (∃ p : LedgerAllocation mixed a.cut (Division.equal 4 2),
      (∀ i j, paid i j ≤ p.amount i j) ∧ p.amount 1 3 - paid 1 3 = z) ↔ z = 2 := by
  let a := mixedAt 1
  let paid := Reimbursement.atCut payments a.cut
  have fits := (Reimbursement.witness_at_cut_iff a payments).mp reimbursement_chronology.2.1
  have bounds := Reimbursement.outstanding_range paid _ _ (by decide) fits 1 3 z
  exact bounds.trans (by change (2 ≤ z ∧ z ≤ 2) ↔ z = 2; omega)

end Obligations.Audit.RecourseAllocation
