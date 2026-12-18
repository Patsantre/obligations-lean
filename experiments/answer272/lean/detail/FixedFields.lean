import Blocks
namespace Ledger.Detail
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! Инвариантность условий строк и вопроса после допуска входа.
Внешняя проверка диапазона сохраняется. -/

theorem fixedP016 (t : Time) (face a b : Nat) :
    factsP016 t face a askP016 =
    factsP016 t face b askP016 := rfl

theorem fixedP018 (t : Time) (who intentional a b : Nat) :
    factsP018 t who a intentional askP018 =
    factsP018 t who b intentional askP018 := rfl

theorem fixedP039 (t : Time) (payee stated attempt a b : Nat) :
    factsP039 t a payee stated attempt askP039 =
    factsP039 t b payee stated attempt askP039 := rfl

theorem fixedP041 (t : Time) (payer stated attempt a b : Nat) :
    factsP041 t payer a stated attempt askP041 =
    factsP041 t payer b stated attempt askP041 := rfl

theorem fixedP042 (t : Time) (mover a b : Nat) :
    factsP042 t mover a askP042 =
    factsP042 t mover b askP042 := rfl

theorem fixedP043 (t u : Time) (paid a b : Nat) :
    factsP043 t paid a askP043 =
    factsP043 u paid b askP043 := rfl

theorem fixedP047 (t : Time) (category requested a b : Nat) :
    factsP047 t category requested a askP047 =
    factsP047 t category requested b askP047 := rfl

theorem fixedP061 (t : Time) (paid additional a b : Nat) :
    factsP061 t paid additional a askP061 =
    factsP061 t paid additional b askP061 := rfl

theorem fixedP089 (t : Time) (clause event consent a b c d : Nat) :
    factsP089 t clause a event consent c askP089 =
    factsP089 t clause b event consent d askP089 := rfl

theorem fixedP103 (t : Time) (pleaded a b : Nat) :
    factsP103 t a pleaded askP103 =
    factsP103 t b pleaded askP103 := rfl

theorem fixedP107 (t : Time) (ban missing a b : Nat) :
    factsP107 t ban missing a askP107 =
    factsP107 t ban missing b askP107 := rfl

theorem fixedP125 (t : Time) (named arrived complete a b : Nat) :
    factsP125 t named arrived a complete askP125 =
    factsP125 t named arrived b complete askP125 := rfl

theorem fixedP168 (t : Time) (cash paid clause ban a b : Nat) :
    factsP168 t cash a paid clause ban askP168 =
    factsP168 t cash b paid clause ban askP168 := by
  simp only [factsP168, portions, show (0 == 2) = false by rfl, Bool.and_false, Bool.false_and]

theorem fixedP179 (t : Time) (harm judgment consent a b : Nat) :
    factsP179 t a harm judgment consent askP179 =
    factsP179 t b harm judgment consent askP179 := rfl

theorem fixedP260 (t : Time) (fund registration a b : Nat) :
    factsP260 t a fund registration askP260 =
    factsP260 t b fund registration askP260 := by
  unfold factsP260 consolidation parties
  cases on a <;> cases on b <;> cases on fund <;> rfl

end Ledger.Detail
