import Audit.BookSellerCases
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

variable (d : Distribution)

theorem offerCap (i : Fin 2) :
    offer (sample (faceAmount d)) i = offer d i := by
  have eq := congrArg (fun race : Priority.Race String String Unit => race.offers) (capRace d)
  exact get_congr eq i.val i.isLt i.isLt
where
  get_congr {xs ys : List Sale} (h : xs = ys) (k : Nat) (a : k < xs.length) (b : k < ys.length) :
      xs.get ⟨k,a⟩ = ys.get ⟨k,b⟩ := by subst ys; rfl

theorem saleCap (i : Fin 2) (paid : Bool) (n : Option Nat) :
    inspectSale (sample (faceAmount d)) i paid n = inspectSale d i paid n := by
  unfold inspectSale contract
  rw [offerCap,offerCap,capRace]

def examinedSales :=
  rulingAt d 0 false none = .ok clean ∧
  rulingAt d 0 false (some 600) = .ok (if faceAmount d < 600 then short else clean) ∧
  rulingAt d 0 false (some (faceAmount d)) = .ok clean ∧
  rulingAt d 0 false (some (faceAmount d + 1)) = .ok short ∧
  rulingAt d 1 false none = .ok second ∧ rulingAt d 1 true none = .ok second ∧
  rulingAt d 0 true none = .ok clean

theorem readSale (h : checkSale (faceAmount d) = true) : examinedSales d := by
  have ok (x : Except Warranty.Problem Decision) (y : Decision) :
      (x.toOption == some y) = true ↔ x = .ok y := by
    cases x <;> simp [Except.toOption]
  simp only [checkSale,Bool.and_eq_true,ok,rulingAt,saleCap] at h
  unfold examinedSales rulingAt
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def received (paid : Bool) : Nat := if paid then 400 else 0

def priceAt (paid : Bool) : Bargain.Consideration Unit :=
  ⟨some (),some 400,received paid,if paid then some ⟨5,5⟩ else none⟩

theorem opening (paid : Bool) :
    (inspectSale d 1 paid none).book.opening endDate endDate =
      .ok (.binding enteredIV.third.acquired,some (priceAt paid)) := by
  cases paid <;> rfl

theorem firstPrice (paid : Bool) :
    (inspectSale d 0 paid none).book.opening endDate endDate =
      .ok (.binding enteredIV.form.agreed,some ⟨some (),some 450,0,none⟩) := by
  cases paid <;> rfl

theorem priceBalance (paid : Bool) :
    (priceAt paid).balance = some (400 - received paid) ∧
    (priceAt paid).excess = some (received paid - 400) ∧
    400 + (received paid - 400) = received paid + (400 - received paid) :=
  BookPointClaims.price (priceAt paid) 400 rfl

end Obligations.Audit.BookSeller
