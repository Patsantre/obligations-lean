import Audit.BookBarrierTests
import Obligations.Indemnity
namespace Obligations.Audit.BookIndemnify
open Indemnity
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (d : Nat) : Moment := ⟨d,0⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def clause : Agreement String String := {
  contract := "продажа 100% доли",id := "расходы по старым искам",debtor := "продавец",creditor := "покупатель",
  agreed := t 2,kind := .participationInterest,bothInBusiness := no,individualParty := yes,
  explicitIndemnity := yes,clauseConcluded := yes,clauseValid := yes,risk := "иск по прежней операции",target := "общество",
  protectedLosses := [("судебные расходы","общество")],currency := "рубль",price := some (.measured 8000 (some 80000))}
private def ref (a : Agreement String String) : Damages.Ref String String :=
  ⟨a.contract,a.id,"первый случай",a.debtor,a.creditor,t 5⟩
private def event (a : Agreement String String) : Event String String :=
  ⟨ref a,a.risk,a.target,.decided true (t 5),yes,yes,no⟩
private def loss (r : Damages.Ref String String) (id kind who : String) (time : Timing) (n : Nat) : Loss String String :=
  ⟨r,id,kind,who,time,yes,yes,yes,.established n (t 9)⟩

def calculate (fixed : Bool) (n cap : Nat) (extra : Evidence) :=
  let p := if fixed then Price.fixed cap else Price.measured 10000 (some cap)
  let a := {clause with price := some p}
  let l := loss (ref a) "A" "судебные расходы" a.target (.incurred (t 7)) n
  let c : Case String String := {
    clause := a,event := event a,market := {place := "Москва",currency := a.currency},
    losses := [l,{l with id := "B",established := extra}],completeThrough := t 20}
  c.contractAmount (t 15) (t 20)

theorem precise (n cap : Nat) :
    (∀ m : Nat, min cap (n + m) = min cap n) ↔ cap ≤ n := by
  constructor
  · intro h; specialize h cap; omega
  · intro h m; omega

theorem contrast : calculate true 40 80 .pending = .ok 80 ∧
    calculate false 40 80 .pending = .error (.loss "B") ∧
    calculate false 80 80 .pending = .ok 80 := by exact ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookIndemnify
