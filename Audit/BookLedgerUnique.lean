import Audit.BookLedgerRigid
namespace Obligations.Audit.BookLedger
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
variable (mode : BookCoercion.Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (BookCoercion.job mode))

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "Supply₀" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))

local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)
local notation "D" => rest terms₀ Supply₀
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D
local notation "O₀" => Full (Block.fields K String String (FinalValue F))
local notation "bk" => BookColumns.book R W
variable (xs : Lawsuits String String)

theorem closed (o : O₀) (ok : accepted mode part objected intact yes seq delta xs o) :
    read o = record limited 1500 1500 100 0 := by
  have core := ((whole_exact limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate
    8 0 D xs sarbash o).mp ok).1
  obtain ⟨_,n,w,e⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ (Nat.le_refl 1500) _).mp core
  have bound := ((BookChronology.range endDate 8 0 _ n).mp w).2
  have zero := Nat.eq_zero_of_le_zero (Nat.le_trans bound (Nat.min_le_left 0 _))
  exact zero ▸ e


def update (o : O₀) (d : Int) : O₀
  | .inr (some (.inr (some (some (some (some (.inr (.inr (.inl .bank))))))))) => d
  | .inr (some (.inr (some (some (some (some (.inr (.inr (.inl .principal))))))))) => 50 - d
  | k => o k

theorem vector (o : O₀) (ok : accepted mode part objected intact yes seq delta xs o) :
    bankAt o = fun k => match k with
      | .bank => delta
      | .principal => 50 - delta
      | _ => 0 := by
  have bank := (extract _ _ _ _ _ _ _ _ _ ok).1
  obtain ⟨m,_,total,zero,e,eq⟩ := (BookBankGap.ledger_range (L over) award2 50 none
    check2.2.2.2.2.2.2.2 delta sarbash (by decide) (by intro _ h; contradiction) _).mp bank
  change (m.bank : Int) - 0 = delta at e
  rw [eq]
  funext k
  cases k
  · exact by change (m.bank : Int) = delta; omega
  · exact by change (m.principal : Int) = 50 - delta; omega
  · exact by change (m.surety : Int) = 0; omega
  · rfl
  · rfl

theorem transport (d : Int) (ys : Lawsuits String String) (o u : O₀)
    (l : accepted mode part objected intact yes seq delta xs o)
    (r : accepted mode part objected intact yes seq d ys u) : update part objected intact yes seq o d = u := by
  have surety := (closed _ _ _ _ _ _ _ _ _ l).trans (closed _ _ _ _ _ _ _ _ _ r).symm
  obtain ⟨_,partial₁,base,amount,late,off,actor,sale,iv,title⟩ := firstRows _ _ _ _ _ _ _ _ _ l
  obtain ⟨_,partial₂,base',amount',late',off',actor',sale',iv',title'⟩ := firstRows _ _ _ _ _ _ _ _ _ r
  obtain ⟨block,done⟩ := back_same _ _ _ _ _ _ _ _ _ _ _ _ l r
  have principal := offer_same (a := offer limited 1500 c) rfl partial₁ partial₂
  have sum := BookSanctions.unique Q off.1 off'.1 (off.2.trans off'.2.symm)
  funext k
  rcases k with (i | (_ | ((_ | _) | (_ | (_ | (_ | (_ | (j | (k | (g | (m | v)))))))))))
  · exact congrFun surety i
  · exact principal
  · exact base.trans base'.symm
  · exact amount.trans amount'.symm
  · exact late.1.1.trans late'.1.1.symm
  · exact sum
  · exact actor.trans actor'.symm
  · exact sale.trans sale'.symm
  · exact congrFun (iv.trans iv'.symm) j
  · exact congrFun (title.trans title'.symm) k
  · have left := vector _ _ _ _ _ _ _ _ _ l
    have right := vector _ _ _ _ _ _ _ _ _ r
    cases g
    · exact (congrFun right .bank).symm
    · exact (congrFun right .principal).symm
    · exact (congrFun left .surety).trans (congrFun right .surety).symm
    · exact (congrFun left .gross).trans (congrFun right .gross).symm
    · exact (congrFun left .balance).trans (congrFun right .balance).symm
  · exact congrFun block m
  · exact congrFun done v

theorem unique105 (ys : Lawsuits String String) (o u : O₀)
    (l : accepted mode part objected intact yes seq delta xs o)
    (r : accepted mode part objected intact yes seq delta ys u) : o = u :=
  (transport mode part objected intact yes seq delta xs delta xs o o l l).symm.trans
    (transport mode part objected intact yes seq delta xs delta ys o u l r)

end Obligations.Audit.BookLedger
