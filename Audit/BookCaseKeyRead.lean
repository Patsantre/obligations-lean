import Audit.BookCaseKeyExample
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)

open BookSync (filing key file freeze history)
def base (n : Nat) : Packet String Nat :=
  {Examples.series (n,false) with fin := (filing n ()).fin}
def other (n : Nat) : Packet String Nat :=
  (base n).replaceBank (otherBank.make (otherBank.check_exact.mp inspection))

theorem valid_base (n : Nat) : validForm (base n) (filing n ()) := by
  have orig := Examples.originals (n,false)
  have desc : Desk.describes (filing n ()) (strip (base n)) := ⟨rfl,orig.2⟩
  obtain ⟨p,h,_⟩ := (summary_exact ..).mp (BookSync.freeze_row n false)
  have eq : strip p = strip (base n) :=
    Option.some.inj (((Desk.read_exact ..).mpr h.1).symm.trans ((Desk.read_exact ..).mpr desc))
  have same := decode_unique _ _ eq rfl
  exact same ▸ h

set_option maxHeartbeats 200000
theorem replace_bank (p : Packet String Nat) (b : Origin.BankSource String)
    (old : usable p = true) (price : linkedPrice b.ledger p.price)
    (bounds : bankOK (Origin.bankData b) p.difference = true) :
    usable (p.replaceBank b) = true := by
  obtain ⟨v,⟨a,c,d,e,f,_,g,h,i,j⟩,_⟩ := (usable_exact p).mp old
  exact (usable_exact (p.replaceBank b)).mpr ⟨v,⟨a,c,d,e,f,price,g,h,i,j⟩,bounds⟩

theorem valid_other (n : Nat) : validForm (other n) (second n ()) := by
  have orig := valid_base n
  refine ⟨⟨rfl,orig.1.2⟩,rfl,replace_bank (base n) (otherBank.make
    (otherBank.check_exact.mp inspection)) orig.2.2 ?_ ?_⟩
  · have h := ((usable_exact (base n)).mp orig.2.2).2.1.2.2.2.2.2.1
    obtain ⟨ref,buyer,seller,clock,test,balance⟩ := h
    obtain ⟨⟨one,two,three,_⟩,law⟩ := (BookDeposit.verify_exact ..).mp test
    refine ⟨ref,buyer,seller,clock,(BookDeposit.verify_exact (base n).price ["г-2","т"] _).mpr
      ⟨⟨one,two,three,?_⟩,law⟩,balance⟩
    rfl
  rfl

theorem fields (x y : Row) (c : x.hearing = y.hearing) (v : x.award = y.award)
    (b : x.loss = y.loss) (n : x.amount = y.amount) : x = y := by
  cases x; cases y; simp_all

theorem face (n : Nat) (b : Bool) : (row (other n) b).amount = some 17 := rfl
theorem event (n : Nat) (b : Bool) : (row (other n) b).loss = (mainRow 17).loss := by
  let f : Stamp GuaranteeLossConsistency.History Unit := ⟨⟨⟨30,420,0⟩,50,none⟩,⟨19,3⟩,⟨19,3⟩,()⟩
  exact Eq.trans (show (row (other n) b).loss = f from rfl) (show f = (mainRow 17).loss from rfl)

theorem sample_read (n : Nat) (b : Bool) : BookPositive.summarize (second n ()) b =
    some (row (Examples.series (n,false)) b) :=
  (summary_exact (second n ()) b _).mpr ⟨other n,valid_other n,by
    exact fields _ _ rfl rfl (event n b) (face n b)⟩

end Obligations.Audit.BookCaseKey
