import Audit.BookRevisitPolicy
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract aligned original consistentShares jointCheck)
open BookTransferLog (Back Refund Report through)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable (ls : List (RecoveryLine String)) (old new : List (Row String))
  (lock : String → Bool) (ps qs : List (Posting String))
  (mode : Reading) (date : Bool) (d : Int) (court : Nat) (questions : Queries)
  (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

open BookTransferLog (first second compensation refund expense known)
open BookAuthorArchive (fee)
def loans : List (RecoveryLine String) :=
  BookPayers.lines ++ [⟨⟨14,3⟩,"е",20,20⟩]

def returns : List (Row String) :=
  [⟨⟨15,1⟩,.principal,none,410⟩,⟨⟨17,1⟩,.principal,none,10⟩,⟨⟨18,1⟩,.surety,none,25⟩]

def prior := allocate loans returns
def protect (k : String) := k == "т"
def more (n m : Nat) : List (Notice String) :=
  [⟨⟨18,2⟩,⟨20,1⟩,.principal,"д",n⟩,⟨⟨19,1⟩,⟨21,1⟩,.principal,"е",m⟩]
def archive (n m day : Nat) := view returns actual.cut ⟨day,1⟩ (more n m)

def example105 (cs : List (Row String)) (p : List (Posting String)) :=
  certified loans cs p mode date 15 (fee mode) [] [first,second]
    [compensation ⟨17,1⟩ 26,refund 12,expense] known 7 (.attributable .unjustifiedDemand) 3 12

theorem newest : CapitalSweep.Newest loans.reverse := by
  simp [loans,BookPayers.lines,List.reverse_cons,CapitalSweep.Newest,Surety.Moment.before]

theorem old105 : example105 mode date returns prior := by
  have law : Legal loans returns prior := sound _ _ (by decide)
  unfold example105 certified
  refine ⟨law,?_,?_⟩
  · rw [←BookPayers.all105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ newest]
    cases mode <;> cases date <;> decide
  obtain ⟨_,_,curve,base⟩ := BookPayers.simultaneous mode date
  exact ⟨curve,base⟩

end Obligations.Audit.BookRevisit
