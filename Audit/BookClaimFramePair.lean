import Audit.BookClaimFrameArchive
namespace Obligations.Audit.BookClaimFramePair
open BookFill (bankAt setSurviving)
open BookClaimFrame BookClaimFrameArchive
open BookSameData (Expenses minorFile firstDay Choice)
open BookShareHistory (Schedule legal)
open BookClaimRevisedBank (fields)
open BookClaimRevisedCosts (accepted)
open BookAfterCut (Day History early payments9)
open BookAuthorArchive (Journal)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Version where
  schedule : Schedule
  amount : Nat
  costs : Expenses
  bank : Nat
  principal : Nat
  bounded : amount ≤ 450
  valid : legal 450 schedule
  calculated : accepted schedule amount costs bank principal

abbrev Sheet := Data minorFile
variable (a b : Version) (o p : Sheet)

def Version.has (s : Version) (x : Sheet) :=
  archive minorFile s.schedule s.amount s.costs s.bank s.principal x
def Version.write (s : Version) (x : Sheet) : Sheet :=
  setBank x (fields s.schedule s.amount)

theorem replace (h : a.has o) : b.has (b.write o) :=
  update _ _ _ _ _ _ _ _ _ _ _ firstDay payments9 early b.valid b.calculated o h

theorem read (h : a.has o) : bankAt o = fields a.schedule a.amount :=
  original _ _ _ _ _ _ o h payments9 early

theorem undo (h : a.has o) : a.write (b.write o) = o := by
  unfold Version.write
  rw [twice,←read a o h,restore]

theorem chain (d : Version) : d.write (b.write o) = d.write o :=
  twice ..

theorem costsOnly (h : a.has o) : sameOutside o (b.write o) := by
  apply fixed
  rw [read a o h]
  intro i g l
  cases i <;> first | rfl | contradiction

def together :=
  ∀ g : Choice, BookAfterCut.total g → ∀ ps : History, ∀ t : Day minorFile ps, ∀ xs : Journal,
    let x := view minorFile o g ps t xs
    let y := view minorFile p g ps t xs
    BookClaimRevisedArchive.verified minorFile a.schedule a.amount a.costs a.bank a.principal x ∧
    BookClaimRevisedArchive.verified minorFile b.schedule b.amount b.costs b.bank b.principal y ∧
    sameOutside x y ∧ b.write x = y ∧ a.write y = x

theorem allViews (h : a.has o) : together a b o (b.write o) := by
  intro g tg ps t xs
  have left := check _ _ _ _ _ _ o h g tg ps t xs
  have right := check _ _ _ _ _ _ _ (replace a b o h) g tg ps t xs
  refine ⟨left,right,?_,commute ..,?_⟩
  · unfold view Version.write
    rw [←commute]
    apply fixed
    rw [quietSurviving,read a o h]
    intro i g l
    cases i <;> first | rfl | contradiction
  unfold view
  change setBank _ _ = _
  rw [commute]
  exact congrArg (fun x : Sheet => setSurviving x _) (undo a b o h)

theorem unique (h : a.has o) (t : b.has p) (ok : sameOutside o p) :
    p = b.write o ∧ together a b o p := by
  have eq : p = b.write o := only _ _ _ (read b p t) ok
  exact ⟨eq,eq.symm ▸ allViews a b o h⟩

theorem existsUnique (h : a.has o) :
    ∃ p, b.has p ∧ sameOutside o p ∧ together a b o p ∧
      ∀ q, b.has q → sameOutside o q → q = p :=
  ⟨b.write o,replace a b o h,costsOnly a b o h,allViews a b o h,
    fun q t ok => (unique a b o q h t ok).1⟩

theorem identical (h : a.has o) :
    b.write o = o ↔ a.amount = b.amount ∧
      a.schedule (450-a.amount) 420 = b.schedule (450-b.amount) 420 := by
  have l := a.bounded
  have r := b.bounded
  have ha := BookShareHistory.limits 450 a.schedule a.valid (450-a.amount) 420 (by omega) (by decide)
  have hb := BookShareHistory.limits 450 b.schedule b.valid (450-b.amount) 420 (by omega) (by decide)
  have eq : b.write o = o ↔ fields b.schedule b.amount = fields a.schedule a.amount := by
    constructor
    · intro changed
      exact (congrArg (fun z : Sheet => bankAt z) changed).trans (read a o h)
    intro same
    unfold Version.write
    rw [same,←read a o h,restore]
  rw [eq]
  constructor
  · intro same
    have capital := congrFun same .principal
    have rem := congrFun same .bank
    simp only [fields,BookBankGap.sheet,BookClaimCausation.distribution,BookBeneficiary.assigned] at capital rem
    omega
  intro cond
  funext i
  cases i <;> simp only [fields,BookBankGap.sheet,BookClaimCausation.distribution,BookBeneficiary.assigned] <;> omega

def sameChoices :=
  coordinated minorFile b.schedule b.amount b.costs b.bank b.principal
    a.schedule a.amount a.costs a.bank a.principal o p

theorem align (h : a.has o) : sameChoices a b o (b.write o) :=
  matchAll _ _ _ _ _ _ _ _ _ _ _ o firstDay payments9 early
    b.valid b.calculated a.valid a.calculated h

end Obligations.Audit.BookClaimFramePair
