import Audit.BookDiagnosisSheet
namespace Obligations.Audit.BookDiagnosis.Inside
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment BookFill
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X T : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party (bankFields Id Party V) missing)
variable (tag : Assessment (Lawsuits Id Party) Unit → Columns (BookBankGap.Field ⊕ X) → T)
variable (bank : BookBankGap.Case) (delta : Int)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "P" => BookColumns.plan R W
local notation "Scope" => BookChronology.histories (Id := Id) (Party := Party) cut day
set_option quotPrecheck false
local notation "Hit" => ∀ i hm, s (bankRoot i) hm = bankItem bank (some delta) V i
local notation "O" => Full (bankFields Id Party V)
local notation "Sol" => possible R P tag Scope r
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem line (hit : Hit) (xs : Lawsuits Id Party) (o : O) (i : Bool) :
    LocalVariants.validUse (row R (BookColumns.book R W) (bankRoot i,()))
        (assess (stamp cut day xs) r) ∧
    (BookColumns.accepts R W (stamp cut day xs) r o (bankRoot i,()) ↔
      BookFill.fits (bankItem bank (some delta) V i) terms xs r o) := by
  have m : missing (bankRoot i) := by cases i <;> rfl
  rw [valid_row p out a b other cut day amount terms xs r s _ m,
      fit_row p out a b other cut day amount terms xs r s o _ m]
  have move (n : Paragraph) (mn : missing n) (eq : n = bankRoot i) :
      ready (s n mn) terms xs r ∧
      (BookFill.fits (s n mn) terms xs r o ↔
        BookFill.fits (bankItem bank (some delta) V i) terms xs r o) := by
    subst n
    rw [hit i mn]
    exact ⟨bank_ready terms xs r bank _ i,Iff.rfl⟩
  exact move _ _ (canonical _ (bankPrimary i))

theorem projected (hit : Hit) (xs : Lawsuits Id Party) (o : O)
    (acc : ∀ i, BookColumns.accepts R W (stamp cut day xs) r o (bankRoot i,())) :
    BookBankGap.passes bank delta = true := by
  have ok := (bank_group_fit terms xs r bank (some delta) o).mp (fun i =>
    (line p out a b other cut day amount terms r s bank delta hit xs o i).2.mp (acc i))
  obtain ⟨u,v,h,_⟩ := (BookBankGap.range_exact ..).mp ok
  exact (BookBankGap.test_exact bank delta r).mpr ((BookBankGap.works_exact ..).mpr ⟨u,v,h⟩)

def seed (xs : Lawsuits Id Party) : List (Subtype Scope × (Paragraph × Unit)) :=
  [(⟨stamp cut day xs,rfl⟩,(bank20,())),(⟨stamp cut day xs,rfl⟩,(bank22,()))]

theorem needed (hit : Hit) (xs : Lawsuits Id Party)
    (ok : trial R P tag Scope (seed cut day xs) r Bank.pair) :
    BookBankGap.passes bank delta = true := by
  obtain ⟨w,h⟩ := ok
  apply projected p out a b other cut day amount terms r s bank delta hit xs
    (fun k => w ⟨.inl k,tag (stamp cut day xs) k⟩)
  intro i
  have e : (⟨stamp cut day xs,rfl⟩,(bankRoot i,())) ∈ seed cut day xs := by
    cases i
    · exact .head _
    · exact .tail _ (.head _)
  have m : bankRoot i ∈ Bank.pair := by
    cases i
    · exact .head _
    · exact .tail _ (.head _)
  exact toSheet R W tag r _ w _ (h _ e m).2.2

theorem separate (base : O) (i : Bool) :
    ∃ o : O, ∀ xs : Lawsuits Id Party,
      BookFill.fits (bankItem bank (some delta) V i) terms xs r o := by
  cases i
  · obtain ⟨x,good⟩ := GuaranteeLossConsistency.loss_realizable
      (BookBankGap.losses bank) bank.admissible
    let y := fun k => (BookBankGap.allocation x k).getD 0
    refine ⟨Documents.update base y,?_⟩
    intro xs
    refine ⟨x,good,(bank_line _ (BookBankGap.allocation x)).mpr ?_⟩
    intro k v h
    change (BookBankGap.allocation x k).getD 0 = v
    rw [h];rfl
  · obtain ⟨x,good⟩ := GuaranteeResponseConsistency.Liability.charge_realizable
      (BookBankGap.charges bank) trivial
    let y := fun k => (BookBankGap.liability (some delta) x k).getD 0
    refine ⟨Documents.update base y,?_⟩
    intro xs
    refine ⟨x,good,(bank_line _ (BookBankGap.liability (some delta) x)).mpr ?_⟩
    intro k v h
    change (BookBankGap.liability (some delta) x k).getD 0 = v
    rw [h];rfl

theorem realize (hit : Hit) (rows : Group) (o : O)
    (all : ∀ n ∈ rows, ∃ i, bankRoot i = n ∧ ∀ xs : Lawsuits Id Party,
      BookFill.fits (bankItem bank (some delta) V i) terms xs r o) :
    Sol rows := by
  apply fromSheet R W tag Scope r o
  rintro z hz ⟨n,⟨⟩⟩ m
  obtain ⟨i,rfl,fit⟩ := all n m
  change z = stamp cut day z.history at hz
  have l := line p out a b other cut day amount terms r s bank delta hit z.history o i
  rw [hz]
  exact ⟨BookFill.active ..,l.1,l.2.mpr (fit _)⟩

theorem alone (hit : Hit) (base : O) (i : Bool) : Sol [bankRoot i] := by
  obtain ⟨o,h⟩ := separate terms r bank delta base i
  apply realize p out a b other cut day amount terms r s tag bank delta hit _ o
  intro n m
  exact ⟨i,(show n = bankRoot i from by simpa using m).symm,h⟩

theorem paired (hit : Hit) (base : O) :
    Sol Bank.pair ↔ BookBankGap.passes bank delta = true := by
  constructor
  · intro h
    exact needed p out a b other cut day amount terms r s tag bank delta hit []
      ((compact ..).mp h _)
  · intro ok
    obtain ⟨u,v,m⟩ := (BookBankGap.works_exact ..).mp
      ((BookBankGap.test_exact bank delta r).mp ok)
    let y := BookBankGap.sheet u v
    let o := Documents.update base y
    have fit (xs : Lawsuits Id Party) := (bank_group_fit terms xs r bank (some delta) o).mpr
      ((BookBankGap.range_exact ..).mpr ⟨u,v,m,by funext k; rfl⟩)
    apply realize p out a b other cut day amount terms r s tag bank delta hit _ o
    intro n mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨false,rfl,fun xs => fit xs false⟩
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨true,rfl,fun xs => fit xs true⟩
    · cases mem

theorem minimal_iff (hit : Hit) (base : O) :
    minimal R P tag Scope r Bank.pair ↔ BookBankGap.passes bank delta = false := by
  rw [← Bool.not_eq_true,← paired p out a b other cut day amount terms r s tag bank delta hit base]
  refine ⟨And.left,fun bad => ⟨bad,?_⟩⟩
  intro n mem
  rcases List.mem_cons.mp mem with rfl|mem
  · obtain ⟨w,ok⟩ := alone p out a b other cut day amount terms r s tag bank delta hit base true
    exact ⟨w,fun q m ne => ok q ((List.mem_cons.mp m).resolve_left ne)⟩
  rcases List.mem_cons.mp mem with rfl|mem
  · obtain ⟨w,ok⟩ := alone p out a b other cut day amount terms r s tag bank delta hit base false
    refine ⟨w,?_⟩
    intro q m ne
    rcases List.mem_cons.mp m with e|m
    · exact ok q (List.mem_cons.mpr (.inl e))
    · exact False.elim (ne (by simpa using m))
  · cases mem

theorem seed_iff (hit : Hit) (base : O) (xs : Lawsuits Id Party) :
    trial R P tag Scope (seed cut day xs) r Bank.pair ↔ Sol Bank.pair := by
  exact ⟨fun h => (paired p out a b other cut day amount terms r s tag bank delta hit base).mpr
    (needed p out a b other cut day amount terms r s tag bank delta hit xs h),
    fun h => (compact ..).mp h _⟩

def docket (xs : Lawsuits Id Party) : List (Subtype Scope × (Paragraph × Unit)) :=
  ParagraphReview.paragraphs.map fun n => (⟨stamp cut day xs,rfl⟩,(n,()))

theorem docket_length (xs : Lawsuits Id Party) : (docket cut day xs).length = 105 := by
  rw [docket,List.length_map];rfl

theorem covers (xs : Lawsuits Id Party) (n : Paragraph) :
    (⟨stamp cut day xs,rfl⟩,(n,())) ∈ docket cut day xs :=
  List.mem_map_of_mem (fun n => ((⟨stamp cut day xs,rfl⟩ : Subtype Scope),(n,())))
    (ParagraphReview.covers n)

theorem extract (xs : Lawsuits Id Party) (ok : trial R P tag Scope (docket cut day xs) r
    ParagraphReview.paragraphs) : trial R P tag Scope (seed cut day xs) r Bank.pair := by
  obtain ⟨w,h⟩ := ok
  refine ⟨w,?_⟩
  intro q m _
  apply h _ _ (ParagraphReview.covers _)
  rcases List.mem_cons.mp m with rfl|m
  · exact covers ..
  rcases List.mem_cons.mp m with rfl|m
  · exact covers ..
  · cases m

end Obligations.Audit.BookDiagnosis.Inside
