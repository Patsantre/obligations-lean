import Audit.BookSharedSourcesPairs
namespace Obligations.Audit.BookSharedSources
open BookDiagnosis
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
open SuretyConsistency (FilingBounds)
open BookCoherence (World answers atHistory)
open BookEffective (patch read_patch suit_patch other_patch)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "P" => BookColumns.plan R W
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Hist" => Lawsuits Id Party
local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option FilingBounds)
local notation "Try" => trial R P (Mark) Scope
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (g : Group)



def record (read : Hist → Option Nat) :=
  ∃ w : Worlds, (∀ q : Subtype Scope × (Paragraph × Unit), q.2.1 ∈ g →
      condition R P (Mark) Scope r q w) ∧
    ∀ y, read y = (Read) w y (.inl .surviving)

def signature (y : Hist) := (docket out cut day amount y).history

local notation "RecordAt" => record p out a b other cut day amount terms r s
local notation "Sig" => signature out cut day amount
local notation "AllRows" => ParagraphReview.paragraphs

variable {K : Type} (rs : List (Row (Lawsuits Id Party) K)) (m : Mode)

theorem solution (f : Assignment K) (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g) :
    (∃ read, RecordAt g read ∧ answers rs m read f) ↔
      Try (Inside.docket cut day []) r g ∧ conditions rs m Sig f := by
  have c : (∃ read, RecordAt g read ∧ answers rs m read f) ↔
      informed rs m f ∧ Filing.joint p out a b other cut day amount terms r s g (request rs m f) := by
    constructor
    · rintro ⟨read,⟨w,base,e⟩,ok⟩
      obtain ⟨cov,h⟩ := (amountsExact ..).mp ok
      exact ⟨cov,w,base,fun y n g => (e y).symm.trans (h y n g)⟩
    rintro ⟨cov,w,base,h⟩
    exact ⟨fun y => (Read) w y (.inl .surviving),⟨w,base,fun _ => rfl⟩,(amountsExact ..).mpr ⟨cov,h⟩⟩
  rw [c,Filing.joint_iff p out a b other cut day amount terms r s [] g _ ord stat inc]
  exact ⟨fun ⟨i,v,t⟩ => ⟨v,i,t⟩,fun ⟨v,i,t⟩ => ⟨i,v,t⟩⟩

def supported {Y : Type} (ls : List (Row Y K)) (mode : Mode)
    (sheets : (Y → Option Nat) → Prop) :=
  (∃ f, valid ls f) ∧ ∀ f, valid ls f → ∃ read, sheets read ∧ answers ls mode read f

theorem later {Y : Type} (ls : List (Row Y K)) (sheets : (Y → Option Nat) → Prop) :
    supported ls .after sheets ↔ (∃ f, valid ls f) ∧
      ∀ f, valid ls f → ∃ read, sheets read ∧ stable ls read f := by
  unfold supported
  apply and_congr_right
  intro _
  exact forall_congr' fun f => forall_congr' fun v => exists_congr fun read =>
    and_congr_right fun _ => answerAfter _ _ _ v

theorem earlier {Y : Type} (ls : List (Row Y K)) (sheets : (Y → Option Nat) → Prop) :
    supported ls .before sheets ↔ (∃ f, valid ls f) ∧
      ∃ read, sheets read ∧ ∀ f, valid ls f → stable ls read f := by
  simp only [supported,answerBefore]
  exact and_congr_right fun ⟨f,v⟩ => ⟨fun h => h f v,fun h _ _ => h⟩

variable [DecidableEq K]

theorem criterion (ord : b ≤ a) (stat : staticRows s) (inc : paragraph Tag.suit ∈ g) :
    supported rs m (RecordAt g) ↔ agrees (background rs) = true ∧
      Try (Inside.docket cut day []) r g ∧ pairs rs m Sig = true := by
  rw [backgroundExact,pairsExact]
  simp only [supported,solution p out a b other cut day amount terms r s g rs m _ ord stat inc]
  apply and_congr_right
  rintro ⟨f,v⟩
  exact ⟨fun h => ⟨(h f v).1,fun j k => (h j k).2⟩,fun h j k => ⟨h.1,h.2 j k⟩⟩

theorem joint105 (ord : b ≤ a) (stat : staticRows s) :
    supported rs m (RecordAt AllRows) ↔ agrees (background rs) = true ∧
      BookGround.certified R P (Mark) r Scope ∧ pairs rs m Sig = true := by
  rw [criterion p out a b other cut day amount terms r s _ rs m ord stat (ParagraphReview.covers _),
    Filing.certificate105 p out a b other cut day amount terms r s [] ord stat]

end Obligations.Audit.BookSharedSources
