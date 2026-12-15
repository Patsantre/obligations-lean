import Audit.BookChoiceGroupsActions
namespace Obligations.Audit.BookChoiceGroups
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookFill BookFill.ChargeTests BookRemedies
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

local notation "Old" => BookRemedyRegister.sectionBlock
local notation "Basis" => BookRemedyRegister.source []

def sectionBlock : Block WorkKey where
  root := workRoot
  distinct := (Old).distinct
  need := (Old).need
  primary := (Old).primary
  unrestricted := (Old).unrestricted
  args
    | .choice => ⟨Pick,PUnit.unit⟩
    | .substitute => (Old).args .substitute
    | .court => (Old).args .court
    | .priority => (Old).args .priority
    | .cover => (Old).args .cover
    | .retained => (Old).args .retained
    | .expense => (Old).args .expense
    | .extra => (Old).args .extra
    | .delay => (Old).args .delay
    | .route => (Old).args .route

def source (ns : Case) : sectionBlock.Source where
  cut := BookRemedyRegister.date
  known := BookRemedyRegister.date
  facts
    | .choice => (question ns).history
    | .substitute => (Basis).facts .substitute
    | .court => (Basis).facts .court
    | .priority => (Basis).facts .priority
    | .cover => (Basis).facts .cover
    | .retained => (Basis).facts .retained
    | .expense => (Basis).facts .expense
    | .extra => (Basis).facts .extra
    | .delay => (Basis).facts .delay
    | .route => (Basis).facts .route


open BookReadings
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "J" => pluralBlock groupCase
local notation "A" => BookRemedyRegister.bundle
def splitWork : Split J sectionBlock := ⟨BookRemedyRegister.splitWork.apart⟩
def withChoices := combine J sectionBlock splitWork
def splitTrade : Split withChoices (exchangeBlock String) := ⟨BookRemedyRegister.splitTrade.apart⟩
def withTrade := combine withChoices (exchangeBlock String) splitTrade
def splitCash : Split withTrade (tillBlock counter) := ⟨BookRemedyRegister.splitCash.apart⟩
def bundle := combine withTrade (tillBlock counter) splitCash
theorem lastGroup : LastGroup bundle :=
  ⟨BookRemedyRegister.lastGroup.inside,BookRemedyRegister.lastGroup.covers⟩

variable (ns : Case)
def rows : bundle.Source where
  cut := (BookRemedyRegister.rows []).cut
  known := (BookRemedyRegister.rows []).known
  facts
    | .inl (.inl (.inr i)) => (source ns).facts i
    | .inl (.inl (.inl i)) => (BookRemedyRegister.rows []).facts (.inl (.inl (.inl i)))
    | .inl (.inr i) => (BookRemedyRegister.rows []).facts (.inl (.inr i))
    | .inr i => (BookRemedyRegister.rows []).facts (.inr i)

theorem valid : bundle.valid T sarbash (rows ns) := by
  have old := BookRemedyRegister.valid []
  rintro (((i|i)|i)|i)
  · exact old (.inl (.inl (.inl i)))
  · cases i
    · rfl
    · exact old (.inl (.inl (.inr .substitute)))
    · exact old (.inl (.inl (.inr .court)))
    · exact old (.inl (.inl (.inr .priority)))
    · exact old (.inl (.inl (.inr .cover)))
    · exact old (.inl (.inl (.inr .retained)))
    · exact old (.inl (.inl (.inr .expense)))
    · exact old (.inl (.inl (.inr .extra)))
    · exact old (.inl (.inl (.inr .delay)))
    · exact old (.inl (.inl (.inr .route)))
  · exact old (.inl (.inr i))
  exact old (.inr i)

def view (ans : bundle.values) : sectionBlock.values := fun i => ans (.inl (.inl (.inr i)))

def project (x : bundle.values) (g : Option Goods) : (A).values
  | .inl (.inl (.inr .choice)) => g
  | .inl (.inl (.inr .substitute)) => view x .substitute
  | .inl (.inl (.inr .court)) => view x .court
  | .inl (.inl (.inr .priority)) => view x .priority
  | .inl (.inl (.inr .cover)) => view x .cover
  | .inl (.inl (.inr .retained)) => view x .retained
  | .inl (.inl (.inr .expense)) => view x .expense
  | .inl (.inl (.inr .extra)) => view x .extra
  | .inl (.inl (.inr .delay)) => view x .delay
  | .inl (.inl (.inr .route)) => view x .route
  | .inl (.inl (.inl i)) => x (.inl (.inl (.inl i)))
  | .inl (.inr i) => x (.inl (.inr i))
  | .inr i => x (.inr i)

theorem recover (x : bundle.values) (h : bundle.solved T sarbash (rows ns) x)
    (mail : BookRemedyRegister.Mail) :
    (A).solved T sarbash (BookRemedyRegister.rows mail)
      (project x (required .defective mail)) := by
  obtain ⟨y,hy⟩ := Block.exists_solution _ _ _ _ (BookRemedyRegister.valid mail)
  rintro (((i|i)|i)|i)
  · exact h (.inl (.inl (.inl i)))
  · cases i
    · have eq := BookRemedyRegister.selected mail _ (hy (.inl (.inl (.inr .choice))))
      change Witness (ChoiceConsistency.alternative Goods) (BookRemedyRegister.question mail)
        (required .defective mail)
      rw [← eq]
      exact hy (.inl (.inl (.inr .choice)))
    · exact h (.inl (.inl (.inr .substitute)))
    · exact h (.inl (.inl (.inr .court)))
    · exact h (.inl (.inl (.inr .priority)))
    · exact h (.inl (.inl (.inr .cover)))
    · exact h (.inl (.inl (.inr .retained)))
    · exact h (.inl (.inl (.inr .expense)))
    · exact h (.inl (.inl (.inr .extra)))
    · exact h (.inl (.inl (.inr .delay)))
    · exact h (.inl (.inl (.inr .route)))
  · exact h (.inl (.inr i))
  exact h (.inr i)
end Obligations.Audit.BookChoiceGroups
