import Audit.BookRemedyRegisterLocal
namespace Obligations.Audit.BookRemedyRegister
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookFill BookFill.ChargeTests BookRemedies
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

local notation "Old" => workBlock String
local notation "Basis" => workSource repair

def sectionBlock : Block WorkKey where
  root := workRoot
  distinct := (Old).distinct
  need := (Old).need
  primary := (Old).primary
  unrestricted := (Old).unrestricted
  args
    | .choice => ⟨Goods,PUnit.unit⟩
    | .substitute => ⟨Work,PUnit.unit⟩
    | .court => (Old).args .court
    | .priority => (Old).args .priority
    | .cover => (Old).args .cover
    | .retained => (Old).args .retained
    | .expense => (Old).args .expense
    | .extra => (Old).args .extra
    | .delay => (Old).args .delay
    | .route => (Old).args .route

def date : WorkKey → Surety.Moment
  | .choice => ⟨0,0⟩
  | i => workDate repair i

def source (ns : Mail) : sectionBlock.Source where
  cut := date
  known := date
  facts
    | .choice => (question ns).history
    | .substitute => idle.history
    | .court => (Basis).facts .court
    | .priority => (Basis).facts .priority
    | .cover => (Basis).facts .cover
    | .retained => (Basis).facts .retained
    | .expense => (Basis).facts .expense
    | .extra => (Basis).facts .extra
    | .delay => (Basis).facts .delay
    | .route => (Basis).facts .route

variable (ns : Mail) (t : BookReadings.Terms) (r : Profile)
theorem legal : sectionBlock.valid t r (source ns) := by
  have old := work_valid repair t r repairOK
  intro i
  cases i
  · rfl
  · rfl
  · exact old .court
  · exact old .priority
  · exact old .cover
  · exact old .retained
  · exact old .expense
  · exact old .extra
  · exact old .delay
  · exact old .route

def restore (x : sectionBlock.values) (a : (workBlock String).values) : (workBlock String).values
  | .choice => a .choice
  | .substitute => a .substitute
  | .court => x .court
  | .priority => x .priority
  | .cover => x .cover
  | .retained => x .retained
  | .expense => x .expense
  | .extra => x .extra
  | .delay => x .delay
  | .route => x .route

theorem oldSolved (x : sectionBlock.values) (a : (workBlock String).values)
    (hx : sectionBlock.solved t r (source ns) x) (ha : (Old).solved t r Basis a) :
    (Old).solved t r Basis (restore x a) := by
  intro i
  cases i
  · exact ha .choice
  · exact ha .substitute
  · exact hx .court
  · exact hx .priority
  · exact hx .cover
  · exact hx .retained
  · exact hx .expense
  · exact hx .extra
  · exact hx .delay
  · exact hx .route

theorem read (x : sectionBlock.values) (hx : sectionBlock.solved t r (source ns) x) :
    x .choice = required .defective ns ∧ x .substitute = some (Content.perform Work.correct) ∧
    (∀ f : File, f.claimForCorrection = true → BookRemedyRegister.later f (x .substitute) (account f)) ∧
    ∀ a : (workBlock String).values, (Old).solved t r Basis a → restore x a = a := by
  refine ⟨selected ns _ (hx .choice),principal _ (hx .substitute),
    fun f h => contractor f h _ (hx .substitute),?_⟩
  intro a ha
  exact Block.unique t r Old Basis (work_valid repair t r repairOK) _ _ (oldSolved ns t r x a hx ha) ha

end Obligations.Audit.BookRemedyRegister
