import Audit.BookReplayPenalty
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)
open IndependentGuarantee.BeneficiaryLiability (Shares)

open ChargeTests (shareAt chargeAt requiresDelta)
open BookBankGap (actual losses charges)
open GuaranteeResponseConsistency.Liability (chargeModel)

def bankFacts (f : Case String String sarbash) :=
  query f [] bank20 = ⟨bank20,PUnit.unit,losses actual⟩ ∧
  query f [] bank22 = ⟨bank22,PUnit.unit,charges actual⟩

private theorem at_source (y : (planOf d).Result) (base : runAt d [] y) (q : Paragraph) :
    let i := index R (q,())
    ∃ x, y.2 (q,()) = some x ∧
      (localAt R F i).model.possible (inputs R F ((A) []) i) x := by
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day [])
  obtain ⟨x,hit,wx,_⟩ := RegistryModel.projection (row R F) (domain (histories d.cut d.day) r) ((A) []) y
    ((RegistryIdentity.witness R F _ _ y).mp base.1).1 (q,()) on
  exact ⟨x,hit,wx.1⟩

private theorem question_eq {q : Paragraph} {args other : (entry q).schema.Parameters}
    {a : Assessment (instanceAt q args).History (instanceAt q args).Reading}
    {b : Assessment (instanceAt q other).History (instanceAt q other).Reading}
    (h : (⟨q,args,a⟩ : Question) = ⟨q,other,b⟩) : HEq a b := by
  cases h
  rfl

def splitFor (n : Int) : Shares := ⟨n.toNat,50 - n.toNat,0⟩

private theorem arithmetic (n : Int) (s : Shares) (v : Nat × Nat)
    (loss : GuaranteeLossConsistency.model.possible (losses actual) s)
    (fee : chargeModel.possible (charges actual) v)
    (relation : (s.bank : Int) = n + v.2) : s = splitFor n ∧ v = (0,0) := by
  obtain ⟨upper,rfl⟩ := (BookBankGap.endpoints actual v).mp fee
  have zero : BookBankGap.result actual upper = (0,0) := by cases upper <;> rfl
  rw [zero] at relation ⊢
  have amount : s.bank + s.principal + s.surety = 50 := loss.1.1
  have last : s.surety ≤ 0 := loss.1.2.2.2
  obtain ⟨x,y,z⟩ := s
  change (x : Int) = n + 0 at relation
  change x + y + z = 50 at amount
  change z ≤ 0 at last
  refine ⟨?_,rfl⟩
  rw [Int.add_zero] at relation
  subst n
  unfold splitFor
  change _ = Shares.mk x (50 - x) 0
  congr <;> omega

theorem bank_pinned (f : Case String String sarbash) (n : Int) (facts : bankFacts f)
    (required : requiresDelta f n) (y : (planOf f).Result) (base : runAt f [] y) :
    triple f y .distribution = some (splitFor n) ∧ triple f y .liability = some (0,0) := by
  obtain ⟨s,v,hs,hv,relation⟩ := required [] y base.1
  obtain ⟨a,ha,loss⟩ := at_source f y base bank20
  obtain ⟨b,hb,fee⟩ := at_source f y base bank22
  have e := eq_of_heq (question_eq facts.1)
  have g := eq_of_heq (question_eq facts.2)
  have left : GuaranteeLossConsistency.model.possible (losses actual) s := by
    rw [← e,show s = a from Option.some.inj (hs.symm.trans ha)]
    exact loss
  have right : chargeModel.possible (charges actual) v := by
    rw [← g,show v = b from Option.some.inj (hv.symm.trans hb)]
    exact fee
  obtain ⟨rfl,rfl⟩ := arithmetic n s v left right relation
  exact ⟨hs,hv⟩

end Obligations.Audit.BookFill.Identity
