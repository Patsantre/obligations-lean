import Audit.BookExaminationAlternatives
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

abbrev BundleValue := examImpl% Bundle
abbrev bundle := examImpl% bundleAt
abbrev actual := examImpl% Bundle.arrival
abbrev possible := examImpl% Bundle.possibleArrival
abbrev make := examImpl% Bundle.mk

abbrev Data (K P : Type) := MProd Arrival (MProd (List (Packet K P)) (MProd Arrival Bool))

def skipPacket (p : Packet K P) (t : Moment) :=
  !Variation.byTime p.sent t || p.accompaniesRequest == some false ||
    (p.inventoryKnown && p.annexes.isEmpty)

def certain (p : Packet K P) :=
  p.accompaniesRequest == some true && !p.annexes.isEmpty

def step (t : Moment) (p : Packet K P) (r : Data K P) :
    Except Examination.Issue (ForInStep (Data K P)) := do
  let mut arrived := r.fst
  let mut extra := r.snd.fst
  let mut possible := r.snd.snd.fst
  let mut uncertain := r.snd.snd.snd
  if skipPacket p t then return .yield r
  let delivery ← (p.arrival (.atMoment t)).mapError Examination.Issue.packet
  if p.accompaniesRequest == some true then extra := extra ++ [p]
  if certain p then
    arrived := join arrived delivery
  else
    possible := join possible delivery
    uncertain := true
  return .yield ⟨arrived,extra,possible,uncertain⟩

def run (t : Moment) (xs : List (Packet K P)) (r : Data K P) :=
  List.forIn.loop (step t) xs r

def restore (raw : Filing K P) (r : Data K P) :=
  make r.fst (join r.fst r.snd.snd.fst) r.snd.snd.snd {raw with additions := r.snd.fst}

def model [DecidableEq K] [DecidableEq P] (raw : Filing K P) (t : Moment) :
    Except Examination.Issue (BundleValue K P) := do
  let a ← (raw.requestArrival (.atMoment t)).mapError Examination.Issue.packet
  let r ← run t (raw.additions.filter raw.related) ⟨a,[],a,false⟩
  return restore raw r

theorem engine [DecidableEq K] [DecidableEq P] (raw : Filing K P) (t : Moment) :
    bundle raw t = model raw t := by rfl

end Obligations.Audit.BookExamination
