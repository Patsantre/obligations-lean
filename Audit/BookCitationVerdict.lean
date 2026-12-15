import Audit.BookCitationJoint
namespace Obligations.Audit.BookCitation
open EvidenceCopies BookIndemnity BookApportion BookCell
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)
variable (old : Book) (ls : BookApportion.Schedule) (past now : List Direction)

inductive Verdict where
  | unresolvedLink | baseRejected | conflict | accepted
  deriving Repr, DecidableEq

def addressed (ls : BookApportion.Schedule) (old xs : Book) (ps ns : List Direction) :=
  (∀ x ∈ ps, located ls old x) ∧ (∀ x ∈ ns, located ls xs x)

def underlying (xs : Book) :=
  ∃ g f u v, complete zs held keys docs a d notes accounts old ls xs g f u v

def possible (xs : Book) :=
  ∃ g f u v, supported zs held keys docs a d notes accounts old ls past now xs g f u v

theorem entails (xs : Book)
    (h : possible zs held keys docs a d notes accounts old ls past now xs) :
    addressed ls old xs past now ∧ underlying zs held keys docs a d notes accounts old ls xs := by
  obtain ⟨g,f,u,v,b,l,r⟩ := h
  exact ⟨⟨((evidence_exact ..).mp l).1,((evidence_exact ..).mp r).1⟩,g,f,u,v,b⟩

def meaning (xs : Book) (w : Verdict) :=
  let l := addressed ls old xs past now
  let b := underlying zs held keys docs a d notes accounts old ls xs
  let s := possible zs held keys docs a d notes accounts old ls past now xs
  match w with
  | .unresolvedLink => ¬l
  | .baseRejected => l ∧ ¬b
  | .conflict => l ∧ b ∧ ¬s
  | .accepted => s

variable [DecidableEq K]

def diagnose (ids : List I) :=
  let xs := entries zs notes ids
  if allLinked ls old xs past now then
    if BookApportion.check105 zs held keys docs a d notes accounts old ls ids then
      if permitted accounts old ls (compile past) (compile now) xs then Verdict.accepted else .conflict
    else .baseRejected
  else .unresolvedLink

theorem diagnose_exact (ha : BookSemantic.model.admissible a) (ids : List I)
    (cover : ∀ i, i ∈ ids) (w : Verdict) :
    diagnose zs held keys docs a d notes accounts old ls past now ids = w ↔
    meaning zs held keys docs a d notes accounts old ls past now (entries zs notes ids) w := by
  have link : allLinked ls old (entries zs notes ids) past now = true ↔
      addressed ls old (entries zs notes ids) past now := by
    rw [allLinked,Bool.and_eq_true,linked_exact,linked_exact,addressed]
  have base := BookApportion.exact105 zs held keys docs a d notes accounts old ls ha ids cover
  have yes := BookCitation.exact105 zs held keys docs a d notes accounts old ls past now ha ids cover
  unfold check105 BookCell.verify105 at yes
  cases w <;> simp only [meaning,underlying,possible,← link,← base,← yes,diagnose,Bool.and_eq_true] <;>
    split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

end Obligations.Audit.BookCitation
