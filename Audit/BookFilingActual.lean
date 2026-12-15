import Audit.BookFilingJoin
namespace Obligations.Audit.BookFiling
open IndependentGuarantee IndependentGuarantee.Presentation
open Surety (Moment)
variable {K P : Type}

variable [DecidableEq K] [DecidableEq P]
variable (f : Filing K P) (p : Policy K) (q : Commencement.When)

def extraLetters :=
  f.additions.filter fun x => f.related x && p.channels.all (·.contains x.channel) &&
    q.covers (.atMoment x.sent)

def onlyMain := assemble f p [f.main] q
def allLetters := assemble f p (f.main :: extraLetters f p q) q

theorem content (mode : Supplements) :
    contents f {p with supplements := mode} q =
      if mode = .together || (extraLetters f p q).isEmpty then onlyMain f p q
      else if mode = .linked then allLetters f p q
      else combine (onlyMain f p q) (allLetters f p q) := by
  let a := onlyMain f p q
  let b := allLetters f p q
  have bridge :
      contents f {p with supplements := mode} q =
      if mode = .together || (extraLetters f p q).isEmpty then a >>= pure
      else if mode = .linked then b >>= pure
      else combine a b := by rfl
  rw [bridge]
  have ident (x : Except Presentation.Issue (Record K)) : x >>= pure = x := by cases x <;> rfl
  simp only [ident,a,b]

theorem content_eq :
    contents f {p with supplements := .unresolved} q =
      combine (contents f {p with supplements := .together} q)
        (contents f {p with supplements := .linked} q) := by
  rw [content,content,content]
  cases (extraLetters f p q).isEmpty <;> simp [self]

theorem inspect_eq :
    f.inspect {p with supplements := .unresolved} q =
      combine (f.inspect {p with supplements := .together} q)
        (f.inspect {p with supplements := .linked} q) := by
  let gate := fun s : Supplements =>
    if !q.covers (.atMoment f.main.sent) then Except.ok (Record.notSent (Key := K))
    else if f.form = .oral || f.form = .unidentifiedWriting then .ok (.defective .writing)
    else if !p.channels.all (·.contains f.main.channel) then .ok (.defective .wrongChannel)
    else contents f {p with supplements := s} q
  have bridge (s : Supplements) : f.inspect {p with supplements := s} q = gate s := rfl
  simp only [bridge,gate]
  split <;> first | exact (self _).symm | skip
  split <;> first | exact (self _).symm | skip
  split
  · exact (self _).symm
  exact content_eq ..
end Obligations.Audit.BookFiling
