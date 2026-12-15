import Audit.BookCitationSources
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

def feasible (xs : Book) (ss : List String) :=
  BookCitation.possible zs held keys docs a d notes accounts old ls (select past ss) (select now ss) xs

theorem weaken (xs : Book) (s t : List String) (incl : ∀ i ∈ s, i ∈ t)
    (h : feasible zs held keys docs a d notes accounts old ls past now xs t) :
    feasible zs held keys docs a d notes accounts old ls past now xs s := by
  obtain ⟨g,f,u,v,b,l,r⟩ := h
  exact ⟨g,f,u,v,b,fewer _ _ _ _ _ _ incl l,fewer _ _ _ _ _ _ incl r⟩

variable [DecidableEq K]
def trySet (ids : List I) (ss : List String) :=
  BookCitation.check105 zs held keys docs a d notes accounts old ls (select past ss) (select now ss) ids

def core (ids : List I) : Option (List String) :=
  if diagnose zs held keys docs a d notes accounts old ls past now ids = .conflict then
    let ss := sources (past ++ now)
    some (BookCore.reduce (trySet zs held keys docs a d notes accounts old ls past now ids) ss ss)
  else none

theorem core_iff (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    (core zs held keys docs a d notes accounts old ls past now ids).isSome = true ↔
      meaning zs held keys docs a d notes accounts old ls past now (entries zs notes ids) .conflict := by
  rw [← diagnose_exact _ _ _ _ _ _ _ _ _ _ _ _ ha ids cover,core]
  split <;> simp_all

theorem minimal105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids)
    (ss : List String) (hit : core zs held keys docs a d notes accounts old ls past now ids = some ss) :
    let ok := feasible zs held keys docs a d notes accounts old ls past now (entries zs notes ids)
    ss ≠ [] ∧ (∀ i ∈ ss, ∃ x ∈ past ++ now, x.source = i) ∧
    BookCore.irreducible ok ss ∧
    ∀ t, (∀ i ∈ t, i ∈ ss) → (∃ i ∈ ss, i ∉ t) → ok t := by
  unfold core at hit
  split at hit
  case inr => contradiction
  rename_i bad
  have why := (diagnose_exact _ _ _ _ _ _ _ _ _ _ _ _ ha ids cover .conflict).mp bad
  change addressed _ _ _ _ _ ∧ underlying _ _ _ _ _ _ _ _ _ _ _ ∧
    ¬ BookCitation.possible _ _ _ _ _ _ _ _ _ _ _ _ _ at why
  let ok := feasible zs held keys docs a d notes accounts old ls past now (entries zs notes ids)
  let test := trySet zs held keys docs a d notes accounts old ls past now ids
  have fail : ¬ok (sources (past ++ now)) := by
    dsimp only [ok,feasible]
    rw [(both past now).1,(both past now).2]
    exact why.2.2
  have sub := weaken zs held keys docs a d notes accounts old ls past now (entries zs notes ids)
  have correct (ss) : test ss = true ↔ ok ss :=
    BookCitation.exact105 _ _ _ _ _ _ _ _ _ _ _ _ ha ids cover
  have minProof := BookCore.minimize test ok correct sub (sources (past ++ now)) _ fail
  have inc := BookCore.small test (sources (past ++ now)) (sources (past ++ now))
  cases hit
  refine ⟨?_,fun i m => (occurs ..).mp (inc _ m),
    ⟨minProof.1,fun i m => minProof.2 i (inc i m) m⟩,?_⟩
  · intro e
    apply minProof.1
    rw [e]
    obtain ⟨g,f,u,v,h⟩ := why.2.1
    exact ⟨g,f,u,v,h,by simp [evidence,in_select],by simp [evidence,in_select]⟩
  rintro t incl ⟨i,m,no⟩
  apply sub _ _ _ (minProof.2 i (inc i m) m)
  intro j hj
  exact (BookCore.kept ..).mpr ⟨incl j hj,by rintro rfl; contradiction⟩

end Obligations.Audit.BookCitation
