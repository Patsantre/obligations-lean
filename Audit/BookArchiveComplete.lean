import Audit.BookArchiveGenerate
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
namespace Family
variable (forms : I → Desk.Form P B) (tables : ∀ i, Tables (forms i))
variable (ids : List I) (cover : ∀ i, i ∈ ids)
variable [DecidableEq I] (locked : I → Bool)

def faithful (a : Archive P) (reqs : I → Request P B) :=
  ∃ xs, (∀ i, Desk.describes (forms i) (strip (xs i))) ∧ loads xs sarbash a reqs

def solution (a : Archive P) (reqs : I → Request P B) (f : Policy P) :=
  faithful forms a reqs ∧ f = select a reqs sarbash locked ids ∧
    ∃ ok, certificate a reqs locked ids ok

theorem sound105 (a : Archive P) (reqs : I → Request P B) (f : Policy P)
    (out : reconstruct forms tables ids cover locked = some (a,reqs,f)) :
    solution forms ids locked a reqs f := by
  unfold reconstruct at out
  split at out
  · rename_i pass
    dsimp only at out
    obtain ⟨b,e,g⟩ := Option.bind_eq_some.mp out
    split at g
    · rename_i valid
      cases g
      exact ⟨⟨_,fun i => (data_ok forms ids cover pass i).1,
        generate_sound forms tables ids cover pass _ e⟩,rfl,
        (sarbash105 _ _ _ _ cover).mp valid⟩
    contradiction
  contradiction

theorem complete105 (a : Archive P) (reqs : I → Request P B) (f : Policy P)
    (sol : solution forms ids locked a reqs f) :
    (reconstruct forms tables ids cover locked).isSome = true := by
  obtain ⟨⟨xs,desc,m⟩,_,cert⟩ := sol
  have solvedX : solved xs ids locked := ⟨a,reqs,m,cert⟩
  obtain ⟨can,same⟩ := (solve105 _ _ _ cover).mp solvedX
  have law := (representation _ _).mp can
  have read (i) := (parse_exact (forms i) (xs i)).mpr ⟨desc i,law.1 i⟩
  have pass : allParsed forms ids = true := List.all_eq_true.mpr (fun i _ => by rw [read]; rfl)
  have eq : xs = readPacket forms ids cover pass := funext fun i =>
    Option.some.inj ((read i).symm.trans (read_ok forms ids cover pass i))
  subst xs
  obtain ⟨b,e⟩ := generate_complete forms tables ids cover pass can
  have readB := generate_sound forms tables ids cover pass b e
  have valid := (lock105 _ _ _ _ _ cover).mpr ((choices _ _ _ _ _ readB).mpr same)
  rw [reconstruct,dif_pos pass]
  simp [e,valid]

theorem exact105 :
    (reconstruct forms tables ids cover locked).isSome = true ↔
      ∃ a reqs f, solution forms ids locked a reqs f := by
  constructor
  · intro test
    cases e : reconstruct forms tables ids cover locked with
    | none => rw [e] at test; contradiction
    | some x =>
      obtain ⟨a,reqs,f⟩ := x
      exact ⟨a,reqs,f,sound105 _ _ _ cover locked _ _ _ e⟩
  rintro ⟨a,reqs,f,sol⟩
  exact complete105 _ tables _ cover _ _ _ _ sol

theorem anyPolicy105 :
    (reconstruct forms tables ids cover locked).isSome = true ↔
      ∃ a reqs, faithful forms a reqs ∧ ∃ f, preserves a reqs sarbash locked f := by
  rw [exact105]
  constructor
  · rintro ⟨a,reqs,f,h,_,w⟩
    exact ⟨a,reqs,h,(lock105 _ _ _ _ _ cover).mp ((sarbash105 _ _ _ _ cover).mpr w)⟩
  rintro ⟨a,reqs,h,g⟩
  exact ⟨a,reqs,_,h,rfl,(sarbash105 _ _ _ _ cover).mp ((lock105 _ _ _ _ _ cover).mpr g)⟩

theorem preservesOriginals {a : Archive P} {reqs : I → Request P B}
    (h : faithful forms a reqs) (ds : ∀ i, OriginTrace.File (forms i) sarbash)
    (ok : ∀ i, (ArchiveIntake.load a (reqs i) sarbash).isSome = true) (i : I) :
    originals a reqs sarbash ok i = (ds i).start := by
  obtain ⟨xs,desc,m⟩ := h
  let d := recover a (reqs i) sarbash (ok i)
  apply sourceFixed (ds i) a (reqs i) d
  have e : d.file.packet = xs i :=
    Option.some.inj (((input_exact ..).mpr ⟨d,rfl⟩).symm.trans (m i))
  have g := Option.some.inj (((Desk.read_exact ..).mpr (desc i)).symm.trans
    ((Desk.read_exact ..).mpr (ds i).original))
  exact e.trans (decode_unique _ _ g rfl)
end Family
end Obligations.Audit.BookFill.ArchiveIntake
