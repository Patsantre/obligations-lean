import Audit.BookArchiveRead
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable (a : Archive P) (req : Request P B) (profile : Profile)
def load : Option (Packet P B) :=
  (expand a req).bind fun form =>
  (Desk.readForm form).bind fun doc =>
  (Intake.decode doc).bind fun p =>
  if (processing p).any (fun v => checkEvidence a p v) = true ∧ p.q.reading = profile ∧ passes p = true then some p else none

def represents (p : Packet P B) :=
  ∃ form, Common.lookup a req form ∧ Desk.describes form (strip p) ∧
    ∃ v, evidence a p v ∧ ∃ s : Source P profile, Matches p v s ∧ FromArchive a s

theorem anyTrue {X : Type} (x : Option X) (f : X → Bool) :
    x.any f = true ↔ ∃ v, x = some v ∧ f v = true := by cases x <;> simp [Option.any]

theorem load_exact (p : Packet P B) : load a req profile = some p ↔ represents a req profile p := by
  simp only [load,Option.bind_eq_some,expand_exact,Desk.read_exact,Intake.decode_exact]
  constructor
  · rintro ⟨form,h,_,g,x,rfl,ok⟩
    split at ok
    · rename_i e
      cases ok
      obtain ⟨has,read,valid⟩ := e
      obtain ⟨v,run,ev⟩ := (anyTrue ..).mp has
      obtain ⟨w,s,m⟩ := (admission p ⟨g.2.2⟩ read).mp valid
      have eq : v = w := Option.some.inj (run.symm.trans ((Intake.compute_exact ..).mpr m.input.1))
      subst w
      exact ⟨form,h,g,v,(evidence_exact ..).mp ev,s,m,origin _ _ _ _ _ h g
        ((evidence_exact ..).mp ev) m⟩
    contradiction
  rintro ⟨form,h,g,v,ev,s,m,_⟩
  have read : p.q.reading = profile := by rw [← m.court]; exact s.reading
  exact ⟨form,h,_,g,p,rfl,if_pos
    ⟨(anyTrue ..).mpr ⟨v,(Intake.compute_exact ..).mpr m.input.1,(evidence_exact ..).mpr ev⟩,read,(admission p ⟨g.2.2⟩ read).mpr ⟨v,s,m⟩⟩⟩

structure Input where
  form : Desk.Form P B
  found : Common.lookup a req form
  file : OriginTrace.File form profile
  backed : evidence a file.packet file.data.result

theorem input_exact (p : Packet P B) : load a req profile = some p ↔
    ∃ d : Input a req profile, d.file.packet = p := by
  rw [ArchiveIntake.load_exact]
  constructor
  · rintro ⟨form,h,g,v,e,s,m,_⟩
    have read : p.q.reading = profile := by rw [← m.court]; exact s.reading
    have ok : LocalChecks p := ⟨g.2.2⟩
    obtain ⟨d⟩ := (data_exact p).mpr ⟨ok,(admission p ok read).mpr ⟨v,s,m⟩⟩
    have eq : d.result = v := Option.some.inj (((Intake.compute_exact ..).mpr d.input.1).symm.trans
      ((Intake.compute_exact ..).mpr m.input.1))
    rw [← eq] at e
    exact ⟨⟨form,h,⟨p,g,read,d⟩,e⟩,rfl⟩
  rintro ⟨d,rfl⟩
  exact ⟨_,d.found,d.file.original,_,d.backed,_,d.file.matched,
    origin _ _ _ _ _ d.found d.file.original d.backed d.file.matched⟩

end Obligations.Audit.BookFill.ArchiveIntake
