import Audit.BookFillActor
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (o : Full (accountFields Id Party V))

def episodeAt : AttributionPair Id Party := o (.inr (some (.inr (some (some none)))))
def episodeKey : AttributionPair Id Party := ((BookSanctions.file q).ref,billed q)

theorem actor_line (y : AttributionPair Id Party) :
    ParagraphFields.extendsReport o (actorLine V y) ↔ episodeAt o = y := by
  constructor
  · intro h
    exact h (.inr (some (.inr (some (some none))))) _ rfl
  rintro h (k | (_ | (j | (_ | (_ | (_ | l)))))) v e
  all_goals first | exact Eq.trans h (Option.some.inj e) | cases e

def attribution :=
  fits (faultItem q f closed V) terms xs q.reading o ∧ fits (actorItem q u V) terms xs q.reading o

theorem actor_fit (fault : faultOK q f closed) :
    attribution q terms xs u f closed o ↔ connected q u f closed ∧ episodeAt o = episodeKey q := by
  constructor
  · rintro ⟨⟨y,w,h⟩,a,v,g⟩
    have e := (actor_line o ((BookSanctions.file q).ref,examined q f closed y)).mp h
    have j := (actor_line o (a.claim,billed q)).mp g
    have same := e.symm.trans j
    have l : y = found q f closed := w.1
    have r := congrArg Prod.fst same
    exact ⟨⟨⟨a,v,r.symm⟩,(congrArg (examined q f closed) l.symm).trans (congrArg Prod.snd same)⟩,j.trans (congrArg (·,billed q) r.symm)⟩
  rintro ⟨⟨⟨a,v,h⟩,eq⟩,g⟩
  obtain ⟨y,w⟩ := ResponsibilityConsistency.episode_realizable _ fault
  have l : examined q f closed y = billed q := (congrArg (examined q f closed) (show y = found q f closed from w.1)).trans eq
  exact ⟨⟨y,w,(actor_line o _).mpr (g.trans (congrArg ((BookSanctions.file q).ref,·) l.symm))⟩,
    a,v,(actor_line o _).mpr (g.trans (congrArg (·,billed q) h.symm))⟩

def afterFault := exceptFor afterOffset faultRoot
def afterActor := exceptFor afterFault actorRoot
theorem wantFault : afterOffset faultRoot := (needed_exact ..).mp rfl
theorem wantActor : afterFault actorRoot := ⟨(needed_exact ..).mp rfl,by intro bad; cases bad⟩

variable (s : Supply Id Party (accountFields Id Party V) afterActor)
noncomputable def withActor : Supply Id Party (accountFields Id Party V) afterOffset :=
  add faultRoot (faultItem q f closed V) (add actorRoot (actorItem q u V) s)

theorem actor_ready (act : actorOK q u) (fault : faultOK q f closed) :
    allReady terms xs q.reading (withActor q u f closed s) ↔ allReady terms xs q.reading s := by
  obtain ⟨g,h⟩ := prepared (V := V) q terms xs u f closed act fault
  unfold withActor
  rw [add_ready faultRoot _ _ terms xs q.reading wantFault (leader_root faultRoot),
    add_ready actorRoot _ _ terms xs q.reading wantActor (leader_root actorRoot),
    and_iff_right h,and_iff_right g]

theorem actor_all_fit (fault : faultOK q f closed) :
    allFit terms xs q.reading (withActor q u f closed s) o ↔
      (connected q u f closed ∧ episodeAt o = episodeKey q) ∧ allFit terms xs q.reading s o := by
  unfold withActor
  rw [add_fits faultRoot _ _ terms xs q.reading wantFault (leader_root faultRoot),
    add_fits actorRoot _ _ terms xs q.reading wantActor (leader_root actorRoot),← and_assoc,
    ← actor_fit q terms xs u f closed o fault]
  rfl

end Obligations.Audit.BookFill
