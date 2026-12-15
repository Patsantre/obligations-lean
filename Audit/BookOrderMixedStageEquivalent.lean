import Audit.BookOrderMixedStageSeparate
import Audit.SetoffOrderRealizability
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

open SetoffOrderRealizability
variable {C V E : Type} [DecidableEq V]
variable (c₀ : C) (cs : List C) (view : Setoff.Result P → C → Except E V)
variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
variable (liftError : Damages.Issue String → E)
def assessment : Assessment (File P) Unit := ⟨⟨b,ns⟩,seen,seen,()⟩
local notation "A" => assessment b ns seen

def projections (ys : Stages P) :=
  (stageOrderRead b ns seen view ys).mapError liftError

theorem project (ys : Stages P) :
    projections view b ns seen liftError ys =
      ((replay b ns seen ys).map view).mapError liftError := by
  unfold projections replay
  rw [← stageOrderRead_map]
  rfl

theorem old_check :
    Observed.check A (c₀ :: cs) (fun _ => view) liftError = true ↔
      stable (c₀ :: cs) view b ns seen := by
  have lemma₁ := Observed.check_iff_witness A c₀ cs (fun _ => view) (fun _ => True) liftError
  dsimp only at lemma₁
  rw [lemma₁]
  change (∃ o, (∃ xs, (noticeStages b ns seen).map byDecision = .ok xs ∧
        projections view b ns seen liftError xs = .ok o) ∧
      ∀ ys c f, (c ∈ c₀ :: cs ∧ ∃ xs, (noticeStages b ns seen).map byDecision = .ok xs ∧
        StageOrder xs ys ∧ (projections view b ns seen liftError ys).bind (fun z => z c) = f) →
        ∃ v, f = .ok v ∧ o c = .ok v) ↔ _
  cases plan : noticeStages b ns seen with
  | error err => simp [stable,plan,Except.map]
  | ok raw =>
    simp only [stable,plan,Except.map,Except.ok.injEq,exists_eq_left']
    constructor
    · rintro ⟨o,good,laws⟩
      rw [project] at good
      cases read : replay b ns seen (byDecision raw) with
      | error e => simp [read,Except.map,Except.mapError] at good
      | ok out =>
        simp only [read,Except.map,Except.mapError,Except.ok.injEq] at good
        subst o
        refine ⟨out,?_⟩
        intro ys ord
        have each (c) (m : c ∈ c₀ :: cs) := laws ys c _ ⟨m,ord,rfl⟩
        simp only [project] at each
        cases e : replay b ns seen ys with
        | error err =>
          have impossible := each c₀ (.head _)
          simp [e,Except.map,Except.mapError,Except.bind] at impossible
        | ok z =>
          refine ⟨z,rfl,?_⟩
          intro c m
          obtain ⟨v,x,y⟩ := each c m
          exact ⟨v,y,by simpa [e,Except.map,Except.mapError,Except.bind] using x⟩
    rintro ⟨out,all⟩
    obtain ⟨z,ok,same⟩ := all _ (original_order _)
    refine ⟨view z,by rw [project,ok]; rfl,?_⟩
    rintro ys c f ⟨m,ord,rfl⟩
    obtain ⟨t,run,eq⟩ := all ys ord
    obtain ⟨v,p,q⟩ := same c m
    obtain ⟨w,u,g⟩ := eq c m
    cases Except.ok.inj (p.symm.trans u)
    exact ⟨v,by rw [project,run]; exact g,q⟩


variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool)
theorem independent105 (h : filed ds policy vs) (ids : List I) (ci : ∀ i, i ∈ ids) :
    robust (c₀ :: cs) view b ns seen a.journal rows vs edge independent ids [] = some true ↔
      Timeline.audit a.journal rows vs edge ids = some true ∧
      Observed.check A (c₀ :: cs) (fun _ => view) liftError = true := by
  rw [robust105 _ _ _ _ _ _ _ _ _ _ h ids [] ci (fun e => nomatch e),
    separate105,automatic105 ds policy vs edge h ids ci,old_check]

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
