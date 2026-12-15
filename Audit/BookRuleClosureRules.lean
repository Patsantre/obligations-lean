import Audit.BookRuleClosureReady
namespace Obligations.Audit.BookRuleClosure
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (awardDue awardData allocation junior)
open BookJointRecords Consistency Composition
open BookLodgeTrace (good)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable (h : Dossier) (w : Scenario) (c : Context) (u : Outcome)

def classify (n : Nat) : CaseStage :=
  if n = 0 then .paid else if n = 350 then .unchanged else .revise

def statement (m : Nat) (s : BookLodgeTrace.Stage) (y : Amounts) : Result :=
  ⟨s,y,rest (units m (due h)) y s,BookLodgeTrace.income s (m*h.file.yield)⟩

inductive Source where
  | credit | remaining | stage | order | phase | figure (j : Field) | total

inductive Rule (h : Dossier) (w : Scenario) : Source → Record → Prop where
  | credit : Rule h w .credit (.credit w.1 w.1)
  | remaining (n : Nat) (a : awardData (allocation h.edit h.cash) w.1 n) :
      Rule h w .remaining (.remaining n n)
  | stage (n : Nat) (a : awardData (allocation h.edit h.cash) w.1 n) :
      Rule h w .stage (.stage (classify n))
  | order (o : Order) (a : choose w.2 = .ok o) : Rule h w .order (.order o)
  | phase (s) (a : good h.file s) : Rule h w .phase (.phase s)
  | figure (j : Field) (m : Nat) (s) (y : Amounts) (o : Order)
      (pos : 0 < m) (a : choose w.2 = .ok o) (b : good h.file s)
      (g : o.Allows (units m (due h)) (m*h.file.principal) y) :
      Rule h w (.figure j) (.band j (amount (statement h m s y) j) (amount (statement h m s y) j) m)
  | total : Rule h w .total (baseline h)

theorem independent (m : Nat) (s) (y : Amounts) (o : Order)
    (policy : proper h.file) (pos : 0 < m) (a : choose w.2 = .ok o) (b : good h.file s)
    (g : o.Allows (units m (due h)) (m*h.file.principal) y) :
    consistent (rescale m h.file) w.2 (units m (due h)) (statement h m s y) := by
  obtain ⟨q,run,ph,cut⟩ := (BookLodgeTrace.valid_iff (rescale m h.file) s).mpr b
  obtain ⟨val,inc,notice,edition⟩ := BookLodgeTrace.effects _ q run cut
  refine ⟨policy.1,Nat.mul_pos pos policy.2.1,⟨o,a,g⟩,⟨q,run,cut,ph,edition,notice,?_,?_⟩,rfl,rightsOf _⟩
  · rw [inc,ph]; rfl
  rw [val,ph]
  exact conserve _ _ _ _ s g

theorem category (ok : valid h c u) :
    u.answer.category = classify (awardDue h.edit h.cash u.version.1) := by
  obtain ⟨_,k,d,live,_⟩ := (refined105 ..).mp ok.2
  unfold BookEarlySale.decideAward at d
  split at d
  · obtain ⟨a,_,b,_⟩ := BookEarlySale.awardBounds h.edit h.cash u.version.1 k
    rw [← Option.some.inj d,BookEarlySale.awardStage,if_neg (Nat.ne_of_lt live),classify]
    simp only [a,b]
  cases d

theorem sound105 (ok : realizes h w c u) (i : Source) (q : Record) (r : Rule h w i q) :
    accepts h q u = true := by
  obtain ⟨⟨v,t⟩,rfl⟩ := ok
  cases r with
  | credit => simp [accepts]
  | remaining n a => simp [accepts,BookEarlySale.awardUnique t.1 a]
  | stage n a => simp [accepts,category h c u v,BookEarlySale.awardUnique t.1 a]
  | order o a => simp [accepts,a,Except.toOption]
  | phase s a =>
    have eq := Option.some.inj (((balance105 h c u v).1.2.1).symm.trans a.2.1)
    simp [accepts,eq]
  | total => exact baseline105 h c u v
  | figure j m s y o pos a b g =>
    have f := ((ready105 h u.version c).mpr ⟨u,⟨v,t⟩,rfl⟩).2.2.2.2.2.1
    have law := independent h u.version m s y o f pos a b g
    have orig := ((refined105 ..).mp v.2).2.2.2.2.2
    have eq := BookLodgeScale.agree h.file u.version.2 (due h) _ _ v.2.1 pos _ _ orig law
    have scale := congrArg (fun z => amount z j) eq
    simp only [changeUnits] at scale
    simp [accepts,inside,pos,scale]

end Obligations.Audit.BookRuleClosure
