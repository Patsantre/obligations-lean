import Audit.BookJointRecordsMoney
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {h : Dossier} {c : Context} {u v : Outcome}

variable {bad qs : List Record}

theorem twoNames (P : Record → Prop) (base : Record)
    (sub : ∀ q, P q → q ∈ qs)
    (few : ∀ a b d, P a → P b → P d → a ≠ b → a ≠ d → b ≠ d → False) :
    ∃ a ∈ base :: qs, ∃ b ∈ base :: qs, ∀ r, P r → r = a ∨ r = b := by
  by_cases yes : ∃ a, P a
  · obtain ⟨a,i⟩ := yes
    refine ⟨a,.tail _ (sub a i),?_⟩
    by_cases next : ∃ b, P b ∧ a ≠ b
    · obtain ⟨b,j,ne⟩ := next
      refine ⟨b,.tail _ (sub _ j),?_⟩
      intro d k
      by_cases ad : a = d
      · exact .inl ad.symm
      by_cases bd : b = d
      · exact .inr bd.symm
      exact False.elim (few a b d i j k ne ad bd)
    exact ⟨a,.tail _ (sub _ i),fun r k => .inl (Classical.byContradiction
      fun ne => next ⟨r,k,Ne.symm ne⟩)⟩
  exact ⟨base,.head _,base,.head _,fun r k => False.elim (yes ⟨r,k⟩)⟩

def triples (h : Dossier) (qs : List Record) :=
  ∀ a ∈ baseline h :: qs, ∀ b ∈ baseline h :: qs, ∀ d ∈ baseline h :: qs,
    JointlyRealizable (model h [a,b,d])

theorem takeThree (t : triples h qs) (c : Context)
    {a b d : Record} (ma : a ∈ baseline h :: qs) (mb : b ∈ baseline h :: qs)
    (md : d ∈ baseline h :: qs) :
    ∃ u, possible h c u ∧ accepts h a u = true ∧ accepts h b u = true ∧ accepts h d u = true := by
  obtain ⟨u,g,w⟩ := (explain105 h c _).mp ((joint105 ..).mp (t _ ma _ mb _ md))
  exact ⟨u,g,w _ (by simp),w _ (by simp),w _ (by simp)⟩

theorem Conflict.creditCover (g : Conflict h c bad) (sub : ∀ q ∈ bad, q ∈ qs)
    (t : triples h qs) :
    ∃ a ∈ baseline h :: qs, ∃ b ∈ baseline h :: qs, ∃ d ∈ baseline h :: qs,
      ∀ r ∈ bad, moneySide r ≠ true → r = a ∨ r = b ∨ r = d := by
  have st (r : Record) (m : r ∈ bad) (other : moneySide r ≠ true) (n : interval r ≠ true) :
      ∃ s, r = .stage s := by
    cases r <;> simp_all only [moneySide,interval,ne_eq,not_true_eq_false] <;> exact ⟨_,rfl⟩
  obtain ⟨a,ma,b,mb,cover⟩ := twoNames (fun r => r ∈ bad ∧ interval r = true) (baseline h)
    (fun r m => sub r m.1)
    (fun _ _ _ i j k => g.twoIntervals i.1 j.1 k.1 i.2 j.2 k.2)
  have one : ∃ d ∈ baseline h :: qs, ∀ r ∈ bad, moneySide r ≠ true → interval r ≠ true → r = d := by
    by_cases someStage : ∃ s, Record.stage s ∈ bad
    · obtain ⟨s,m⟩ := someStage
      have mem : Record.stage s ∈ baseline h :: qs := .tail _ (sub _ m)
      refine ⟨_,mem,?_⟩
      intro r mr other n
      obtain ⟨k,rfl⟩ := st r mr other n
      obtain ⟨u,_,hs,hk,_⟩ := takeThree t c mem (.tail _ (sub _ mr)) mem
      simp only [accepts,decide_eq_true_eq] at hs hk
      exact congrArg _ (hk.symm.trans hs)
    refine ⟨_,.head _,?_⟩
    intro r mr other n
    obtain ⟨k,rfl⟩ := st r mr other n
    exact False.elim (someStage ⟨k,mr⟩)
  obtain ⟨d,md,other⟩ := one
  refine ⟨a,ma,b,mb,d,md,?_⟩
  intro r mr ne
  by_cases i : interval r = true
  · rcases cover _ ⟨mr,i⟩ with e|e
    · exact .inl e
    exact .inr (.inl e)
  exact .inr (.inr (other r mr ne i))

theorem Conflict.short (g : Conflict h c bad) (sub : ∀ q ∈ bad, q ∈ qs)
    (rect : rectangular h) (t : triples h qs) : False := by
  by_cases side : ∃ q ∈ bad, moneySide q = true
  · obtain ⟨q,m,k⟩ := side
    have all (a : Record) (ma : a ∈ bad) : moneySide a = true := by
      cases e : moneySide a
      · exact False.elim (g.singleSide rect ma m e k)
      rfl
    obtain ⟨a,ma,b,mb,cover⟩ := twoNames (fun r => r ∈ bad) (baseline h) sub
      (fun i j k x y z => g.twoMoney x y z (all i x) (all j y) (all k z))
    obtain ⟨u,x,y,z,_⟩ := takeThree t c ma mb ma
    apply g.fail
    refine ⟨u,x,?_⟩
    intro r mr
    rcases cover r mr with rfl|rfl
    · exact y
    exact z
  obtain ⟨a,ma,b,mb,d,md,get⟩ := g.creditCover sub t
  obtain ⟨u,x,y,z,w⟩ := takeThree t c ma mb md
  apply g.fail
  refine ⟨u,x,?_⟩
  intro r mr
  rcases get _ mr (fun eq => side ⟨_,mr,eq⟩) with rfl|rfl|rfl <;> assumption

theorem triples105 (rect : rectangular h) :
    JointlyRealizable (model h qs) ↔ triples h qs := by
  constructor
  · intro all a ma b mb d md
    obtain ⟨u,x,w⟩ := (explain105 h standard _).mp ((joint105 ..).mp all)
    have hit (r : Record) (m : r ∈ baseline h :: qs) : accepts h r u = true := by
      rcases List.mem_cons.mp m with rfl|k
      · exact baseline105 _ _ _ x.1
      exact w _ k
    rw [joint105,explain105 h standard]
    refine ⟨u,x,?_⟩
    intro r m
    apply hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> assumption
  intro t
  rw [joint105]
  cases e : explain h qs with
  | none => rfl
  | some bad =>
    obtain ⟨sub,fail,need⟩ := core105 h standard qs bad e
    exact False.elim ((Conflict.mk fail need).short sub rect t)

theorem receiptTriples105 (p : Pair) (s : Side) (versions : h.versions = variants p s) :
    JointlyRealizable (model h qs) ↔ triples h qs :=
  triples105 (both p s versions)

end Obligations.Audit.BookJointRecords
