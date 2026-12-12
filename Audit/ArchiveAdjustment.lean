import Audit.ArchivePeriods

/- Расчётное превышение платежей над начислением фиксируется отдельно.
Из него не выводится право потребовать возврат. -/
namespace Obligations.Audit.ArchiveAdjustment
open ArchiveCalendar ArchiveChanges ArchivePeriods CourtAwardParagraphs CourtCappedAward
open CourtCappedHistory Damages
open CourtOffsetConsistency (Hearing)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]
variable {h : Hearing K P} {c : Cut K P}

structure Figures where
  loss : Nat
  ceiling : Nat
  paid : Nat
  deriving DecidableEq

def data (b : Basis h c) : Figures :=
  match b with
  | .full l _ _ => ⟨l.loss.net,l.loss.net,
      sumCredits l.penalties .paidPenalty + sumCredits l.damages .paidDamages⟩
  | .clause l limits _ _ => ⟨l.loss.net,LiabilityCapConsistency.effectiveCeiling limits,
      sumCredits l.penalties .paidPenalty + sumCredits l.damages .paidDamages⟩

def gross (f : Figures) (n : Nat) := n + min (f.loss-n) f.ceiling
def excess (f : Figures) (n : Nat) := f.paid - gross f n

theorem due (b : Basis h c) (n : Nat) (o : Nat × Nat) (ok : supports b n o) :
    o.1 + o.2 = gross (data b) n - (data b).paid := by
  cases b with
  | full l mode terms =>
    have eq : o.1 + o.2 = max n l.loss.net -
        (sumCredits l.penalties .paidPenalty + sumCredits l.damages .paidDamages) := ok.1.2
    rw [eq]
    simp only [gross,data]
    omega
  | clause l v same valid =>
    have read := (supports_exact ..).mp ok
    have cap (x) : c.file.boundedDamages x c.cut c.known =
        .ok (min x (LiabilityCapConsistency.effectiveCeiling v)) := by
      rw [← same]
      exact LiabilityCapConsistency.amount_result v x _ _ valid
    have eq := Except.ok.inj (read.symm.trans (balances_exact _ _ l cap n))
    rw [eq,shares_total]
    rfl

theorem accounting (b : Basis h c) (n : Nat) (o : Nat × Nat) (ok : supports b n o) :
    o.1 + o.2 + (data b).paid = gross (data b) n + excess (data b) n ∧
    (o.1 + o.2 = 0 ∨ excess (data b) n = 0) := by
  rw [due b n o ok]
  unfold excess
  omega

variable {h' : Hearing K P} {c' : Cut K P}

theorem reconcile (b : Basis h c) (b' : Basis h' c') (n m : Nat) (x y : Nat × Nat)
    (one : supports b n x) (two : supports b' m y) :
    y.1 + y.2 + (data b').paid + gross (data b) n + excess (data b) n =
      x.1 + x.2 + (data b).paid + gross (data b') m + excess (data b') m := by
  have a := (accounting b n x one).1
  have d := (accounting b' m y two).1
  omega

theorem change_bound (b : Basis h c) (b' : Basis h' c') (n m old new : Nat) (x y : Nat × Nat)
    (one : supports b n x) (two : supports b' m y)
    (loss : (data b).loss = (data b').loss)
    (cap : (data b).ceiling = (data b').ceiling)
    (paid : (data b).paid = (data b').paid)
    (part : m + old = n + new) :
    y.1 + y.2 ≤ x.1 + x.2 + (new-old) ∧ x.1 + x.2 ≤ y.1 + y.2 + (old-new) := by
  rw [due b n x one,due b' m y two]
  unfold gross
  rw [loss,cap,paid]
  omega

variable (s : Source K P) (es : List (Entry K P))

theorem predecessor (ok : chain s es = true) (e q : Entry K P) (m : e ∈ es)
    (k : q ∈ es) (link : e.previous = some q.id)
    (old new : Nat) (r : PenaltyAward K P) (edit : e.change = .partialAward old new r) :
    ∃ p, q.doc = some p ∧ r.decision.awarded + old = p.decision.awarded + new := by
  have tail : ∃ rest : List (Entry K P), e.previous = rest.head?.map Entry.id ∧
      step rest e.change = true ∧ ∀ x ∈ rest, x ∈ es := by
    clear k
    induction es with
    | nil => contradiction
    | cons a xs ih =>
      obtain ⟨_,v,b,_,t⟩ := prior s a xs ok
      rcases List.mem_cons.mp m with rfl | l
      · exact ⟨xs,b,v,fun _ h => .tail _ h⟩
      · obtain ⟨ys,u,j,sub⟩ := ih t l
        exact ⟨ys,u,j,fun x h => .tail _ (sub x h)⟩
  obtain ⟨rest,eq,v,sub⟩ := tail
  rw [edit] at v
  obtain ⟨p,h,_,l,_,a,b⟩ := (partial_iff ..).mp v
  cases rest with
  | nil => contradiction
  | cons u us =>
    have same : q.id = u.id := Option.some.inj (link.symm.trans eq)
    have look := lookup_ok s es ok q k
    rw [same,lookup_ok s es ok u (sub u (.head _))] at look
    cases look
    exact ⟨p,h,by omega⟩

variable (dates : T → CourtAwardParagraphs.Observation)
abbrev Evidence (t : T) := Basis s.hearing ((dates t).fromFile (view s es (dates t)).file)

theorem supported (ok : Ready s es dates) (o : Option K → CourtArchiveRealization.Outcome)
    (w : Realizes s es dates o) (t : T) (e : Entry K P) (r : PenaltyAward K P)
    (act : active (dates t).known es = some e) (doc : e.doc = some r)
    (b : Evidence s es dates t) :
    ∃ x, (o (some e.id)).balances (dates t).cut (dates t).known = some x ∧
      supports b r.decision.awarded x := by
  have h := (w t).2 (dates t) (.head _) |>.2.2.2
  simp only [key,act,Option.map,(pinned s es dates ok o w t e r act doc).1] at h
  obtain ⟨x,balance,all⟩ := h
  exact ⟨x,balance,all b⟩

theorem partial_bound (ok : Ready s es dates) (o : Option K → CourtArchiveRealization.Outcome)
    (w : Realizes s es dates o) (t u : T) (q e : Entry K P)
    (one : active (dates t).known es = some q) (two : active (dates u).known es = some e)
    (link : e.previous = some q.id) (old new : Nat) (r : PenaltyAward K P)
    (edit : e.change = .partialAward old new r)
    (b : Evidence s es dates t) (b' : Evidence s es dates u) (fixed : data b = data b') :
    ∃ x y, (o (some q.id)).balances (dates t).cut (dates t).known = some x ∧
      (o (some e.id)).balances (dates u).cut (dates u).known = some y ∧
      y.1 + y.2 ≤ x.1 + x.2 + (new-old) ∧ x.1 + x.2 ≤ y.1 + y.2 + (old-new) := by
  obtain ⟨p,h,eq⟩ := predecessor _ _ ok.2.1 e q (picked _ _ _ two).1
    (picked _ _ _ one).1 link old new r edit
  obtain ⟨x,l,a⟩ := supported _ _ _ ok o w t q p one h b
  obtain ⟨y,m,d⟩ := supported _ _ _ ok o w u e r two (by simp [Entry.doc,edit]) b'
  exact ⟨x,y,l,m,change_bound b b' _ _ _ _ x y a d (congrArg Figures.loss fixed)
    (congrArg Figures.ceiling fixed) (congrArg Figures.paid fixed) eq⟩

end Obligations.Audit.ArchiveAdjustment
