import Audit.ArchiveCalendar

namespace Obligations.Audit.ArchiveInputs
open ArchiveCalendar CourtAwardParagraphs CourtCappedAward CourtCappedHistory Damages
open CourtOffsetConsistency (Hearing)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (c : Cut K P)

def records : Bool :=
  let f := c.file
  !f.completeThrough.before c.cut &&
    (f.entries c.cut c.known (· == .paidPenalty)).toOption.isSome &&
    (f.entries c.cut c.known (· == .paidDamages)).toOption.isSome &&
    match f.entries c.cut c.known (fun x => x matches .restored _) with
    | .error _ => false
    | .ok xs => (f.assessLoss xs c.cut c.known).toOption.isSome

private theorem present {α β : Type} (x : Except α β) :
    x.toOption.isSome = true ↔ ∃ v, x = .ok v := by
  cases x <;> simp [Except.toOption]

private theorem negOk (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide

theorem records_iff : records c = true ↔ Nonempty (Ledger (c.view h) c.file) := by
  simp only [records,Bool.and_eq_true,negOk,present]
  constructor
  · rintro ⟨⟨⟨complete,⟨ps,p⟩⟩,⟨ds,d⟩⟩,r⟩
    cases e : c.file.entries c.cut c.known (fun x => x matches .restored _) with
    | error => rw [e] at r; contradiction
    | ok xs =>
      simp only [e,present] at r
      obtain ⟨loss,l⟩ := r
      exact ⟨⟨xs,ps,ds,loss,complete,e,p,d,l⟩⟩
  · rintro ⟨l⟩
    refine ⟨⟨⟨l.complete,⟨_,l.fines⟩⟩,⟨_,l.payments⟩⟩,?_⟩
    have r := l.rests
    simp only [Cut.view] at r
    split
    · rename_i _ e
      cases (r.symm.trans e)
    · rename_i xs e
      have eq := Except.ok.inj (r.symm.trans e)
      subst xs
      exact (present _).mpr ⟨_,l.assessed⟩

def clause (t : LimitTerms K P) : Bool :=
  match t.statute,t.clause with
  | some law,some cl =>
    decide (t.ref = c.file.ref) && law.ceiling.isSome &&
    !c.cut.before cl.agreed && cl.agreed.before c.file.ref.occurred &&
    (cl.adhesion.atTime c.known).isSome && (cl.consumerCreditor.atTime c.known).isSome &&
    cl.intentRecordClosed.isNone && (cl.intentionalBreach.atTime c.known).isSome &&
    decide (cl.otherBar.atTime c.known = some false)
  | _,_ => false

def scope : Bool :=
  (c.file.limit matches .full) && match c.file.limitTerms with
    | none => true
    | some t => clause c t

theorem basis_iff : (records c && scope c) = true ↔ Nonempty (Basis h c) := by
  have full : (c.file.limit matches .full) = true ↔ c.file.limit = .full := by
    cases c.file.limit <;> simp
  simp only [scope,Bool.and_eq_true,records_iff h,full]
  constructor
  · rintro ⟨⟨l⟩,mode,terms⟩
    cases e : c.file.limitTerms with
    | none => exact ⟨.full l mode e⟩
    | some t =>
      obtain ⟨ref,law,cl⟩ := t
      cases law <;> cases cl <;> simp only [e,clause,Bool.and_eq_true,
        decide_eq_true_eq,negOk,Option.isSome_iff_exists] at terms
      all_goals try contradiction
      rename_i law cl
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,⟨ceil,ce⟩⟩,cut⟩,early⟩,⟨ad,ad'⟩⟩,⟨co,co'⟩⟩,closed⟩,⟨intent,int'⟩⟩,bar⟩ := terms
      exact ⟨.clause l ⟨c.file,law,cl,ceil,ad,co,intent⟩ rfl
        ⟨mode,e,ce,cut,early,ad',co',by cases z : cl.intentRecordClosed <;> simp_all,int',bar⟩⟩
  · rintro ⟨b⟩
    cases b with
    | full l mode terms => exact ⟨⟨l⟩,mode,by rw [terms]⟩
    | clause l v same valid =>
      obtain ⟨f,law,cl,ceil,ad,co,intent⟩ := v
      change f = c.file at same
      subst f
      obtain ⟨mode,e,ce,cut,early,ad',co',closed,int',bar⟩ := valid
      refine ⟨⟨l⟩,mode,?_⟩
      change c.file.limitTerms = some ⟨c.file.ref,some law,some cl⟩ at e
      dsimp only at ce closed
      simp [e,clause,ce,cut,early,ad',co',closed,int',bar]

variable (s : Source K P) (d : Observation)

def document : Bool :=
  match c.file.penalty with
  | none => true
  | some r => ((c.view h).readFiled c.file).toOption == some r.decision.awarded

theorem document_iff : document h c = true ↔ ∀ r, c.file.penalty = some r →
    (c.view h).readFiled c.file = .ok r.decision.awarded := by
  cases e : c.file.penalty with
  | none => simp [document,e]
  | some r =>
    cases v : (c.view h).readFiled c.file <;> simp [document,e,v,Except.toOption]

def check : Bool :=
  let u := d.fromFile s.file
  let v := u.view s.hearing
  (CourtAwardEvidence.checkFacts v s.terms).toOption.isSome &&
    (v.checkTariff s.terms u.file).toOption.isSome &&
    document s.hearing u && (records u && scope u)

private theorem unitOk {E : Type} (x : Except E Unit) :
    x.toOption.isSome = true ↔ x = .ok () := by
  cases x <;> simp [Except.toOption]

theorem check_iff : check s d = true ↔ Valid s d := by
  unfold check
  dsimp only
  rw [Bool.and_eq_true,basis_iff s.hearing,Bool.and_eq_true,document_iff,
    Bool.and_eq_true,unitOk,unitOk]
  constructor
  · rintro ⟨⟨⟨facts,tariff⟩,doc⟩,basis⟩
    constructor <;> intro t m <;> have eq : t = d := by simpa using m
    all_goals subst t
    · exact facts
    · exact tariff
    · exact doc
    · exact basis
  · intro h
    exact ⟨⟨⟨h.facts _ (.head _),h.tariff _ (.head _)⟩,h.document _ (.head _)⟩,h.accounts _ (.head _)⟩

theorem all_valid : ∃ n, Calendar s (fun d : {t // check s t = true} => d.val) (canonical s n) :=
  simultaneous _ _ (fun t => (check_iff s _).mp t.property)

end Obligations.Audit.ArchiveInputs
