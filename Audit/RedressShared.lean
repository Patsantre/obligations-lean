import Audit.RedressCharge
import Audit.OwnClosing

namespace Obligations.Audit.RedressShared
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressPostings RedressCharge OwnAccount OwnCopies
open ReturnCapacity (sum distinct)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

private theorem filter_ids (xs : List (Row K P)) (test : Row K P → Bool)
    (d : distinct (xs.map Prod.fst)) : distinct ((xs.filter test).map Prod.fst) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases h : test x with
    | false => simpa [List.filter,h] using ih d.2
    | true =>
      simp only [List.filter,h,if_true,List.map]
      refine ⟨?_,ih d.2⟩
      intro m
      obtain ⟨y,mem,eq⟩ := List.mem_map.mp m
      exact d.1 (List.mem_map.mpr ⟨_,(List.mem_filter.mp mem).1,eq⟩)

def onlyExternal (es : List (Entry K P)) (w : Row K P → Nat) (x : Row K P) :=
  if x ∈ es.map receipt then 0 else w x

theorem split_sum (xs : List (Row K P)) (es : List (Entry K P))
    (d : distinct (xs.map Prod.fst)) (u : distinct (es.map Prod.fst))
    (sub : ∀ y ∈ es, receipt y ∈ xs) (w : Row K P → Nat) :
    sum w xs = sum (fun y => w (receipt y)) es + sum (onlyExternal es w) xs := by
  let test := fun x => decide (x ∈ es.map receipt)
  have c : Copy (es.map receipt) (xs.filter test) := by
    refine ⟨filter_ids xs test d,?_⟩
    intro x
    simp only [List.mem_filter,test,decide_eq_true_eq]
    refine ⟨And.right,fun m => ⟨?_,m⟩⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact sub _ hy
  have eq (ys : List (Entry K P)) :
      (ys.map receipt).map Prod.fst = ys.map Prod.fst := by
    induction ys with
    | nil => rfl
    | cons x ys ih => rw [List.map,List.map,ih]; rfl
  have orig : Copy (es.map receipt) (es.map receipt) := ⟨by rw [eq]; exact u,fun _ => Iff.rfl⟩
  have mapped (ys : List (Entry K P)) :
      sum w (ys.map receipt) = sum (fun y => w (receipt y)) ys := by
    induction ys with
    | nil => rfl
    | cons x ys ih => rw [List.map,sum,ih]; rfl
  rw [← mapped,← same_sum c orig]
  clear c sub d
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum,ih,sum]
    cases e : test x <;> simp only [List.filter,e,sum]
    · have h : x ∉ es.map receipt := fun m => by have eq : test x = true := decide_eq_true m; rw [e] at eq; contradiction
      rw [onlyExternal,if_neg h]; omega
    · have h : x ∈ es.map receipt := of_decide_eq_true e
      rw [onlyExternal,if_pos h]; omega

variable (s : State K P) (k : K) (t : Moment)
def bank (y : Entry K P) :=
  if y.2.payer = s.initial.guarantor then here s k t (receipt y) else 0
def third (y : Entry K P) :=
  if y.2.payer = s.initial.guarantor then 0 else here s k t (receipt y)
def rest (y : Entry K P) :=
  if skipRow s.initial y then 0 else y.2.receipt.amount - bank s k t y

theorem paid (a : Cover.Account K P) (es : List (Entry K P)) (rs : List (Back K)) :
    (total a s.initial t rs es).paid = sum (bank s k t) es + sum (rest s k t) es := by
  have per (y : Entry K P) :
      (line a s.initial t rs y).paid = bank s k t y + rest s k t y := by
    by_cases who : y.2.payer = s.initial.guarantor
    · by_cases title : y.2.receipt.discharges = some true
      · by_cases z : y.2.receipt.amount = 0
        · simp [line,rest,skipRow,bank,who,here,receipt,z]
        simp [line,rest,skipRow,bank,who,here,receipt,title,z]
        split <;> omega
      simp [line,rest,bank,who,here,receipt,counts,title]
      split <;> rfl
    simp [line,rest,skipRow,bank,who]
  induction es with
  | nil => rfl
  | cons y ys ih =>
    change (line a s.initial t rs y).paid + (total a s.initial t rs ys).paid = _
    rw [per,ih,sum,sum]
    omega

variable (f : File K P) (p : Proceedings K P) (e : Evidence K P) (m : Recourse K P)
    (rates : Interest) (a : Award K P) (tr : RecoveryTrace K P)

structure Shared (xs : List (Row K P)) (es : List (Entry K P)) (rs : List (Back K))
    (lim : LiabilityLimit) (spent above : Nat) : Prop where
  state : f.stateAt t = .ok tr.state
  currency : tr.state.initial.subject = .money e.cash
  identity : e.guarantee = tr.state.initial.id ∧ e.guarantee = p.guarantee ∧ e.demand = p.demand
  external : External f p (e.withCoverPayments m.cover) t tr.state a lim spent above xs
  internal : OwnClosing.Report m.cover tr.state.initial e.cash t es rs tr.liability
  agree : ∀ y ∈ es, receipt y ∈ xs
  allocation : a.satisfied = sum (bank tr.state p.demand t) es +
    sum (third tr.state p.demand t) es + sum (onlyExternal es (here tr.state p.demand t)) xs
  expense : tr.liability.paid = sum (bank tr.state p.demand t) es + sum (rest tr.state p.demand t) es
  common : ∃ posts alloc, CapitalLedger.Common tr posts t alloc
  closing : ∀ ps, ReturnRegister.Legal tr.result.outlays tr.credits ps →
    tr.result.onPrincipal = Money.paymentDuty tr.state.initial.principal tr.state.initial.guarantor
      (Transfer.mk tr.state.initial.subject) (CapitalClosing.remaining tr ps t + tr.liability.due)

theorem joint (outer : assess f p (e.withCoverPayments m.cover) rates t = .ok a)
    (inner : f.recoveryTrace m t true = .ok tr) :
    ∃ xs es rs lim spent above, Shared t f p e m a tr xs es rs lim spent above := by
  obtain ⟨q,hq,rfl,common⟩ := (CapitalDecision.joint f m t true tr).mp inner
  obtain ⟨⟨c,currency,ok⟩,state,_⟩ := CapitalPreparation.preparedWith f m t true q hq
  obtain ⟨cash,gid,pg,key,lim,u,x,xs,ext⟩ :=
    RedressCharge.external f p (e.withCoverPayments m.cover) t q.state a rates c state currency outer
  change e.cash = c at cash
  subst c
  obtain ⟨es,rs,report⟩ := (OwnClosing.report_iff m.cover q.state.initial e.cash t q.liability).mp ok
  have copy := OwnRecords.kept _ _ report.verified.1
  have sub : ∀ y ∈ es, receipt y ∈ xs := by
    intro y mem
    apply (ext.rows.2 _).mpr
    exact (RedressRecords.member ..).mpr (.inr ⟨y,(copy.2 _).mp mem,rfl⟩)
  refine ⟨xs,es,rs,lim,u,x,state,currency,⟨gid,pg,key⟩,ext,report,sub,?_,?_,common,
    CapitalClosing.principal f m t true _ inner⟩
  · have eq : (fun y : Entry K P => here q.state p.demand t (receipt y)) =
        fun y => bank q.state p.demand t y + third q.state p.demand t y := by
      funext y
      unfold bank third
      split <;> simp
    rw [ext.credited,split_sum xs es ext.rows.1 copy.1 sub,eq,ReturnCapacity.add]
    rfl
  · change q.liability.paid = _
    rw [report.result]
    exact paid _ _ _ _ _ _

theorem equal_iff {xs es rs lim spent above}
    (h : Shared t f p e m a tr xs es rs lim spent above) :
    a.satisfied = tr.liability.paid ↔
      sum (rest tr.state p.demand t) es = sum (third tr.state p.demand t) es +
        sum (onlyExternal es (here tr.state p.demand t)) xs := by
  rw [h.allocation,h.expense]
  omega

theorem public_result (r : Recovery P K)
    (outer : assess f p (e.withCoverPayments m.cover) rates t = .ok a)
    (inner : f.recovery m t = .ok r) :
    ∃ tr, r = tr.result ∧ ∃ xs es rs lim spent above,
      Shared t f p e m a tr xs es rs lim spent above := by
  obtain ⟨_,_,_,x,run,eq,_⟩ := CapitalTrace.joint f m t true r inner
  exact ⟨x,eq,joint t f p e m rates a x outer run⟩

theorem matching {xs es rs lim spent above}
    (h : Shared t f p e m a tr xs es rs lim spent above)
    (rawRow : Row K P) (external : rawRow ∈ raw e tr.state.initial t)
    (y : Entry K P) (internal : y ∈ es) (same : rawRow.1 = y.1) :
    rawRow.2 = y.2.receipt := by
  have x : rawRow ∈ xs := (h.external.rows.2 _).mpr ((member ..).mpr (.inl external))
  have lhs := (OwnCopies.lookup xs h.external.rows.1 rawRow.1 rawRow.2).mpr x
  have rhs := (OwnCopies.lookup xs h.external.rows.1 y.1 y.2.receipt).mpr (h.agree y internal)
  rw [same,rhs] at lhs
  exact (Option.some.inj lhs).symm

theorem single_book {xs es rs lim spent above}
    (h : Shared t f p e m a tr xs es rs lim spent above)
    (sole : ∀ x ∈ raw e tr.state.initial t, ∃ y ∈ es, receipt y = x)
    (same : ∀ y ∈ es, y.2.payer = tr.state.initial.guarantor ∧
      y.2.receipt.demand = p.demand ∧ y.2.receipt.discharges = some true ∧
      tr.state.releases.keepsAccrued y.2.receipt.atTime t = .ok true) :
    a.satisfied = tr.liability.paid := by
  apply (equal_iff _ _ _ _ _ _ _ h).mpr
  have q : ∀ x ∈ xs, x ∈ es.map receipt := by
    intro x m'
    have r := (h.external.rows.2 _).mp m'
    rcases (member ..).mp r with z | ⟨y,mem,rfl⟩
    · exact List.mem_map.mpr (sole _ z)
    · have eq := OwnRecords.kept _ _ h.internal.verified.1
      exact List.mem_map.mpr ⟨y,(eq.2 _).mpr mem,rfl⟩
  have outside : sum (onlyExternal es (here tr.state p.demand t)) xs = 0 :=
    CapitalReview.zeros _ _ (fun x z => if_pos (q x z))
  have others : sum (third tr.state p.demand t) es = 0 :=
    CapitalReview.zeros _ _ (fun y z => if_pos (same y z).1)
  rw [outside,others,Nat.zero_add]
  apply CapitalReview.zeros
  intro y mem
  obtain ⟨who,k,d,survives⟩ := same y mem
  simp [rest,bank,here,receipt,counts,who,k,d,survives,Except.toOption]

end Obligations.Audit.RedressShared
