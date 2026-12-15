import Audit.TransferPriorityProof

namespace Obligations.Audit.TransferPriority
open ClaimTransfer Priority FormationTransfer TransferDelta CreditMoneyCatalog
open Surety (Moment)
open CreditMoneyRegistry (Reading)
open Consistency Composition
variable {P : Type} [DecidableEq P]

def raw (c : Contest P) (t : Moment) :=
  let r := race c
  rowsThrough r.right.claim.id r.right.available t c.original true

def history (c : Contest P) (w : Wire P) (t : Moment) : Option (TransferRisk.History P) := do
  let r := race c
  let p ← match w.event with
    | .pay p | .payAllocated p 0 => some p
    | _ => none
  let order ← (r.atTime w.time t).toOption
  let first ← order.first
  return ⟨r.right.claim.id,r.right.claim.creditor,p,first,order.laterGrants,c.facts,c.through⟩

def report (c : Contest P) (w : Wire P) (t : Moment) :=
  (race c).riskAt w.id c.facts c.through t t

def validate (c : Contest P) (w : Wire P) (t : Moment) :=
  success (report c w t) fun risk =>
    match risk with
    | none => true
    | some x => (history c w t).any fun h =>
        success (TransferRisk.assess h w.time t) (fun y => decide (y = some x))

def safe (c : Contest P) (w : Wire P) (t : Moment) :=
  report c w t = .ok none ∨
    ∃ x h, report c w t = .ok (some x) ∧ history c w t = some h ∧
      TransferRisk.assess h w.time t = .ok (some x) ∧
      Witness (TransferRisk.model P) ⟨h,w.time,t,()⟩ x ∧
      x.earlier = h.first ∧ x.paidTo = h.payment.recipient ∧ x.amountPaid = h.payment.quantity

theorem validate_iff (c : Contest P) (w : Wire P) (t : Moment) :
    validate c w t = true ↔ safe c w t := by
  simp only [validate,ok_iff,safe]
  constructor
  · rintro ⟨_|x,h,k⟩
    · exact .inl h
    simp only [some_iff,ok_iff,decide_eq_true_eq] at k
    obtain ⟨a,e,_,get,rfl⟩ := k
    exact .inr ⟨x,a,h,e,get,TransferRisk.registered _ _ _ _ get⟩
  rintro (e|⟨x,h,r,m,v,_⟩)
  · exact ⟨_,e,rfl⟩
  refine ⟨_,r,?_⟩
  exact (some_iff ..).mpr ⟨h,m,(ok_iff ..).mpr ⟨_,v,decide_eq_true rfl⟩⟩

def title (c : Contest P) (t : Moment) :=
  ((race c).atTime t t).toOption.bind Order.first

def stays (c : Contest P) (a b : Moment) :=
  match title c a with
  | none => true
  | some g => b.before a || decide (title c b = some g)

theorem stays_iff (c : Contest P) (a b : Moment) :
    stays c a b = true ↔ ∀ g, title c a = some g → b.before a = false → title c b = some g := by
  unfold stays
  cases title c a <;> cases b.before a <;> simp

/-- Исходная выписка не должна заранее содержать результат разрешения спора. -/
def authentic (w e : Wire P) : Bool :=
  match w.event,e.event with
  | .protectedAtOther ..,_ => false
  | .pay p,.protectedAtOther _ q _ | .payAllocated p 0,.protectedAtOther _ q _ =>
      decide (w.id = e.id ∧ w.time = e.time ∧ w.right = e.right ∧ p = q)
  | _,_ => decide (w = e)

def originals (xs : List (Slice P)) (c : Contest P) :=
  c.original.filter (fun w => decide (w.right = c.bundle.link.origin.target.duty) &&
    xs.any (fun x => !x.time.before w.time))

def matched (xs : List (Slice P)) (c : Contest P) :=
  (∀ w ∈ originals xs c, ∃ e ∈ incoming c.bundle xs, authentic w e = true) ∧
  (∀ e ∈ incoming c.bundle xs, ∃ w ∈ originals xs c, authentic w e = true)

def review (xs : List (Slice P)) (c : Contest P) : Bool :=
  let days := active c.bundle xs
  (originals xs c).all (fun w => (incoming c.bundle xs).any (authentic w)) &&
  (incoming c.bundle xs).all (fun e => (originals xs c).any (fun w => authentic w e)) &&
  days.all fun x =>
    inspectAt c x.time &&
    (success (raw c x.time) fun ws => ws.all (fun w => validate c w x.time)) &&
    days.all (fun y => stays c x.time y.time)

def reviewed (xs : List (Slice P)) (c : Contest P) :=
  matched xs c ∧ ∀ x ∈ active c.bundle xs, resolved c x.time ∧
    (∃ ws, raw c x.time = .ok ws ∧ ∀ w ∈ ws, safe c w x.time) ∧
    ∀ y ∈ active c.bundle xs, ∀ g, title c x.time = some g → y.time.before x.time = false →
      title c y.time = some g

theorem review_iff (xs : List (Slice P)) (c : Contest P) :
    review xs c = true ↔ reviewed xs c := by
  simp only [review,reviewed,matched,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,inspect_iff,ok_iff,validate_iff,
    stays_iff,and_assoc]

def check (os : FormationCheck.Sources P) (s : Reading) (xs : List (Slice P)) (cs : List (Contest P)) :=
  certify os s xs (cs.map Contest.bundle) && cs.all (review xs)

theorem joint (os : FormationCheck.Sources P) (s : Reading) (xs : List (Slice P)) (cs : List (Contest P)) :
    check os s xs cs = true ↔
      distinctSources ((cs.map Contest.bundle).map Bundle.link) = true ∧
      ∃ out, (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
        (∀ d other reply, FormationCase.consistent os s xs d other reply → other = out) ∧
        ∀ c ∈ cs, reviewed xs c ∧ linked os xs out c.bundle.link ∧ traced xs c.bundle ∧
          complete xs c.bundle ∧ perDate xs out c.bundle := by
  rw [check,Bool.and_eq_true,TransferDelta.exact,List.all_eq_true]
  constructor
  · rintro ⟨⟨keys,out,h,u,f⟩,all⟩
    exact ⟨keys,out,h,u,fun c m => ⟨(review_iff ..).mp (all c m),f _ (List.mem_map.mpr ⟨c,m,rfl⟩)⟩⟩
  rintro ⟨keys,out,h,u,f⟩
  refine ⟨⟨keys,out,h,u,?_⟩,fun c m => (review_iff ..).mpr (f c m).1⟩
  intro b mem
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
  exact (f c m).2

/-- Достаточно совпадения договоров, приобретателей и моментов. Суммы,
уже распределённые расчётом, в предпосылке не сравниваются. -/
def signature (g : Title P) := (g.deal,g.recipient,g.time)

theorem sameWinner (g k : Title P) (gs ks : List (Title P))
    (h : leads g gs) (j : leads k ks)
    (same : ∀ a, a ∈ (g::gs).map signature ↔ a ∈ (k::ks).map signature) :
    signature g = signature k := by
  obtain ⟨x,mx,ex⟩ := List.mem_map.mp ((same (signature g)).mp
    (List.mem_map.mpr ⟨g,.head _,rfl⟩))
  obtain ⟨y,my,ey⟩ := List.mem_map.mp ((same (signature k)).mpr
    (List.mem_map.mpr ⟨k,.head _,rfl⟩))
  have tx : x.time = g.time := congrArg (fun a => a.2.2) ex
  have ty : y.time = k.time := congrArg (fun a => a.2.2) ey
  have le := (firstOnly _ _ h _ my).2.1
  rw [ty,← tx] at le
  have eq := (firstOnly _ _ j _ mx).2.2.mp le
  exact ex.symm.trans (congrArg signature eq)

open CreditMoneyLife CreditMoneyComplete

theorem distribution (os : FormationCheck.Sources P) (s : Reading) (xs : List (Slice P))
    (cs : List (Contest P)) (ok : check os s xs cs = true)
    (c : Contest P) (member : c ∈ cs) :
    ∃ (out : CreditMoneyLifeSeries.Results xs), ∃ m : c.bundle.link.origin.target ∈ keys xs,
      (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
      ∀ v r, State.live v r ∈ out ⟨c.bundle.link.origin.target,m⟩ →
        ∀ g gs, (race c).atTime v.frame.time v.frame.time = .ok ⟨some g,gs⟩ →
          leads g gs ∧ (r ()).due ≤ g.units ∧
          ∃ p, (race c).positionAt v.frame.time v.frame.time c.evidence = .ok (some p) ∧
            p.assigned = (r ()).due ∧ p.original = 0 ∧ p.elsewhere = 0 ∧
            p.discharged + (r ()).due = c.bundle.link.origin.principal := by
  obtain ⟨_,out,all,_,f⟩ := (joint ..).mp ok
  obtain ⟨rev,_,_,_,m,each⟩ := f c member
  refine ⟨out,m,all,?_⟩
  intro v r live g gs e
  have good := (all (fun _ _ => ⟨⟨False,False,False⟩,none⟩)).1
  have inside := FormationTimeline.occurs _ _ _ _ _ (good.1.2 ⟨_,m⟩) v r live
  have ref := found (CreditMoneyComplete.raw v) (v.frame.rows ())
  rw [v.frame.same] at ref
  have mem : CreditMoneyComplete.raw v ∈ active c.bundle xs :=
    List.mem_filter.mpr ⟨inside,decide_eq_true ref⟩
  obtain ⟨_,z,a,_⟩ := each v r live
  obtain ⟨lead,_,_,_,le,amount⟩ := singleHolder c _ (rev.2 _ mem).1 g gs e _ z a
  exact ⟨lead,le,amount⟩

end Obligations.Audit.TransferPriority
