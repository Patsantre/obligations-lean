import Audit.SharedReceipts

namespace Obligations.Audit.ReceiptCalendar
open ClaimTransfer Bargain PairTurnover SharedReceipts TurnoverCalendar NoticeCalendar
open NoticeScenarios NoticeCopies NoticeDiagnosis
open Surety (Moment)
variable {D K P I : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]

structure Demand where
  cut : Moment
  amount : Nat

variable (f : Case D K P I) (ev : List (Attribution K P))

def classify (id : K) := (reports f.series.base ev f.through id).head?

def request (v : K → Nat) (d : Demand) : Test f :=
  ⟨d.cut,fun s _ =>
    let rows := (slice f.series.base s).atOld
    some (valid (classify f ev) v rows && decide (total f.series.base.collectionRule v rows = d.amount))⟩

abbrev Item (K : Type) := Nat × Option (Rows K)

def read (xs : List (Notice K P)) (d : Demand) : Item K :=
  (d.amount,do
    if f.through.before d.cut then none else
      let s ← (ledger f xs d.cut).toOption
      let _ ← (compute f.series.base s ev f.through).toOption
      pure (slice f.series.base s).atOld)

def fits (v : K → Nat) (entry : Item K) :=
  entry.2.any fun rows => valid (classify f ev) v rows &&
    decide (total f.series.base.collectionRule v rows = entry.1)

theorem read_iff (xs : List (Notice K P)) (v : K → Nat) (d : Demand) :
    fits f ev v (read f ev xs d) = true ↔ check f ev xs (request f ev v d) = some true := by
  simp only [fits,read,check,request]
  cases f.through.before d.cut <;> simp [Option.any]
  cases ledger f xs d.cut with
  | error _ => simp [Except.toOption,Option.any]
  | ok s =>
    cases h : compute f.series.base s ev f.through <;> simp [h,Except.toOption,Option.any]

def gather (items : List (Item K)) : Rows K := items.bind fun e => e.2.getD []

theorem member (items : List (Item K)) (r : K × AtOld) :
    r ∈ gather items ↔ ∃ e ∈ items, r ∈ e.2.getD [] := by
  induction items with
  | nil => simp [gather,List.bind]
  | cons i rest ih =>
    change r ∈ i.2.getD [] ++ gather rest ↔ _
    rw [ChoiceLossBook.mem_append,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨e,m,h⟩)
      · exact ⟨i,.inl rfl,h⟩
      · exact ⟨e,.inr m,h⟩
    · rintro ⟨e,(rfl|m),h⟩
      · exact .inl h
      · exact .inr ⟨e,m,h⟩

def consistent (items : List (Item K)) :=
  solve (gather items) (fun v => items.all (fits f ev v))

theorem consistent_iff (items : List (Item K)) :
    consistent f ev items = true ↔ ∃ v, ∀ e ∈ items, fits f ev v e = true := by
  unfold consistent
  rw [SharedReceipts.exact]
  · simp only [List.all_eq_true]
  · intro w ok r m
    obtain ⟨⟨n,o⟩,mem,h⟩ := (member items r).mp m
    have hit := List.all_eq_true.mp ok _ mem
    cases o <;> simp [fits,Option.any,valid_iff] at hit
    exact hit.1.1 r h
  · intro w u ok eq
    apply List.all_eq_true.mpr
    intro e mem
    obtain ⟨n,o⟩ := e
    have hit := List.all_eq_true.mp ok _ mem
    cases o with
    | none => exact hit
    | some rows =>
      have localEq : same rows u w :=
        fun r m => eq r ((member items r).mpr ⟨_,mem,m⟩)
      simp [fits,Option.any,valid_iff] at hit ⊢
      refine ⟨⟨?_,?_⟩,(total_same _ _ _ _ localEq).trans hit.2⟩
      · intro r hr
        rw [localEq r hr]
        exact hit.1.1 r hr
      · intro r hr
        rw [localEq r hr]
        exact hit.1.2 r hr

variable (qs : List (Observation P)) (ds : List Demand)

def days := dates f qs (ds.map (request f ev (fun _ => 0)))

theorem invariant (v : K → Nat) :
    days f ev qs ds = dates f qs (ds.map (request f ev v)) := by
  have aux (w : K → Nat) :
      ((ds.map (request f ev w)).bind fun q => q.cut :: TraceGrid.stamps f.series q.cut) =
        ds.bind (fun q => q.cut :: TraceGrid.stamps f.series q.cut) := by
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      change (d.cut :: TraceGrid.stamps f.series d.cut) ++ _ = _ ++ _
      exact congrArg (fun ls => (d.cut :: TraceGrid.stamps f.series d.cut) ++ ls) ih
  unfold days dates marks
  rw [aux,aux]

def confirms (xs : List (Notice K P)) :=
  (qs.all fun q => decide (inspect f xs q = .determined true)) &&
    consistent f ev (ds.map (read f ev xs))

theorem confirms_iff (xs : List (Notice K P)) :
    confirms f ev qs ds xs = true ↔
      ∃ v, ∀ b ∈ results f ev qs (ds.map (request f ev v)) xs, b = some true := by
  simp only [confirms,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,consistent_iff,
    List.mem_map,TurnoverCalendar.all_true f ev qs _ Unit,agrees]
  constructor
  · rintro ⟨ok,v,checks⟩
    refine ⟨v,ok,?_⟩
    rintro q ⟨d,m,rfl⟩
    exact (checked ..).mp ((read_iff ..).mp (checks _ ⟨d,m,rfl⟩))
  · rintro ⟨v,ok,checks⟩
    refine ⟨ok,v,?_⟩
    rintro e ⟨d,m,rfl⟩
    exact (read_iff ..).mpr ((checked ..).mpr (checks _ ⟨d,m,rfl⟩))

def search := (scenarios f.through (days f ev qs ds) (letters f.copies)).any
  (confirms f ev qs ds)

theorem exact (A : Type) :
    search f ev qs ds = true ↔
      ∃ v, TurnoverCalendar.Possible f ev qs (ds.map (request f ev v)) A := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨xs,mem,hit⟩
    obtain ⟨v,ok⟩ := (confirms_iff ..).mp hit
    rw [invariant f ev qs ds v] at mem
    exact ⟨v,xs,completion _ _ _ _ ((NoticeScenarios.exact ..).mp mem),
      (all_true f ev qs _ A xs).mp ok⟩
  · rintro ⟨v,xs,h,ok⟩
    obtain ⟨ys,mem,hit⟩ := (finite f ev qs (ds.map (request f ev v))
      (fun bs => ∀ b ∈ bs, b = some true)).mpr ⟨xs,h,(all_true f ev qs _ A xs).mpr ok⟩
    rw [← invariant] at mem
    exact ⟨ys,mem,(confirms_iff ..).mpr ⟨v,hit⟩⟩

def verified : Option Bool :=
  if f.series.base.notices ≠ f.copies.map Prod.snd then none
  else if EvidenceCopies.check (f.copies.map encode) then some (search f ev qs ds)
  else none

theorem verified_iff (A : Type) :
    verified f ev qs ds = some true ↔ Clean f ∧
      ∃ v, TurnoverCalendar.Possible f ev qs (ds.map (request f ev v)) A := by
  rw [← exact]
  unfold verified Clean
  by_cases e : f.series.base.notices = f.copies.map Prod.snd
  · cases h : EvidenceCopies.check (f.copies.map encode) <;>
      simp [e,← EvidenceCopies.check_exact,h]
  · simp [e]

theorem balance (v : K → Nat) (d : Demand) (s : ChainState K P f.series.base.claim.quantity)
    (out : Turnover) (hit : (request f ev v d).accepts s out = some true) :
    TurnoverRange.attainable f.series.base s ev f.through d.amount := by
  simp only [request,Option.some.injEq,Bool.and_eq_true,valid_iff,decide_eq_true_eq] at hit
  rw [← hit.2]
  exact local_balance _ _ v _ hit.1

end Obligations.Audit.ReceiptCalendar
