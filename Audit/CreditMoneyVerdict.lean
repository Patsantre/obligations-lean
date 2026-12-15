import Audit.CreditMoneyComplete

namespace Obligations.Audit.CreditMoneyVerdict
open CreditMoneyCatalog CreditMoneyScan CreditMoneyComplete CreditMoneyVersions
open CreditMoneyReplay CreditMoneyTransitions CreditMoneyHistory
open CreditMoneyRegistry (Reading)
variable {P : Type} [DecidableEq P]

theorem injective (ks : List (Key P)) (x y : Version (key ks)) (e : raw x = raw y) : x = y := by
  obtain ⟨b,⟨t,vs,law,r,hr⟩⟩ := x
  obtain ⟨c,⟨u,ws,ok,s,hs⟩⟩ := y
  simp only [raw,Slice.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  have eq : r = s := by
    funext i
    exact sameKey _ _ _ _ _ ((hr i).trans (hs i).symm)
  subst s
  rfl

theorem unique (ks : List (Key P)) (xs ys : List (Version (key ks)))
    (e : xs.map raw = ys.map raw) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj e
      rw [injective ks _ _ a,ih _ b]

inductive Issue (P : Type) where
  | incomplete (fault : Fault P)
  | dates (prev current : Surety.Moment)
  | shortage (time : Surety.Moment) (key : Key P) (carried available : Nat)

def dates {I : Type} {ks : I → Key P} : Version ks → List (Version ks) → Option (Issue P)
  | _,[] => none
  | x,y::ys => if x.frame.time.before y.frame.time then dates y ys
    else some (.dates x.frame.time y.frame.time)

theorem ordered {I : Type} {ks : I → Key P} (x : Version ks) (ys : List (Version ks)) :
    dates x ys = none ↔ Ordered x ys := by
  induction ys generalizing x with
  | nil => simp [dates,Ordered]
  | cons y ys ih =>
    cases h : x.frame.time.before y.frame.time <;> simp [dates,Ordered,h,ih]

theorem dateNeeded {I : Type} {ks : I → Key P} (x : Version ks) (ys : List (Version ks))
    (s : Reading) (b : CreditMoneySeries.Balance I) (h : allowed s x b ys) : Ordered x ys := by
  induction ys generalizing x b with
  | nil => trivial
  | cons y ys ih =>
    rw [allowed] at h
    exact ⟨h.1,ih _ _ h.2.2.2⟩

def issue (ks : List (Key P)) : CreditMoneyDecision.Issue (Index ks) → Issue P
  | .dates a b => .dates a b
  | .shortage t i d n => .shortage t i.val d n

def check (ks : List (Key P)) (x : Version (key ks)) (ys : List (Version (key ks))) :
    Reading → Option (Issue P)
  | .designated => dates x ys
  | .whole => (CreditMoneyDecision.check (ids ks) x (fun _ => 0) ys).map (issue ks)

theorem pass (ks : List (Key P)) (x : Version (key ks)) (ys : List (Version (key ks)))
    (s : Reading) :
    check ks x ys s = none ↔ ∃ v, joint s x (due x.frame) ys v := by
  cases s with
  | designated =>
    rw [check,ordered]
    constructor
    · exact fun h => ⟨_,designated x ys h⟩
    rintro ⟨v,h⟩
    exact dateNeeded _ _ _ _ ((CreditMoneyTransitions.exact ..).mp h).1
  | whole =>
    rw [check,← CreditMoneyDecision.exact (ids ks) (CreditMoneyCatalog.all ks)]
    cases CreditMoneyDecision.check (ids ks) x (fun _ => 0) ys <;> simp

def validate (s : Reading) (x : Slice P) (ys : List (Slice P)) : Option (Issue P) :=
  match h : scan (x::ys) with
  | some e => some (.incomplete e)
  | none =>
    let ok := (complete _).mp h
    let ks := keys (x::ys)
    check ks (build ks x (ok x (.head _)))
      (buildAll ks ys (fun y m => ok y (.tail _ m))) s

def solution (s : Reading) (x : Slice P) (ys : List (Slice P)) :=
  ∃ a : Version (key (keys (x::ys))), ∃ (bs : List (Version (key (keys (x::ys))))) (v : List (CreditMoneySeries.Report (Index (keys (x::ys))))), raw a = x ∧ bs.map raw = ys ∧
    joint s a (due a.frame) bs v

theorem exact (s : Reading) (x : Slice P) (ys : List (Slice P)) :
    validate s x ys = none ↔ solution s x ys := by
  unfold validate
  split
  · rename_i e h
    constructor
    · intro bad; contradiction
    rintro ⟨a,bs,v,ea,eb,_⟩
    have clean := (CreditMoneyComplete.exact (x::ys)).mpr ⟨a::bs,by rw [List.map_cons,ea,eb]⟩
    rw [clean] at h
    contradiction
  rename_i h
  let ks := keys (x::ys)
  have ok := (complete _).mp h
  let a := build ks x (ok x (.head _))
  let bs := buildAll ks ys (fun y m => ok y (.tail _ m))
  have eb : bs.map raw = ys := preserves ..
  change check ks a bs s = none ↔ _
  rw [pass]
  constructor
  · rintro ⟨v,w⟩
    exact ⟨a,bs,v,rfl,eb,w⟩
  rintro ⟨c,ds,v,ec,ed,w⟩
  have e : c = a := injective ks _ _ ec
  have q : ds = bs := unique ks _ _ (ed.trans eb.symm)
  subst c ds
  exact ⟨v,w⟩

end Obligations.Audit.CreditMoneyVerdict
