import Audit.BookSiteRegisterDaily
namespace Obligations.Audit.BookSiteRegister
open PlaceOfPerformance BookSite
open PerformanceCosts (Role)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Stamp := Nat × Nat × Role × Nat
def stamp (m : Move Nat) : Stamp :=
  (m.change.effectiveDay,m.change.destination,m.change.causedBy,m.extra)
def trace (v : Version) := (origin v,v.moves.map stamp)

variable (p t : Nat) (ms : List (Move Nat))
theorem quiet (ok : chain p t ms) (d : Nat) (lt : d < t) :
    daily p ms d = ⟨p,0,0,none⟩ := by
  obtain ⟨loc,zero⟩ := before p d ms t ok lt
  have sum := costs d ms
  have noneHere : event d ms = none := by
    clear loc zero sum
    induction ms generalizing p t with
    | nil => rfl
    | cons m ms ih =>
      obtain ⟨_,le,rest⟩ := ok
      rw [event,if_neg (by omega)]
      exact ih _ _ rest (by omega)
  simp [daily,loc,noneHere,show charge .debtor d ms = 0 by omega,
    show charge .creditor d ms = 0 by omega]

theorem moveDay (m : Move Nat) (ok : chain p t (m::ms)) :
    let r := daily p (m::ms) m.change.effectiveDay
    r.place = m.change.destination ∧ r.debtor + r.creditor = m.extra ∧
      r.risk = some m.change.causedBy := by
  obtain ⟨loc,amount⟩ := step p ms t m ok
  exact ⟨loc,(costs _ _).trans amount,by simp [daily,event]⟩

theorem notBefore (m : Move Nat) (ok : chain p t (m::ms)) (d : Nat)
    (someRisk : (daily p (m::ms) d).risk ≠ none) : m.change.effectiveDay ≤ d := by
  by_cases h : m.change.effectiveDay ≤ d
  · exact h
  have a := quiet p m.change.effectiveDay (m::ms) ⟨ok.1,Nat.le_refl _,ok.2.2⟩ d (by omega)
  exact False.elim (someRisk (congrArg Daily.risk a))

theorem strip (m n : Move Nat) (ns : List (Move Nat)) (a : chain p t (m::ms))
    (b : chain p t (n::ns)) (same : stamp m = stamp n)
    (eq : daily p (m::ms) = daily p (n::ns)) :
    daily m.change.destination ms = daily n.change.destination ns := by
  simp only [stamp,Prod.mk.injEq] at same
  obtain ⟨day,dest,role,amount⟩ := same
  funext d
  by_cases h : m.change.effectiveDay < d
  · have e := congrFun eq d
    have k : n.change.effectiveDay < d := by omega
    simp only [daily,Daily.mk.injEq,location,charge,event,if_pos (Nat.le_of_lt h),
      if_pos (Nat.le_of_lt k),if_neg (Nat.ne_of_lt h),if_neg (Nat.ne_of_lt k),
      day,dest,role,amount,Nat.add_left_cancel_iff] at e ⊢
    exact e
  rw [quiet _ _ _ a.2.2 d (by omega),quiet _ _ _ b.2.2 d (by omega),dest]

theorem recover (ns : List (Move Nat)) (a : chain p t ms) (b : chain p t ns)
    (eq : daily p ms = daily p ns) : ms.map stamp = ns.map stamp := by
  induction ms generalizing p t ns with
  | nil =>
    cases ns with
    | nil => rfl
    | cons n ns =>
      have u := (moveDay _ _ _ _ b).2.2
      rw [← eq] at u
      cases u
  | cons m ms ih =>
    have u := moveDay _ _ _ _ a
    cases ns with
    | nil =>
      have r := u.2.2
      rw [eq] at r
      cases r
    | cons n ns =>
      have v := moveDay _ _ _ _ b
      have left := notBefore _ _ _ _ a n.change.effectiveDay (by rw [eq,v.2.2];simp)
      have right := notBefore _ _ _ _ b m.change.effectiveDay (by rw [← eq,u.2.2];simp)
      have day := Nat.le_antisymm left right
      dsimp only at u v
      rw [eq,day] at u
      have dest := u.1.symm.trans v.1
      have s : stamp m = stamp n := by
        exact Prod.ext day (Prod.ext dest (Prod.ext (Option.some.inj (u.2.2.symm.trans v.2.2))
          (u.2.1.symm.trans v.2.1)))
      have e := strip _ _ _ _ _ _ a b s eq
      rw [dest] at e
      have ta := a.2.2
      rw [dest,day] at ta
      simp only [List.map,s,ih _ _ _ ta b.2.2 e]

theorem replay (ns : List (Move Nat)) (h : ms.map stamp = ns.map stamp) :
    daily p ms = daily p ns := by
  induction ms generalizing p ns with
  | nil => cases ns <;> simp_all
  | cons m ms ih =>
    cases ns with
    | nil => simp at h
    | cons n ns =>
      simp only [List.map,List.cons.injEq] at h
      have u := h.1
      simp only [stamp,Prod.mk.injEq] at u
      obtain ⟨day,dest,who,amt⟩ := u
      funext d
      have e := congrFun (ih n.change.destination ns h.2) d
      simp only [daily,Daily.mk.injEq] at e
      simp only [daily,Daily.mk.injEq,location,charge,event,day,dest,who,amt,e.1,e.2.1,e.2.2.1]
      split <;> simp [who,e.2.2.2]

theorem traceExact (v u : Version) (a : fits v = true) (b : fits u = true) :
    trace v = trace u ↔ record v = record u := by
  simp only [fits,Bool.and_eq_true,orderedExact] at a b
  simp only [trace,record,Prod.mk.injEq]
  apply and_congr_right
  intro h
  rw [h] at a ⊢
  exact ⟨replay _ _ _,recover _ _ _ _ a.2 b.2⟩

end Obligations.Audit.BookSiteRegister
