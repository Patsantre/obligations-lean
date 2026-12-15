import Audit.BookOrderMixedInterKeys
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Bridge
open BatchPayments (Debt)
variable (ks : Keys P) (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)

def encodeAll {X : Type} (f : X → Option Chain.Entry) : List X → Option (List Chain.Entry)
  | [] => some []
  | x :: tail => do
    let e ← f x
    let es ← encodeAll f tail
    return e :: es

theorem encode_exact {X : Type} (f : X → Option Chain.Entry) (ys : List X) (es : List Chain.Entry)
    (ok : encodeAll f ys = some es) :
    (∀ x ∈ ys, ∃ e ∈ es, f x = some e) ∧ (∀ e ∈ es, ∃ x ∈ ys, f x = some e) := by
  induction ys generalizing es with
  | nil => simp [encodeAll] at ok; subst es; simp
  | cons x ys ih =>
    cases a : f x with
    | none => simp [encodeAll,a] at ok
    | some e =>
      cases c : encodeAll f ys with
      | none => simp [encodeAll,a,c] at ok
      | some zs =>
        simp [encodeAll,a,c] at ok
        subst es
        obtain ⟨l,r⟩ := ih zs c
        constructor
        · intro y m
          rcases List.mem_cons.mp m with rfl|k
          · exact ⟨e,.head _,a⟩
          obtain ⟨z,t,h⟩ := l _ k
          exact ⟨z,.tail _ t,h⟩
        intro z m
        rcases List.mem_cons.mp m with rfl|k
        · exact ⟨x,.head _,a⟩
        obtain ⟨y,t,h⟩ := r _ k
        exact ⟨y,.tail _ t,h⟩

def readyStages (ys : Stages P) :=
  ys.all fun s => (ys.filter (fun v => v.notice.id == s.notice.id)).length == 1

structure Extract (P : Type) where
  start : Chain.State
  stages : Stages P
  payments : List Chain.Entry
  offsets : List Chain.Entry
def entries (x : Extract P) := x.payments ++ x.offsets

def extract : Option (Extract P) := do
  if ¬ valid ks then none else
    let initial ← balances ks (base b ns seen) seen 0 0
    let ys ← (noticeStages b ns seen).toOption
    if !readyStages ys then none else
      let ps ← encodeAll (money ks) xs
      let zs ← encodeAll (writeOff ks initial.counter) ys
      return ⟨initial,ys,ps,zs⟩

def Source (x : Extract P) :=
  valid ks ∧ balances ks (base b ns seen) seen 0 0 = some x.start ∧
  noticeStages b ns seen = .ok x.stages ∧ readyStages x.stages = true ∧
  encodeAll (money ks) xs = some x.payments ∧
  encodeAll (writeOff ks x.start.counter) x.stages = some x.offsets

theorem extract_exact (x : Extract P) :
    extract ks ns seen b xs = some x ↔ Source ks ns seen b xs x := by
  constructor
  · intro h
    by_cases v : valid ks
    · cases u : balances ks (base b ns seen) seen 0 0 with
      | none => simp [extract,u,v] at h
      | some s =>
        cases g : noticeStages b ns seen with
        | error => simp [extract,u,v,g,Except.toOption] at h
        | ok ys =>
          cases d : readyStages ys with
          | false => simp [extract,u,v,g,d,Except.toOption] at h
          | true =>
            cases p : encodeAll (money ks) xs with
            | none => simp [extract,u,v,g,d,p,Except.toOption] at h
            | some ps =>
              cases q : encodeAll (writeOff ks s.counter) ys with
              | none => simp [extract,u,v,g,d,p,q,Except.toOption] at h
              | some zs =>
                simp [extract,u,v,g,d,p,q,Except.toOption] at h
                subst x
                exact ⟨v,u,g,d,p,q⟩
    simp [extract,v] at h
  rintro ⟨v,u,g,d,p,q⟩
  simp [extract,u,v,g,d,p,q,Except.toOption]

end Bridge
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
