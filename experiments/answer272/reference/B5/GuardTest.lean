import B5Dispatch

/-! Дополнительный отрицательный контроль. Ведомость, правдоподобная в другом
деле, подставляется на место вычисленного ответа. Допуск по-прежнему
определяется только по фактам исходного дела. Первая проверка подменяет один
ответ, вторая одновременно оба на одну и ту же ведомость. -/
namespace B5.GuardTest
open Obligations.Audit Obligations.Audit.Trial272 SubjectB.Dockets

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def old (p : Trial) (v : Vector) (rows : Outcomes) : Bool :=
  rows.all (fun r => (r.length == p.width) && (p.invariant (input p.key v) r))

def score (n : Nat) (p : Trial) (i : Intake) (v : Vector) (home other : Outcomes) : Record :=
  let f := flags n p v home
  let g := flags n p v other
  [bit (old p v other),bit (g.all (· == 3)),
    (status n i home other f g).id,(status n i other other g g).id]

def test (n : Nat) (p : Trial) (domain : Frame) : List Outcomes → Outcomes
  | [[k],v]::home::xs =>
    if k = n then
      let i := intake n domain v
      i.toRows ++ (home::xs).map (score n p i v home)
    else []
  | _ => []

def atKey (k : Nat) : List Outcomes → Outcomes :=
  match JointFive.Replay.compared.get? (k-1) with
  | some (_,p) => test k p (frame p)
  | none => fun _ => []

def observed (s : List Outcomes) : Outcomes :=
  match s with
  | [[k],_]::_ => atKey k s
  | _ => []

theorem together (u v : Vector) :
    (u++v).all (· == 3) = (u.all (· == 3) && v.all (· == 3)) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Bool.and_assoc]

theorem substitution (n : Nat) (i : Intake) (a b : Outcomes) (u v : Vector)
    (nonA : a.isEmpty = false) (nonB : b.isEmpty = false)
    (diff : a ≠ b) (oa : u.all (· == 3) = true) :
    status n i a b u v = (if v.all (· == 3) then .different else .invariant) := by
  have hd : (a != b) = true := by simp [diff]
  cases hv : v.all (· == 3) <;> simp [status,nonA,nonB,hd,together,oa,hv]

theorem commonMode (n : Nat) (i : Intake) (b : Outcomes) (v : Vector)
    (nonB : b.isEmpty = false) (good : v.all (· == 3) = true)
    (free : (i.notes.contains 43 || i.notes.contains 42 || i.notes.contains 31) = false) :
    status n i b b v v = .single ∨ status n i b b v v = .refused ∨ status n i b b v v = .several := by
  by_cases h : b.length > 1
  · right; right
    simp [status,nonB,together,good,free,h]
  · by_cases g : n = 140 ∧ (b.headD []).head? = some 3
    · right; left
      simp [status,nonB,together,good,free,h,g]
    · left
      simp [status,nonB,together,good,free,h,g]

end B5.GuardTest
