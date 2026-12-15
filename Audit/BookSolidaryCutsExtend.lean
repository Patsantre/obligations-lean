import Audit.BookSolidaryCutsSeries
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookDemand BookDefence Consistency Composition
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k : Nat}

structure Requests (n g : Nat) where
  grant : List (Question n g)
  refuse : List (Question n g)

variable (face : Nat) (s : Series n g k) (r : Requests n g)

def answers (v : Fin g → Prop) :=
  agrees face s v ∧ (∀ u ∈ r.grant, claim face s v u) ∧ (∀ u ∈ r.refuse, ¬ claim face s v u)

def largest (a : Fin g) :=
  allowed (data face s) (numbers k) a && r.grant.all (fun u => !(filed s u a))

def witness (a : Fin g) : Prop := largest face s r a = true

theorem subset (v : Fin g → Prop) (h : answers face s r v) (a : Fin g) (u : v a) :
    witness face s r a := by
  rw [witness,largest,Bool.and_eq_true,allowed_iff _ _ enumerated]
  refine ⟨upper _ _ ((agreesExact ..).mp h.1) _ u,?_⟩
  simp only [List.all_eq_true,Bool.not_eq_true']
  intro q m
  have bad := ((claimExact ..).mp (h.2.1 q m)).2
  cases e : filed s q a
  · rfl
  exact False.elim (bad ⟨a,e,u⟩)

theorem shrinks (v w : Fin g → Prop) (sub : ∀ a, v a → w a) (u : Question n g)
    (pass : claim face s w u) : claim face s v u := by
  rw [claimExact] at pass ⊢
  exact ⟨pass.1,fun ⟨a,m,h⟩ => pass.2 ⟨a,m,sub a h⟩⟩

theorem largestExact : (∃ v, answers face s r v) ↔ answers face s r (witness face s r) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨v,h⟩
  have sub := subset face s r v h
  have old := (agreesExact ..).mp h.1
  have max := maximal _ (feasible _ _ old)
  have weak (a) (p : witness face s r a) : available (decode (data face s)) a :=
    (allowed_iff _ _ enumerated a).mp (Bool.and_eq_true .. |>.mp p).1
  refine ⟨?_,?_,fun q m yes => h.2.2 q m (shrinks _ _ _ _ sub q yes)⟩
  · obtain ⟨_,out,ok,_⟩ := (agreesExact ..).mpr max
    exact ⟨fun a p => sub a (h.1.1 a p),fun a p => out a (weak a p),
      fun i p => shrinks _ _ _ _ weak _ (ok i p),
      fun i p yes => h.1.2.2.2 i p (shrinks _ _ _ _ sub _ yes)⟩
  intro q m
  rw [claimExact]
  refine ⟨((claimExact ..).mp (h.2.1 q m)).1,?_⟩
  rintro ⟨a,e,p⟩
  have u := (List.all_eq_true.mp (Bool.and_eq_true .. |>.mp p).2) q m
  simp [e] at u

def passesTest (v : Fin g → Bool) (u : Question n g) :=
  base face s u && !((numbers g).any fun a => filed s u a && v a)

theorem passesExact (v : Fin g → Bool) (u : Question n g) :
    passesTest face s v u = true ↔ claim face s (fun a => v a = true) u := by
  rw [claimExact,passesTest,Bool.and_eq_true]
  apply and_congr_right
  intro _
  rw [Bool.not_eq_true',← Bool.not_eq_true]
  simp only [List.any_eq_true,enumerated,true_and,Bool.and_eq_true]

def screen (v : Fin g → Bool) :=
  ((numbers g).all fun a => (!s.confirmed a || v a) && (!v a || !s.excluded a)) &&
  ((numbers k).all fun i =>
    let q := s.rows i
    match q.expected with
    | none => true
    | some b => passesTest face s v q == b) &&
  (r.grant.all fun q => passesTest face s v q) &&
  (r.refuse.all fun q => !passesTest face s v q)

end Obligations.Audit.BookSolidaryCuts
