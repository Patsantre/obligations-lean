import Audit.BookSolidaryCutsSnapshot
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookDemand BookDefence Consistency Composition
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k : Nat}

def numbers : (t : Nat) → List (Fin t)
  | 0 => []
  | t+1 => 0 :: (numbers t).map Fin.succ

theorem enumerated (i : Fin n) : i ∈ numbers n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (by simp [numbers]) (fun j => ?_) i
    rw [numbers]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih j,rfl⟩)

structure Question (n g : Nat) where
  cut : Nat
  hearing : Hearing n (Fin g)
  expected : Option Bool

structure Series (n g k : Nat) where
  start : Start n
  log : List (Action n)
  rows : Fin k → Question n g
  scope : Fin g → Fin n → Bool
  confirmed : Fin g → Bool
  excluded : Fin g → Bool

def current (s : Series n g k) (d : Nat) :=
  (s.log.take d).foldl update s.start
def entries (s : Series n g k) (d : Nat) := events (s.log.take d)
def participant (s : Series n g k) (a : Fin g) (i : Fin n) : Prop := s.scope a i
def remaining (face : Nat) (s : Series n g k) (d : Nat) := face - cash (entries s d)

def base (face : Nat) (s : Series n g k) (u : Question n g) :=
  let b := current s u.cut
  let f := b.initial u.hearing.defendant
  decide (0 < u.hearing.amount ∧ u.hearing.amount ≤ remaining face s u.cut) &&
    !b.blocked && f.valid && !(f.expired && f.pleaded)

def filed (s : Series n g k) (u : Question n g) (a : Fin g) :=
  s.scope a u.hearing.defendant &&
    u.hearing.filings.any (fun p => decide (p.author = u.hearing.defendant ∧ p.ground = a))

theorem filedExact (s : Series n g k) (u : Question n g) (a : Fin g) :
    filed s u a = true ↔ invoked (participant s) u.hearing a := by
  simp only [filed,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,invoked,participant]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨i,b⟩,m,rfl',e⟩
    change i = u.hearing.defendant at rfl'
    change b = a at e
    subst i b
    exact m
  intro h
  exact ⟨_,h,rfl,rfl⟩

variable (face : Nat) (s : Series n g k)

def data : Data (Fin k) (Fin g) :=
  ⟨fun i => base face s (s.rows i),fun i => filed s (s.rows i),
    fun i => decide ((s.rows i).expected = some true),
    fun i => decide ((s.rows i).expected = some false),s.confirmed,s.excluded⟩

def claim (v : Fin g → Prop) (u : Question n g) :=
  let b := current s u.cut
  survives (replay (opening n face) (entries s u.cut)) (fun j => (b.initial j).facts)
    b.blocked (participant s) v u.hearing

theorem baseExact (u : Question n g) :
    base face s u = true ↔ (PC.result face (current s u.cut) (entries s u.cut)).passes
      u.hearing.defendant u.hearing.amount := by
  simp [base,remaining,PC.result,Account.passesClaimChecks,each_debtor,Flags.facts,
    SeveralDebtors.ClaimFacts.PassesTwoChecks,and_assoc,opening,Account.start,Account.remaining,Account.received]
  cases ((current s u.cut).initial u.hearing.defendant).expired <;> simp

theorem claimExact (v : Fin g → Prop) (u : Question n g) :
    claim face s v u ↔ base face s u = true ∧ ¬ ∃ a, filed s u a = true ∧ v a := by
  simp only [baseExact,filedExact]
  rfl

def agrees (v : Fin g → Prop) :=
  (∀ a, s.confirmed a = true → v a) ∧ (∀ a, v a → ¬ s.excluded a = true) ∧
  (∀ i, (s.rows i).expected = some true → claim face s v (s.rows i)) ∧
  (∀ i, (s.rows i).expected = some false → ¬ claim face s v (s.rows i))

theorem agreesExact (v : Fin g → Prop) :
    agrees face s v ↔ fits (decode (data face s)) v := by
  simp only [agrees,fits,passes,decode,data,claimExact,decide_eq_true_eq]

def consistent := admits face s.log && decideFamily (data face s) (numbers k) (numbers g)

theorem consistentExact :
    consistent face s = true ↔ valid (opening n face) (events s.log) ∧ ∃ v, agrees face s v := by
  simp only [consistent,Bool.and_eq_true,admitsExact,decision_iff _ _ _ enumerated enumerated,agreesExact]

end Obligations.Audit.BookSolidaryCuts
