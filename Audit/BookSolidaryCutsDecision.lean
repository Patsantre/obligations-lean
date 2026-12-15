import Audit.BookSolidaryCutsExtend
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookDemand BookDefence Consistency Composition
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k : Nat}

variable (face : Nat) (s : Series n g k) (r : Requests n g)

theorem screenExact (v : Fin g → Bool) :
    screen face s r v = true ↔ answers face s r (fun a => v a = true) := by
  have rule (c b e : Bool) :
      ((!c || b) && (!b || !e)) = true ↔
        (c = true → b = true) ∧ (b = true → ¬ e = true) := by
    cases c <;> cases b <;> cases e <;> decide
  have row (z : Option Bool) (b : Bool) :
      (match z with | none => true | some u => b == u) = true ↔
        (z = some true → b = true) ∧ (z = some false → ¬ b = true) := by
    cases z with
    | none => simp
    | some u => cases u <;> cases b <;> decide
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  unfold screen
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  simp only [List.all_eq_true,enumerated,true_implies,rule,row,neg,passesExact,
    forall_and,answers,agrees,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,h⟩
    exact ⟨fun i p => (passesExact ..).mp (((row _ _).mp (u i)).1 p),
      fun i p e => ((row _ _).mp (u i)).2 p ((passesExact ..).mpr e),h⟩
  rintro ⟨yes,no,h⟩
  exact ⟨fun i => (row _ _).mpr ⟨fun p => (passesExact ..).mpr (yes i p),
    fun p e => no i p ((passesExact ..).mp e)⟩,h⟩

def decideRows := admits face s.log && screen face s r (largest face s r)

theorem decideExact :
    decideRows face s r = true ↔
    valid (opening n face) (events s.log) ∧ ∃ v, answers face s r v := by
  rw [decideRows,Bool.and_eq_true,admitsExact,screenExact,largestExact]
  rfl

def certified (law : Grounds) :=
  ∀ d, let b := current s d
    let es := entries s d
    Witness PluralConsistency.solidary (PC.assess face law b es) (PC.result face b es) ∧
    valid (opening n face) es ∧
    (PC.result face b es).balance + cash es = face ∧
    ∀ j others q, valid (opening n face) (es ++ sendTo (j :: others) q) ↔
      0 < q ∧ q ≤ (PC.result face b es).balance

theorem certifiedExact (law : Grounds) (ok : law.regime = .solidary) :
    certified face s law ↔ valid (opening n face) (events s.log) := by
  constructor
  · intro h
    have e := (h s.log.length).2.1
    simpa [entries] using e
  intro h d
  have good := (admitsExact ..).mpr h
  have v := validPart face s.log good d
  have cap : cash (entries s d) ≤ face :=
    Nat.le_trans (cash_bound _) ((exact_threshold ..).mp v).2
  exact ⟨(PC.unique _ _ _ _ ok _).mpr rfl,v,Nat.sub_add_cancel cap,groupExact face s.log good d⟩

theorem isolated (law : Grounds) (d : Nat) (i j : Fin n) (ne : j ≠ i)
    (e : SeveralDebtors.PersonalEvent) (q : Nat) :
    (PC.result face (update (current s d) (.personal i e)) (entries s d)).passes j q ↔
    (PC.result face (current s d) (entries s d)).passes j q :=
  PC.personal face (current s d) (entries s d) law i j ne e q

end Obligations.Audit.BookSolidaryCuts
