import Audit.PathSearch

namespace Obligations.Audit.GuaranteePaths
open Consistency ParagraphFields BinaryReports RegistryPaths LocalVariants
open GuaranteeResponseConsistency.Liability PaymentAllocation PaymentConsistency

inductive Topic where | guarantee | allocation | discharge
  deriving DecidableEq
inductive Field where | assessed | credited | balance | excess
  deriving DecidableEq

structure File where
  liability : Account
  opening : Nat
  paid : Nat

abbrev Ledger := Outcome Field (fun _ => Nat)
abbrev Line := Report Field (fun _ => Nat)
abbrev App := Use File Unit Field (fun _ => Nat)

def applied (d : File) := min d.paid d.opening
def payment (d : File) (n : Nat) : History := ⟨⟨d.opening,0⟩,n,.only .first⟩
def charge (d : File) (p : Nat × Nat) : Line
  | .assessed => some p.1
  | .balance => some p.2
  | .credited => some d.liability.credited
  | _ => none
def distributionLine (d : File) (x : Amounts) : Line
  | .assessed => some d.opening
  | .credited => some x.first
  | _ => none
def remaining (d : File) (x : PaymentDischargeConsistency.Account → Nat) : Line
  | .balance => some (x (.debt .first))
  | .credited => some (d.paid - x .unapplied)
  | .excess => some (x .unapplied)
  | _ => none

variable (d : File)

/-- Все применения получают данные из одного файла. Сумма, зачтённая в счёт
ответственности гаранта, сопоставляется с распределением платежа. -/
def use : Topic → App
  | .guarantee => ⟨⟨.security,21⟩,PUnit.unit,fun _ => True,
      fun a => ⟨a.history.liability,a.cut,a.knownThrough,()⟩,charge d⟩
  | .allocation => ⟨⟨.performance,14⟩,PUnit.unit,fun _ => True,
      fun a => ⟨payment a.history (applied a.history),a.cut,a.knownThrough,()⟩,distributionLine d⟩
  | .discharge => ⟨⟨.termination,1⟩,PUnit.unit,fun _ => True,
      fun a => ⟨payment a.history a.history.paid,a.cut,a.knownThrough,()⟩,remaining d⟩

variable (t : Surety.Moment)
def atDate : Assessment File Unit := ⟨d,t,t,()⟩

private theorem feasible : (payment d (applied d)).feasible := by
  exact ⟨by simp [payment,Amounts.total,applied]; exact Nat.min_le_right ..,Nat.min_le_right ..⟩

theorem valid (i : Topic) : validUse (use d i) (atDate d t) := by
  intro _
  have clock : t.before t = false := by simp [Surety.Moment.before]
  cases i
  · exact ⟨True.intro,fun x y _ _ (e : x = y) => congrArg (charge d) e⟩
  · exact ⟨⟨clock,feasible d⟩,fun x y _ _ (e : x = y) => congrArg (distributionLine d) e⟩
  · exact ⟨⟨clock,feasible d⟩,fun x y _ _ (e : x = y) => congrArg (remaining d) e⟩

def full := max d.liability.interest d.liability.sameDelayLoss + d.liability.otherLoss
def capped := min (full d) (d.liability.available.getD (full d))
def award (b : Bool) :=
  match d.liability.conduct with
  | .absenceOfIntentProved => capped d
  | .intentional | .absenceNotProvedInCourt => full d
  | .unresolved => if b then full d else capped d

def alternatives : Topic → Pair Field (fun _ => Nat)
  | .guarantee => fun b => charge d (award d b,award d b - d.liability.credited)
  | .allocation => fun _ => distributionLine d ⟨applied d,0⟩
  | .discharge => fun _ => remaining d (fun i => match i with
      | .debt .first => d.opening - applied d
      | .debt .second => 0
      | .unapplied => d.paid - applied d)

theorem guarantee (o : Ledger) :
    accepts (use d .guarantee) (atDate d t) o ↔ ∃ b, extendsReport o (alternatives d .guarantee b) := by
  let a : Assessment Account Unit := ⟨d.liability,t,t,()⟩
  have eq (n k : Nat) : Composition.Witness chargeModel a (n,k) ↔
      (∃ b, n = award d b) ∧ k = n - d.liability.credited := by
    rw [GuaranteeVariants.charge_iff]
    change ((match d.liability.conduct with
      | .absenceOfIntentProved => n = capped d
      | .intentional | .absenceNotProvedInCourt => n = full d
      | .unresolved => n = capped d ∨ n = full d) ∧ _) ↔ _
    have choices : (∃ b, n = award d b) ↔ n = award d false ∨ n = award d true := by
      constructor
      · rintro ⟨b,h⟩; cases b; exact .inl h; exact .inr h
      · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
    rw [choices]
    cases h : d.liability.conduct <;> simp [award,h,a]
  constructor
  · intro acc
    obtain ⟨⟨n,k⟩,w,ext⟩ := acc trivial
    obtain ⟨⟨b,rfl⟩,rfl⟩ := (eq n k).mp w
    exact ⟨b,ext⟩
  · rintro ⟨b,ext⟩ _
    exact ⟨_,(eq _ _).mpr ⟨⟨b,rfl⟩,rfl⟩,ext⟩

private theorem share (x : Amounts)
    (ok : Order.Allows (.only .first) ⟨d.opening,0⟩ (applied d) x) :
    x = ⟨applied d,0⟩ := by
  obtain ⟨i,j⟩ := x
  have bound : j ≤ 0 := ok.2.1
  have sum : i + j = applied d := ok.2.2.1
  rw [show j = 0 by omega,show i = applied d by omega]

theorem represents (i : Topic) : Represents (use d i) (atDate d t) (alternatives d i) := by
  intro o
  have clock : t.before t = false := by simp [Surety.Moment.before]
  cases i with
  | guarantee => exact guarantee d t o
  | allocation =>
    let a : Assessment History Unit := ⟨payment d (applied d),t,t,()⟩
    constructor
    · intro acc
      obtain ⟨x,w,ext⟩ := acc trivial
      cases share d x w.1
      exact ⟨false,ext⟩
    · rintro ⟨_,ext⟩ _
      obtain ⟨x,w⟩ := distribution_realizable a ⟨clock,feasible d⟩
      cases share d x w.1
      exact ⟨_,w,ext⟩
  | discharge =>
    let a : Assessment History Unit := ⟨payment d d.paid,t,t,()⟩
    have line (x) (w : Composition.Witness PaymentDischargeConsistency.settlement a x) (b : Bool) :
        remaining d x = alternatives d .discharge b := by
      obtain ⟨y,h,rfl⟩ := w.1
      cases share d y h
      funext k
      cases k <;> rfl
    constructor
    · intro acc
      obtain ⟨x,w,ext⟩ := acc trivial
      exact ⟨false,by rw [← line x w false]; exact ext⟩
    · rintro ⟨b,ext⟩ _
      obtain ⟨x,w⟩ := PaymentDischargeConsistency.settlement_realizable a ⟨clock,feasible d⟩
      rw [← line x w b] at ext
      exact ⟨_,w,ext⟩

def ids := [Topic.guarantee,.allocation,.discharge]
def nodes : List (Node Topic) := ids.bind fun i => [(i,false),(i,true)]
def keys := [Field.assessed,.credited,.balance,.excess]
def options (i : Topic) := [alternatives d i]
def check := PathSearch.search nodes keys (options d) ids

theorem verified : check d = true ↔ ∃ o, ∀ i, accepts (use d i) (atDate d t) o := by
  apply PathSearch.verified nodes keys (options d) (atDate d t) (use d) (fun _ => 0)
  · intro i
    exact ⟨fun o => by simpa [options] using represents d t i o,fun _ => rfl⟩
  · rintro ⟨i,b⟩; cases i <;> cases b <;> decide
  · intro k; cases k <;> decide
  · intro i; cases i <;> decide

def outcome : Ledger
  | .assessed => d.opening
  | .credited => applied d
  | .balance => d.opening - applied d
  | .excess => d.paid - applied d

theorem criterion : check d = true ↔
    d.liability.credited = applied d ∧ ∃ b, d.opening = award d b := by
  rw [verified d ⟨0,0⟩]
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨b,g⟩ := (represents d _ .guarantee o).mp (w _)
    obtain ⟨_,p⟩ := (represents d _ .allocation o).mp (w _)
    exact ⟨(g .credited _ rfl).symm.trans (p .credited _ rfl),
      b,(p .assessed _ rfl).symm.trans (g .assessed _ rfl)⟩
  · rintro ⟨credit,b,sum⟩
    have bound : applied d ≤ d.paid := Nat.min_le_left ..
    refine ⟨outcome d,fun i => (represents d _ i _).mpr ⟨b,?_⟩⟩
    intro k v h
    cases i <;> cases k <;>
      simp [alternatives,charge,distributionLine,remaining,outcome,credit,← sum] at h ⊢ <;>
      first | exact h | omega

theorem unique (o : Ledger) (w : ∀ i, accepts (use d i) (atDate d t) o) :
    o = outcome d := by
  obtain ⟨_,p⟩ := (represents d t .allocation o).mp (w _)
  obtain ⟨_,e⟩ := (represents d t .discharge o).mp (w _)
  funext k
  cases k
  · exact p .assessed _ rfl
  · exact p .credited _ rfl
  · exact e .balance _ rfl
  · exact e .excess _ rfl

def sample (opening paid credited : Nat) : File :=
  ⟨⟨100,0,0,some 60,.unresolved,credited⟩,opening,paid⟩

theorem overpaid : check (sample 60 75 60) = true ∧
    outcome (sample 60 75 60) .excess = 15 ∧ outcome (sample 60 75 60) .balance = 0 :=
  ⟨(criterion _).mpr ⟨rfl,false,rfl⟩,rfl,rfl⟩

theorem impossible : check (sample 60 75 75) = false ∧ check (sample 80 10 10) = false := by
  have failure (f : File) (h : ¬ (f.liability.credited = applied f ∧ ∃ b, f.opening = award f b)) :
      check f = false := by
    cases e : check f
    · rfl
    · exact False.elim (h ((criterion f).mp e))
  exact ⟨failure _ (fun h => absurd h.1 (by decide)),failure _ (by rintro ⟨_,b,e⟩; cases b <;> contradiction)⟩

namespace Three
open GuaranteeVariants.Example GuaranteeVariants.Example.View
deriving instance DecidableEq for GuaranteeVariants.Example.View

def lines : View → Pair Bool (fun _ => Nat)
  | both => fun b => row both (if b then (100,90) else (60,50))
  | amount => fun _ => row amount (60,50)
  | balance => fun _ => row balance (100,90)

def vertices : List (Node View) :=
  [(both,false),(both,true),(amount,false),(amount,true),(balance,false),(balance,true)]

theorem pair_rows (i : View) : Represents (uses i) a (lines i) := by
  intro o
  rw [exact_rows]
  have ext (r : Bool → Option Nat) : extendsReport o r ↔
      (∀ v, r false = some v → o false = v) ∧ (∀ v, r true = some v → o true = v) := by
    exact ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b; exact h.1; exact h.2⟩
  have choose (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
    constructor
    · rintro ⟨b,h⟩; cases b; exact .inl h; exact .inr h
    · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  rw [choose]
  cases i <;> simp [ext,agrees,lines,row] <;> omega

theorem loop : Cycle (graph lines) := by
  refine ⟨(both,false),.trans (q := (balance,true)) ?_ ?_,.trans (q := (amount,true)) ?_ ?_⟩
  · exact .edge true 50 90 rfl rfl (by decide)
  · exact .edge true 90 50 rfl rfl (by decide)
  · exact .edge false 100 60 rfl rfl (by decide)
  · exact .edge false 60 100 rfl rfl (by decide)

theorem detected : PathSearch.conflict vertices [false,true] (graph lines) = true :=
  (PathSearch.conflict_iff _ _ _ (by rintro ⟨i,b⟩; cases i <;> cases b <;> decide)
    (by intro k; cases k <;> decide)).mpr loop

end Three
end Obligations.Audit.GuaranteePaths
