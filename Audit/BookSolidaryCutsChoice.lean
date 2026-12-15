import Audit.BookSolidaryCutsDecision
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookDemand BookDefence Consistency Composition
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k : Nat}

def credited : List (ExternalEvent n) → Fin n → Nat
  | [] => fun _ => 0
  | .satisfied j q :: es => fun i => BookMatrix.single j q i + credited es i
  | _ :: es => credited es

theorem byDebtor (es : List (ExternalEvent n)) : sumMembers n (credited es) = cash es := by
  induction es with
  | nil => simp [credited,sumConstant,cash]
  | cons e es ih =>
    cases e <;> simp only [credited,cash,BookMatrix.plus,BookMatrix.point,ih]

def matchesPaid (s : Series n g k) (w : BookSharedMatrix.Entry n 1) :=
  ∀ j, w.paid j 0 = credited (events s.log) j

def counted (s : Series n g k) (w : BookSharedMatrix.Entry n 1) :=
  BookSharedMatrix.every n fun j => decide (w.paid j 0 = credited (events s.log) j)

theorem countedExact (s : Series n g k) (w : BookSharedMatrix.Entry n 1) :
    counted s w = true ↔ matchesPaid s w := by
  simp only [counted,BookSharedMatrix.everyExact,decide_eq_true_eq,matchesPaid]

theorem paidTotal (face : Nat) (s : Series n g k) (w : BookSharedMatrix.Entry n 1)
    (ok : admits face s.log = true) (same : matchesPaid s w) :
    sumMembers n (fun j => w.paid j 0) + remaining face s s.log.length = face := by
  have le : cash (events s.log) ≤ face :=
    Nat.le_trans (cash_bound _) ((exact_threshold ..).mp ((admitsExact ..).mp ok)).2
  have eq : (fun j => w.paid j 0) = credited (events s.log) := funext same
  rw [eq,byDebtor]
  simpa [remaining,entries] using Nat.add_sub_of_le le

def noneAsked (n g : Nat) : Requests n g := ⟨[],[]⟩

variable (face : Nat) (s : Series n g k) (u : Question n g)

def addQuery (b : Bool) : Requests n g := if b then ⟨[u],[]⟩ else ⟨[],[u]⟩

def possible (b : Bool) := decideRows face s (addQuery u b)

theorem possibleExact (b : Bool) :
    possible face s u b = true ↔ valid (opening n face) (events s.log) ∧
      ∃ v, agrees face s v ∧ (claim face s v u ↔ b = true) := by
  rw [possible,decideExact]
  cases b <;> simp [answers,addQuery]

theorem gap :
    (possible face s u true && possible face s u false) = true ↔
    valid (opening n face) (events s.log) ∧
      ∃ v w, agrees face s v ∧ agrees face s w ∧ claim face s v u ∧ ¬ claim face s w u := by
  simp only [Bool.and_eq_true,possibleExact,iff_true,iff_false,Bool.false_eq_true]
  constructor
  · rintro ⟨⟨ok,v,a,p⟩,_,w,b,q⟩
    exact ⟨ok,v,w,a,b,p,q⟩
  rintro ⟨ok,v,w,a,b,p,q⟩
  exact ⟨⟨ok,v,a,p⟩,ok,w,b,q⟩

theorem forced (ok : consistent face s = true) :
    (∀ v, agrees face s v → claim face s v u) ↔
      passesTest face s (largest face s (noneAsked n g)) u = true := by
  rw [passesExact]
  have a := ((consistentExact ..).mp ok).2
  have p : answers face s (noneAsked n g) (witness face s (noneAsked n g)) :=
    (largestExact ..).mp (by simpa [answers,noneAsked] using a)
  refine ⟨fun h => h _ p.1,?_⟩
  intro h v e
  exact shrinks face s v _ (subset face s (noneAsked n g) v
    (by simp [answers,noneAsked,e])) u h

end Obligations.Audit.BookSolidaryCuts
