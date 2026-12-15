import Audit.BookPactRegisterPeople
namespace Obligations.Audit.BookPactRegister
open BookRanks Intercreditor Consistency Composition
open BookChoiceGroups BookFill BookReadings
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "L" => ledger BookCoercion.Reading.author

def allocated (x : bundle.values) : Position := view x .priority

theorem source (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) :
    Witness IntercreditorConsistency.allocation L (allocated x) :=
  h (.inl (.inl (.inr .priority)))

theorem actual (p : Position) (h : Witness IntercreditorConsistency.allocation L p) :
    recorded L p old ∧ matchesRows 8 [old] p := by
  obtain ⟨r,e,m⟩ := lift_record _ _ h
  have left : p.stillToForward = 2 := h.2 () .forward 2 rfl
  have fields : r.opening = 11 ∧ r.paid = 6 ∧ r.promised = 5 ∧ r.sent + p.stillToForward = r.promised := e
  have fixed : r = old := by
    rcases r with ⟨o,a,b,c,_,_,_⟩
    change o = 11 ∧ a = 6 ∧ b = 5 ∧ c + p.stillToForward = b at fields
    obtain ⟨rfl,rfl,rfl,hc⟩ := fields
    have ce : c = 3 := by omega
    subst c
    rfl
  rw [fixed] at e m
  exact ⟨e,m⟩

abbrev Report := Summary × (String → Line)
def result (detail : Bool) (v : Version) : Report :=
  (totalsOf v,if detail then line v else fun _ => blank)

def report (detail : Bool) (v : Version) (p : Position) (z : Report) :=
  recorded L p old ∧ matchesRows 8 [old] p ∧
  ∃ q accounts, BookRanks.valid (pact v) q ∧
    ¬ bound (pact v) "Д" ∧ accounts "Д" = blank ∧
    (∀ who, law v q who (accounts who)) ∧
    q.claims.total + total Row.paid (book v) = 8 + total Row.opening (book v) ∧
    q.claims.senior + total Row.sent (v.extra.map Entry.row) = p.claims.senior ∧
    q.stillToForward = p.stillToForward + total pending (v.extra.map Entry.row) ∧
    q.claims.junior = p.claims.junior + total due (v.extra.map Entry.row) ∧
    z = (read q,if detail then accounts else fun _ => blank)

theorem reportExact (detail : Bool) (v : Version) (p : Position)
    (h : Witness IntercreditorConsistency.allocation L p) (z : Report) :
    report detail v p z ↔ feasible v = true ∧ z = result detail v := by
  constructor
  · rintro ⟨_,_,q,accounts,ok,_,_,each,_,_,_,_,rfl⟩
    have eq : accounts = line v := funext fun who => (lawExact v q ok who _).mp (each who)
    exact ⟨(feasibility v).mpr ⟨q,ok⟩,by rw [eq,readExact v q ok,result]⟩
  rintro ⟨pass,rfl⟩
  obtain ⟨q,ok⟩ := (feasibility v).mp pass
  obtain ⟨rec,m⟩ := actual p h
  have out : ¬ bound (pact v) "Д" := outsider _ ok.1
  refine ⟨rec,m,q,line v,ok,out,outside _ _ out,fun who => (lawExact v q ok who _).mpr rfl,
    once 8 _ _ ok.2,?_,?_,?_,by rw [readExact v q ok,result]⟩
  all_goals
    have more : matchesRows 8 (old :: v.extra.map Entry.row) q := ok.2
    simp only [matchesRows,total,List.foldr] at more m ⊢
    omega

end Obligations.Audit.BookPactRegister
