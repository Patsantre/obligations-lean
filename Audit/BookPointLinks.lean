import Audit.BookCutPartial
import Audit.BookTextJoint
namespace Obligations.Audit.BookPointLinks
open BookUnified (ledger105)
open BookBank (sent)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open BookText
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Receipt where
  id : Nat
  payer : String
  recipient : String
  debt : String
  whenPaid : Moment
  amount : Nat
  proof : Evidence

def separate : List Receipt → Prop
  | [] => True
  | r::rs => (∀ s ∈ rs, r.id ≠ s.id) ∧ separate rs

variable (l : BookBank.Ledger String) (seen : Moment)
def relevant (r : Receipt) : Bool :=
  r.payer == l.principal && r.recipient == l.beneficiary && r.debt == l.debt &&
    decide (l.day < r.whenPaid.day)

def sure (r : Receipt) : Bool :=
  relevant l r && r.whenPaid.before (sent l) && r.proof.atTime seen == some true
def possible (r : Receipt) : Bool :=
  relevant l r && !(sent l).before r.whenPaid && r.proof.atTime seen != some false

theorem nested (r : Receipt) : sure l seen r = true → possible l seen r = true := by
  unfold sure possible
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
  rintro ⟨⟨h,t⟩,e⟩
  refine ⟨⟨h,?_⟩,by rw [e]; rfl⟩
  simp [Moment.before] at *
  omega

abbrev Pick := Receipt → Bool
variable (rs : List Receipt)
def allows (f : Pick) :=
  ∀ r ∈ rs, (sure l seen r = true → f r = true) ∧ (f r = true → possible l seen r = true)

def paid (f : Pick) : List Receipt → Nat
  | [] => 0
  | r::tail => (if f r then r.amount else 0) + paid f tail

theorem payment_mono (f g : Pick) (h : ∀ r ∈ rs, f r = true → g r = true) :
    paid f rs ≤ paid g rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have p := ih (fun s a => h s (List.mem_cons_of_mem _ a))
    have a := h r (List.mem_cons_self ..)
    rw [paid,paid]
    cases x : f r <;> cases y : g r <;> simp [x,y] at a ⊢ <;> omega

theorem extremes : allows l seen rs (sure l seen) ∧ allows l seen rs (possible l seen) :=
  ⟨fun r _ => ⟨id,nested l seen r⟩,fun r _ => ⟨nested l seen r,id⟩⟩

theorem bounds (f : Pick) (h : allows l seen rs f) :
    paid (sure l seen) rs ≤ paid f rs ∧ paid f rs ≤ paid (possible l seen) rs :=
  ⟨payment_mono _ _ _ (fun r a => (h r a).1),payment_mono _ _ _ (fun r a => (h r a).2)⟩

def verdict : Option Bool :=
  if l.balance ≤ paid (sure l seen) rs then some true
  else if paid (possible l seen) rs < l.balance then some false else none

def received (f : Pick) := l.balance ≤ paid f rs

theorem settled : verdict l seen rs = some true ↔ ∀ f, allows l seen rs f → received l rs f := by
  unfold verdict received
  constructor
  · intro h f hf
    split at h
    · exact Nat.le_trans (by assumption) (bounds l seen rs f hf).1
    split at h <;> contradiction
  intro h
  exact if_pos (h _ (extremes l seen rs).1)

theorem short : verdict l seen rs = some false ↔ ∀ f, allows l seen rs f → ¬ received l rs f := by
  unfold verdict received
  constructor
  · intro h f hf
    split at h
    · contradiction
    split at h
    · have := (bounds l seen rs f hf).2
      omega
    contradiction
  intro h
  rw [if_neg (h _ (extremes l seen rs).1),if_pos (Nat.lt_of_not_ge (h _ (extremes l seen rs).2))]

theorem gap : verdict l seen rs = none ↔
    (∃ f, allows l seen rs f ∧ received l rs f) ∧ (∃ g, allows l seen rs g ∧ ¬ received l rs g) := by
  constructor
  · intro h
    unfold verdict at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact ⟨⟨_,(extremes l seen rs).2,Nat.le_of_not_lt (by assumption)⟩,
      ⟨_,(extremes l seen rs).1,by assumption⟩⟩
  rintro ⟨⟨f,h,a⟩,⟨g,u,b⟩⟩
  cases eq : verdict l seen rs with
  | none => rfl
  | some v =>
    cases v
    · exact False.elim ((short l seen rs).mp eq f h a)
    exact False.elim (b ((settled l seen rs).mp eq g u))

def instructionAt := task l.beneficiary (l.contract.id,l.contract.request) .receivedPerformance
def demand : Event String (String × String) :=
  ⟨l.beneficiary,(l.contract.id,l.contract.request),.performance,.demandSecurity⟩

def conduct (f : Pick) (c : Content (Event String (String × String))) :=
  received l rs f ∧ c = instructionAt l

def violation (f : Pick) := ¬ satisfies (conduct l rs f) (fun e => e = demand l)

theorem consistent (f : Pick) : satisfies (conduct l rs f) policy := by
  rintro _ ⟨_,rfl⟩
  exact all_six _ _ _

theorem breach_iff (f : Pick) : violation l rs f ↔ received l rs f := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    exact bad fun _ h => False.elim (no h.1)
  intro paidEnough ok
  have breach := openingDefeatsRestraint (fun e => e = demand l) (demand l) rfl
  exact breach (ok _ ⟨paidEnough,rfl⟩)

theorem temporal (later : Moment) (ord : later.before seen = false)
    (f : Pick) (ok : allows l later rs f) : allows l seen rs f := by
  intro r a
  have keep (b : Bool) : r.proof.atTime seen = some b → r.proof.atTime later = some b := by
    cases r.proof with
    | pending => simp [Evidence.atTime]
    | decided answer t =>
      simp only [Evidence.atTime]
      split
      · intro h; contradiction
      split
      · simp [Moment.before] at *
        omega
      exact id
  obtain ⟨lo,hi⟩ := ok r a
  unfold sure possible at *
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at lo hi ⊢
  exact ⟨fun h => lo ⟨h.1,keep true h.2⟩,fun h => ⟨(hi h).1,fun e => (hi h).2 (keep false e)⟩⟩

theorem stable (later : Moment) (ord : later.before seen = false) (b : Bool)
    (h : verdict l seen rs = some b) : verdict l later rs = some b := by
  cases b
  · exact (short ..).mpr fun f ok => (short ..).mp h f (temporal l seen rs later ord f ok)
  exact (settled ..).mpr fun f ok => (settled ..).mp h f (temporal l seen rs later ord f ok)

open BookFill BookReadings BookDoubt
open BookCashBankTests (snd2 check2 rates award2)
local notation "G" => guarantee String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Old" => guaranteeSource ledger105 "кандидат" snd2.review (snd2.suspension.get (by rfl))

def bankFacts (y : (G).values) :=
  (y .packet).1 = .ok (.complete (BookBank.sent ledger105) (BookBank.arrived ledger105)) ∧
  y .hold = .payAfterHold (BookBank.bankRight ledger105) ∧
  y .call = (some 400,.ok none)

theorem inFile (y : (G).values) (h : (G).solved T sarbash revised y) : bankFacts y := by
  obtain ⟨valid,k,_,w⟩ := guarantee_read ledger105 "кандидат" rates award2 snd2.review
    (snd2.suspension.get (by rfl)) T sarbash check2 rfl rfl
  have eq := Block.unique T sarbash G Old valid y _ ((preserved y).mpr h) w
  rw [eq]
  exact ⟨rfl,rfl,rfl⟩

def distinct : List Receipt → Bool
  | [] => true
  | r::tail => tail.all (fun s => r.id != s.id) && distinct tail

theorem distinct_iff : distinct rs = true ↔ separate rs := by
  induction rs with
  | nil => simp [distinct,separate]
  | cons r rs ih => simp [distinct,separate,List.all_eq_true,ih]

def review : Option (Option Bool) :=
  if distinct rs then some (verdict l seen rs) else none

theorem review_iff (v : Option Bool) :
    review l seen rs = some v ↔ separate rs ∧ verdict l seen rs = v := by
  rw [review,←distinct_iff]
  cases distinct rs <;> simp

def history (f : Pick) :=
  ∀ t, seen.before t = false → allows l t rs f

theorem history_iff (f : Pick) : history l seen rs f ↔ allows l seen rs f := by
  constructor
  · exact fun h => h seen (by simp [Moment.before])
  exact fun h t ord => temporal l t rs seen ord f h

theorem report (v : Bool) :
    (∃ f, history l seen rs f ∧ (violation l rs f ↔ v = true)) ↔
      verdict l seen rs ≠ some (!v) := by
  simp only [history_iff,breach_iff,Ne]
  cases v
  · simp only [Bool.not_false, Bool.false_eq_true, iff_false,settled]
    exact ⟨fun ⟨f,h,b⟩ ok => b (ok f h),fun no => Classical.byContradiction fun bad =>
      no fun f h => Classical.byContradiction fun a => bad ⟨f,h,a⟩⟩
  simp only [Bool.not_true,iff_true,short]
  exact ⟨fun ⟨f,h,b⟩ ok => ok f h b,fun no => Classical.byContradiction fun bad =>
    no fun f h a => bad ⟨f,h,a⟩⟩

def sample (id amount : Nat) (atDay learned : Nat) : Receipt :=
  ⟨id,ledger105.principal,ledger105.beneficiary,ledger105.debt,⟨atDay,0⟩,amount,
    .decided true ⟨learned,0⟩⟩

theorem cases105 :
    let x := sample 1 190 11 11
    let y := sample 2 100 12 16
    let s := BookBank.sent ledger105
    let t := Surety.Moment.mk 16 0
    review ledger105 s [x,y] = some none ∧
    review ledger105 t [x,y] = some (some true) ∧
    review ledger105 t [x,{y with whenPaid := s}] = some none ∧
    review ledger105 t [x,{y with payer := ledger105.contract.bank}] = some (some false) ∧
    review ledger105 t [x,{y with whenPaid := ⟨12,2⟩}] = some (some false) ∧
    review ledger105 t [x,x] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookPointLinks
