import Audit.PaymentFactReview

namespace Obligations.Audit.PaymentFactDomain
open Consistency Paragraphs PaymentDirectionConsistency PaymentFactReview
open PaymentConsistency PaymentDischargeConsistency PaymentAllocation

private def securityLevels : List Security := [.unsecured,.penaltyOnly,.securedOtherwise]
private def directions : List (Direction Side) :=
  [.absent,.late,.atPayment .first,.atPayment .second,.promptlyAfter .first,.promptlyAfter .second]
private def flags := [false,true]

/-- При заданных датах перебираются оба обеспечения, оба признака истечения
давности и все варианты назначения платежа. -/
def versions (times : List PairTiming) : List Facts :=
  times.bind fun t => securityLevels.bind fun x => securityLevels.bind fun y =>
    flags.bind fun l => flags.bind fun r => directions.map fun d =>
      ⟨t,x,y,(fun | .first => l | .second => r),d⟩

theorem versions_exact (times : List PairTiming) (f : Facts) :
    f ∈ versions times ↔ f.timing ∈ times := by
  obtain ⟨t,x,y,expired,d⟩ := f
  simp only [versions,Composition.member_bind,List.mem_map]
  constructor
  · rintro ⟨t',ht,_,_,_,_,_,_,_,_,_,_,h⟩
    cases h
    exact ht
  · intro ht
    have sec (s : Security) : s ∈ securityLevels := by cases s <;> simp [securityLevels,List.mem_cons]
    have flag (b : Bool) : b ∈ flags := by cases b <;> simp [flags,List.mem_cons]
    have dir (v : Direction Side) : v ∈ directions := by
      cases v with
      | atPayment s | promptlyAfter s => cases s <;> simp [directions,List.mem_cons]
      | late | absent => simp [directions,List.mem_cons]
    refine ⟨t,ht,x,sec x,y,sec y,expired .first,flag _,expired .second,flag _,d,dir d,?_⟩
    have same : (fun | Side.first => expired .first | .second => expired .second) = expired := by
      funext s; cases s <;> rfl
    rw [same]

private def dateRep (day other d : Nat) :=
  if d ≤ day then (if other < d then 1 else 0)
  else if day < other ∧ other < d then day + 2 else day + 1

private theorem rep_cut (day x y : Nat) : dateRep day y x ≤ day ↔ x ≤ day := by
  unfold dateRep
  split <;> split <;> omega

private theorem rep_lt (day x y : Nat) :
    dateRep day y x < dateRep day x y ↔ x < y := by
  unfold dateRep
  repeat' split
  all_goals omega

def normalize (day : Nat) (f : Facts) : Facts :=
  {f with timing := match f.timing with
    | .dated x y => .dated (dateRep day y x) (dateRep day x y)
    | .withoutDeadlines x y => .withoutDeadlines (dateRep day y x) (dateRep day x y)}

private def dates (day : Nat) := [0,1,day+1,day+2]

def representativeTimes (day : Nat) : List PairTiming :=
  (dates day).bind fun x => (dates day).bind fun y => [.dated x y,.withoutDeadlines x y]

theorem normalized_mem (day : Nat) (f : Facts) :
    normalize day f ∈ versions (representativeTimes day) := by
  rw [versions_exact]
  have member (x y : Nat) : dateRep day x y ∈ dates day := by
    unfold dateRep
    split <;> split <;> simp [dates,List.mem_cons]
  cases h : f.timing with
  | dated x y | withoutDeadlines x y =>
    apply (Composition.member_bind ..).mpr
    refine ⟨_,member y x,(Composition.member_bind ..).mpr ⟨_,member x y,?_⟩⟩
    simp [normalize,h,List.mem_cons]

private theorem default_same (day x y : Nat) (l r : Security) :
    (PairTiming.dated (dateRep day y x) (dateRep day x y)).defaultOrder l r day =
      (PairTiming.dated x y).defaultOrder l r day ∧
    (PairTiming.withoutDeadlines (dateRep day y x) (dateRep day x y)).defaultOrder l r day =
      (PairTiming.withoutDeadlines x y).defaultOrder l r day := by
  have afterRep (a b : Nat) : day < dateRep day b a ↔ day < a := by
    have := rep_cut day a b; omega
  simp [PairTiming.defaultOrder,rep_lt,rep_cut,afterRep]

theorem order_same (day : Nat) (f : Facts) : (normalize day f).order day = f.order day := by
  have afterRep (a b : Nat) : day < dateRep day b a ↔ day < a := by
    have := rep_cut day a b; omega
  cases h : f.timing with
  | dated x y =>
    simp [Facts.order,normalize,h,PairTiming.creditOrder,(default_same day x y _ _).1]
  | withoutDeadlines x y =>
    simp [Facts.order,normalize,h,PairTiming.creditOrder,afterRep,(default_same day x y _ _).2]

theorem report_same (a : Assessment History Unit) (f : Facts) :
    report a (normalize a.cut.day f) = report a f := by
  unfold report Facts.post PairTiming.credit
  change ((Facts.order _ _).bind _).map _ = ((Facts.order _ _).bind _).map _
  rw [order_same]

/-- Проверяются отдельно записанные даты без их замены представителями. -/
def accepts (a : Assessment History Unit) (times : List PairTiming) (tests : Paragraph → Observation) :=
  (versions times).any fun f => match verdict a f tests with | .ok none => true | _ => false

private theorem passes (a : Assessment History Unit) (f : Facts) (tests : Paragraph → Observation)
    (clock : a.knownThrough.before a.cut = false) :
    verdict a f tests = .ok none ↔ ∃ k s out, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      ∀ p, tests p f s out = true := by
  rw [verdict_clear]
  constructor
  · intro all
    obtain ⟨k,s,out,order,w,_⟩ := (check_exact a clock f _).mp (all ⟨.performance,14⟩)
    have run := (report_iff_witness a f clock s out).mpr ⟨k,order,w⟩
    exact ⟨k,s,out,order,w,fun p => by simpa [check,run,Except.map] using all p⟩
  · rintro ⟨k,s,out,order,w,all⟩
    exact fun p => (check_exact a clock f _).mpr ⟨k,s,out,order,w,all p⟩

theorem accepts_exact (a : Assessment History Unit) (times : List PairTiming)
    (tests : Paragraph → Observation) (clock : a.knownThrough.before a.cut = false) :
    accepts a times tests = true ↔ ∃ f : Facts, f.timing ∈ times ∧ ∃ k s out,
      f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      ∀ p, tests p f s out = true := by
  rw [accepts,List.any_eq_true]
  apply exists_congr
  intro f
  rw [versions_exact,← passes a f tests clock]
  apply and_congr_right
  intro _
  cases verdict a f tests with
  | error => simp
  | ok r => cases r <;> simp

/-- Для показаний, различающих даты лишь по сохранённым сравнениям, проверка
полна на неограниченном типе календарных дат. -/
theorem arbitrary_dates_exact (a : Assessment History Unit) (tests : Paragraph → Observation)
    (clock : a.knownThrough.before a.cut = false)
    (stable : ∀ p f s out, tests p (normalize a.cut.day f) s out = tests p f s out) :
    accepts a (representativeTimes a.cut.day) tests = true ↔
      ∃ (f : Facts), ∃ k s out, f.order a.cut.day = .ok k ∧
        Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
        ∀ p, tests p f s out = true := by
  rw [accepts_exact a _ _ clock]
  constructor
  · rintro ⟨f,_,h⟩; exact ⟨f,h⟩
  · rintro ⟨f,k,s,out,h,w,pass⟩
    exact ⟨normalize a.cut.day f,(versions_exact ..).mp (normalized_mem _ _),k,s,out,
      (order_same ..).trans h,w,fun p => (stable p f s out).trans (pass p)⟩

theorem arbitrary_dates_no_core (a : Assessment History Unit) (tests : Paragraph → Observation)
    (docs : Paragraph → Facts → Bool) (clock : a.knownThrough.before a.cut = false)
    (stable : ∀ p f s out, tests p (normalize a.cut.day f) s out = tests p f s out)
    (fixed : ∀ p f, docs p (normalize a.cut.day f) = docs p f) :
    conflict a (versions (representativeTimes a.cut.day)) id docs tests = none ↔
      ∃ f : Facts, (∀ p, docs p f = true) ∧ ((∃ e, report a f = .error e) ∨
        ∃ k s out, f.order a.cut.day = .ok k ∧
          Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
          ∀ p, tests p f s out = true) := by
  rw [no_core_exact a clock]
  constructor
  · rintro ⟨f,_,h⟩; exact ⟨f,h⟩
  · rintro ⟨f,doc,gap | ⟨k,s,out,h,w,pass⟩⟩
    · obtain ⟨e,he⟩ := gap
      exact ⟨_,normalized_mem _ f,fun p => (fixed p f).trans (doc p),
        Or.inl ⟨e,(report_same a f).trans he⟩⟩
    · exact ⟨_,normalized_mem _ f,fun p => (fixed p f).trans (doc p),
        Or.inr ⟨k,s,out,(order_same ..).trans h,w,fun p => (stable p f s out).trans (pass p)⟩⟩

private def file : Assessment History Unit :=
  ⟨⟨⟨100,90⟩,150,.only .first⟩,⟨6,0⟩,⟨6,0⟩,()⟩

private def secondBalance (n : Nat) : Paragraph → Observation
  | ⟨.termination,⟨1,_⟩⟩ => fun _ _ out => out (.debt .second) == n
  | _ => fun _ _ _ => true

#guard (versions [.dated 4 8]).length == 216
#guard accepts file [.dated 4 8] (secondBalance 40)
#guard !accepts file [.withoutDeadlines 4 8] (secondBalance 40)
#guard !accepts file [] (secondBalance 40)

example (n : Nat) : accepts file (representativeTimes file.cut.day) (secondBalance n) = true ↔
    ∃ (f : Facts), ∃ k s out, f.order file.cut.day = .ok k ∧
      Composition.Witness combined {file with history := {file.history with order := k}} (s,out) ∧
      ∀ p, secondBalance n p f s out = true := by
  apply arbitrary_dates_exact file (secondBalance n) rfl
  intro p f s out
  unfold secondBalance
  split <;> rfl

end Obligations.Audit.PaymentFactDomain
