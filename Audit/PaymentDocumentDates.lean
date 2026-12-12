import Audit.PaymentFactDomain

namespace Obligations.Audit.PaymentDocumentDates
open Consistency Paragraphs PaymentDirectionConsistency PaymentFactReview PaymentFactDomain
open PaymentConsistency PaymentDischargeConsistency PaymentAllocation

/-- Последняя из названных дат, уже наступивших к d. День 0 служит
нижней границей календаря. -/
private def lower (d : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => if t ≤ d then max t (lower d ts) else lower d ts

private theorem lower_le (d : Nat) (ts : List Nat) : lower d ts ≤ d := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih => simp only [lower]; split <;> omega

private theorem lower_mem (d : Nat) (ts : List Nat) : lower d ts ∈ 0 :: ts := by
  induction ts with
  | nil => exact .head _
  | cons t ts ih =>
    have keep : lower d ts ∈ 0 :: t :: ts := (List.mem_cons.mp ih).elim
      (fun h => h ▸ List.Mem.head _) (fun h => .tail _ (.tail _ h))
    simp only [lower]
    split
    · by_cases h : t ≤ lower d ts
      · rw [Nat.max_eq_right h]; exact keep
      · rw [Nat.max_eq_left (by omega)]; exact List.Mem.tail _ (.head _)
    · exact keep

private theorem lower_bound (d : Nat) (ht : t ∈ ts) (le : t ≤ d) : t ≤ lower d ts := by
  induction ts with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ht with rfl | mem
    · simp [lower,le]; omega
    · have := ih mem
      simp only [lower]; split <;> omega

private theorem lower_mono (ts : List Nat) (h : x ≤ y) : lower x ts ≤ lower y ts := by
  rcases List.mem_cons.mp (lower_mem x ts) with zero | mem
  · omega
  · exact lower_bound y mem (Nat.le_trans (lower_le ..) h)

private def rep (ts : List Nat) (other d : Nat) :=
  let l := lower d ts
  if d = l then l else if l < other ∧ other < d then l+2 else l+1

private theorem bounds (ts : List Nat) (other d : Nat) :
    lower d ts ≤ rep ts other d ∧ rep ts other d ≤ d := by
  have := lower_le d ts
  unfold rep; dsimp only; repeat' split
  all_goals omega

private theorem strict (ts : List Nat) (x y : Nat) (h : x < y) : rep ts y x < rep ts x y := by
  have := lower_mono ts (Nat.le_of_lt h)
  have := lower_le x ts
  have := lower_le y ts
  unfold rep; dsimp only
  repeat' split
  all_goals omega

private theorem before (ts : List Nat) (x y : Nat) : rep ts y x < rep ts x y ↔ x < y := by
  constructor
  · intro h
    by_cases same : x = y
    · subst y; omega
    · by_cases lt : y < x
      · have := strict ts y x lt; omega
      · omega
  · exact strict ts x y

private theorem against (ts : List Nat) (ht : t ∈ ts) (x y : Nat) :
    (rep ts y x < t ↔ x < t) ∧ (t < rep ts y x ↔ t < x) := by
  have bound := bounds ts y x
  have reach := lower_bound x ht
  constructor
  · omega
  · constructor
    · omega
    · intro lt
      have := reach (Nat.le_of_lt lt)
      unfold rep; dsimp only; repeat' split
      all_goals omega

private def pairs (ts : List Nat) :=
  let ds := (0 :: ts).bind fun t => [t,t+1,t+2]
  ds.bind fun x => ds.bind fun y => [PairTiming.dated x y,.withoutDeadlines x y]

private def normalized (ts : List Nat) (f : Facts) : Facts :=
  {f with timing := match f.timing with
    | .dated x y => .dated (rep ts y x) (rep ts x y)
    | .withoutDeadlines x y => .withoutDeadlines (rep ts y x) (rep ts x y)}

private theorem enumerated (ts : List Nat) (f : Facts) : (normalized ts f).timing ∈ pairs ts := by
  have mem (x y : Nat) : rep ts y x ∈ (0 :: ts).bind (fun t => [t,t+1,t+2]) := by
    refine (Composition.member_bind ..).mpr ⟨_,lower_mem x ts,?_⟩
    unfold rep; dsimp only; repeat' split
    all_goals simp [List.mem_cons]
  cases h : f.timing with
  | dated x y | withoutDeadlines x y =>
    apply (Composition.member_bind ..).mpr
    refine ⟨_,mem x y,(Composition.member_bind ..).mpr ⟨_,mem y x,?_⟩⟩
    simp [normalized,h,List.mem_cons]

private theorem sameOrder (ts : List Nat) (f : Facts) (hd : day ∈ ts) :
    (normalized ts f).order day = f.order day := by
  have le (x y : Nat) : rep ts y x ≤ day ↔ x ≤ day := by
    have := (against ts hd x y).2; omega
  have gt (x y : Nat) := (against ts hd x y).2
  cases h : f.timing with
  | dated x y | withoutDeadlines x y =>
    simp [Facts.order,normalized,h,PairTiming.creditOrder,PairTiming.defaultOrder,le,gt,before]

private def relation (x y : Nat) : Ordering :=
  if x < y then .lt else if y < x then .gt else .eq

/-- Доступные наблюдателю факты. Для любой указанной в документах даты
можно установить, раньше неё, в тот же день или позже приходится каждый срок. -/
structure View (documents : List Nat) where
  dated : Bool
  between : Ordering
  atDate : {t // t ∈ documents} → Ordering × Ordering
  firstSecurity : Security
  secondSecurity : Security
  expired : Side → Bool
  direction : Direction Side

def view (documents : List Nat) (f : Facts) : View documents :=
  let make := fun kind x y =>
    ⟨kind,relation x y,fun t => (relation x t.val,relation y t.val),
      f.firstSecurity,f.secondSecurity,f.expired,f.direction⟩
  match f.timing with
  | .dated x y => make true x y
  | .withoutDeadlines x y => make false x y

private theorem view_same (ds : List Nat) (day : Nat) (f : Facts) :
    view ds (normalized (day :: ds) f) = view ds f := by
  let ts := day :: ds
  have cmp (x y : Nat) : relation (rep ts y x) (rep ts x y) = relation x y := by
    simp [relation,before]
  have recorded (x y : Nat) (t : {t // t ∈ ds}) :
      relation (rep ts y x) t.val = relation x t.val := by
    obtain ⟨l,r⟩ := against ts (List.Mem.tail day t.property) x y
    simp [relation,l,r]
  cases h : f.timing with
  | dated x y | withoutDeadlines x y =>
    simp [view,normalized,h,ts] at *
    simp [cmp,recorded]

abbrev Test (documents : List Nat) := View documents → Amounts → (Account → Nat) → Bool

def search (a : Assessment History Unit) (ds : List Nat) (tests : Paragraph → Test ds) :=
  accepts a (pairs (a.cut.day :: ds)) fun p f => tests p (view ds f)

theorem search_exact (a : Assessment History Unit) (ds : List Nat) (tests : Paragraph → Test ds)
    (clock : a.knownThrough.before a.cut = false) :
    search a ds tests = true ↔ ∃ (f : Facts), ∃ k s out, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      ∀ p, tests p (view ds f) s out = true := by
  rw [search,accepts_exact a _ _ clock]
  constructor
  · rintro ⟨f,_,h⟩; exact ⟨f,h⟩
  · rintro ⟨f,k,s,out,h,w,pass⟩
    exact ⟨_,enumerated _ f,k,s,out,(sameOrder _ f (List.Mem.head ds)).trans h,w,
      fun p => by simpa only [view_same] using pass p⟩

/-- Те же представители сохраняют версию с неразрешимым расчётом, если
документальные признаки допускают её. -/
def conflictDates (a : Assessment History Unit) (ds : List Nat) (docs : Paragraph → View ds → Bool)
    (tests : Paragraph → Test ds) :=
  conflict a (versions (pairs (a.cut.day :: ds))) id (fun p f => docs p (view ds f))
    (fun p f => tests p (view ds f))

theorem no_core_exact_dates (a : Assessment History Unit) (ds : List Nat)
    (docs : Paragraph → View ds → Bool) (tests : Paragraph → Test ds)
    (clock : a.knownThrough.before a.cut = false) :
    conflictDates a ds docs tests = none ↔
      ∃ f : Facts, (∀ p, docs p (view ds f) = true) ∧ ((∃ e, report a f = .error e) ∨
        ∃ k s out, f.order a.cut.day = .ok k ∧
          Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
          ∀ p, tests p (view ds f) s out = true) := by
  rw [conflictDates,no_core_exact a clock]
  constructor
  · rintro ⟨f,_,h⟩; exact ⟨f,h⟩
  · rintro ⟨f,doc,reason⟩
    let ts := a.cut.day :: ds
    have order := sameOrder ts f (List.Mem.head ds)
    have posting : report a (normalized ts f) = report a f := by
      unfold report Facts.post PairTiming.credit
      change ((Facts.order _ _).bind _).map _ = ((Facts.order _ _).bind _).map _
      rw [order]
    refine ⟨normalized ts f,(versions_exact ..).mpr (enumerated _ _),?_,?_⟩
    · simpa only [id_eq,ts,view_same] using doc
    · rcases reason with ⟨e,he⟩ | ⟨k,s,out,h,w,pass⟩
      · exact Or.inl ⟨e,posting.trans he⟩
      · exact Or.inr ⟨k,s,out,order.trans h,w,fun p => by simp only [id_eq,ts,view_same]; exact pass p⟩

private def file : Assessment History Unit := ⟨⟨⟨100,90⟩,150,.only .first⟩,⟨6,0⟩,⟨6,0⟩,()⟩

/-- Первая дата прямо указана, вторая известна только как более поздняя. -/
private def testimony : Paragraph → Test [40000]
  | ⟨.performance,⟨14,_⟩⟩ => fun v _ _ =>
    v.dated && v.atDate ⟨40000,.head _⟩ == (.eq,.gt)
  | ⟨.termination,⟨1,_⟩⟩ => fun _ _ out => out .unapplied == 50
  | _ => fun _ _ _ => true

#guard search file [40000] testimony
#guard rep [6,40000] 80002 80001 == 40001 && rep [6,40000] 80001 80002 == 40002
#guard rep [0,1,1] 8 1 == 1 && rep [0,1,1] 1 0 == 0

end Obligations.Audit.PaymentDocumentDates
