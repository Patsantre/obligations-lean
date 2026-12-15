import Audit.BookSameData
namespace Obligations.Audit.BookInside
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


open ParagraphFields BookCoherence
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Inputs" => fun j xs => inputs R F ((AtD) xs) j

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

open SuretyConsistency (FilingBounds)
open BookEffective (patch extend read_patch other_patch suit_patch baseCommon)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)


abbrev Picks := ∀ q (h : missing q), q ∈ roots → (instanceAt q (s q h).src.args).Outcome

def choiceOK (o : Full V) (c : Picks s) :=
  ∀ q h root, Witness (instanceAt q (s q h).src.args).model (input (s q h) terms [] r) (c q h root) ∧
    extendsReport o ((s q h).src.report (c q h root))

def matchesPick (c : Picks s) (n : Nat) (q : Paragraph) (root : q ∈ roots) {Y : Type} (x : Y) :=
  match h : selectTag q with
  | none => HEq x (c q h root)
  | some .allocate => HEq x (shares (pair p a b))
  | some .perform => HEq x (balance (pair p a b) other)
  | some .repeatCash => HEq x (posted p a b)
  | some .suit => HEq x n

variable (o : Full V) (c : Picks s)
local notation "Pick" => matchesPick p a b other s c
local notation "Match" => fun n (j : Slot R) (x : Answer R F j) => Pick n (number R j) j.val.1.property x

theorem lifted (ok : choiceOK terms r s o c) (q : Paragraph) (h : missing q) (n : Nat) :
    let j := index R (q,())
    ∃ x : Answer R F j, Witness (localAt R F j).model ((Inputs) j []) x ∧
      extendsReport o (((W).source j).report x) ∧ (Match) n j x := by
  let goal := fun i : Item Id Party V (leader q) =>
    ∃ x, Witness (instanceAt (leader q) i.src.args).model (input i terms [] r) x ∧
      extendsReport o (i.src.report x) ∧ Pick n (leader q) (leader_root q) x
  change goal (installed p out a b other cut day amount terms s q)
  rw [lookup p out a b other cut day amount terms s q h]
  have u := ok _ (alias q h) (leader_root q)
  refine ⟨_,u.1,u.2,?_⟩
  unfold matchesPick
  split
  · exact HEq.rfl
  all_goals rename_i e; rw [show selectTag (leader q) = none from alias q h] at e; contradiction


local notation "Ready" => fun n (j : Slot R) (x : Answer R F j) =>
  Witness (localAt R F j).model ((Inputs) j []) x ∧
    extendsReport o (((W).source j).report x) ∧ (Match) n j x

theorem prepare (ok : choiceOK terms r s o c) (ord : b ≤ a) (last : matchesLast p out b)
    (n : Nat) (hn : Witness SuretyConsistency.filingModel (docket out cut day amount []) n)
    (eq : read o = record p a b other n) (j : Slot R) : ∃ x, (Ready) n j x := by
  obtain ⟨_,⟨q,⟨⟩⟩,e⟩ := j
  subst_vars
  cases h : selectTag q with
  | none => exact lifted p out a b other cut day amount terms r s o c ok q h n
  | some i =>
    rw [← selected q i h]
    obtain ⟨fa,fb,fc,fd⟩ := reports p out a b other n last
    rw [← eq] at fa fb fc fd
    have lift (i : Tag) := widened (source p out a b other cut day amount i) o
    cases i
    · exact ⟨_,(allocation _ other (clock p a b) _).mpr rfl,(lift .allocate _).mpr fa,HEq.rfl⟩
    · exact ⟨_,(closing _ other (clock p a b) _).mpr rfl,(lift .perform _).mpr fb,HEq.rfl⟩
    · exact ⟨_,(paid (pair p a b) ord _).mpr rfl,(lift .repeatCash _).mpr fc,HEq.rfl⟩
    exact ⟨n,hn,(lift .suit n).mpr fd,HEq.rfl⟩

def constant (values : ∀ j, Answer R F j) : Worlds := by
  rintro ⟨k,_⟩
  cases k with
  | inl k => exact o k
  | inr j => exact some (values j)

theorem seed (n : Nat) (ready : ∀ j, ∃ x, (Ready) n j x) :
    ∃ w : Worlds, (Here) w [] ∧ (Read) w [] = o ∧
      ∀ j, ∃ x, (Sheet) w [] (.inr j) = some x ∧ (Match) n j x := by
  let v := fun j => (ready j).choose
  refine ⟨constant p out a b other cut day amount terms s o v,?_,rfl,?_⟩
  · intro i _
    have y := (ready (index R i)).choose_spec
    exact ⟨_,rfl,y.1,y.2.1⟩
  intro j
  exact ⟨_,rfl,(ready j).choose_spec.2.2⟩


theorem unchanged (j : Slot R) (off : j ≠ U) (x : Answer R F j) (n m : Nat)
    (h : (Match) n j x) : (Match) m j x := by
  have no : selectTag (number R j) ≠ some .suit := by
    intro hit
    obtain ⟨_,⟨q,⟨⟩⟩,e⟩ := j
    subst_vars
    change selectTag (leader q) = some .suit at hit
    rw [no_extra_alias] at hit
    have same := selected q .suit hit
    subst q
    exact off rfl
  dsimp only at h ⊢
  unfold matchesPick at h ⊢
  split at h <;> first | exact h | contradiction

def base :=
  choiceOK terms r s o c ∧ ∃ n, read o = record p a b other n

def synced (f : FilingBounds → Nat) :=
  (Valid) ∧ ∃ w : Worlds, (OK) w ∧ ∀ xs,
    (Read) w xs = setSurviving o (f ((Sig) xs)) ∧
    ∀ j, ∃ x, (Sheet) w xs (.inr j) = some x ∧ (Match) (f ((Sig) xs)) j x

theorem chooseBase (ord : b ≤ a) (w : Worlds) (h : (Here) w []) :
    matchesLast p out b ∧ ∃ data answers, base p a b other terms r s data answers := by
  have real := baseCommon p out a b other cut day amount terms r s w h
  have acc := (BookColumns.joint R W ((At) []) r _).mp real
  obtain ⟨core,extra⟩ := (whole_exact p out a b other cut day amount D [] r _).mp acc
  obtain ⟨last,n,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
  have e := (fits_iff p out a b other cut day amount terms [] r s _).mp extra
  exact ⟨last,_,fun q h k => (e q h k).choose,fun q h k => (e q h k).choose_spec,n,eq⟩

theorem synchronize (ord : b ≤ a) (last : matchesLast p out b) (fixed : staticRows s)
    (start : base p a b other terms r s o c) (valid : Valid)
    (f : FilingBounds → Nat) (fit : ∀ xs, (B) xs (f ((Sig) xs))) :
    synced p out a b other cut day amount terms r s o c f := by
  let n := f ((Sig) [])
  let data := setSurviving o n
  obtain ⟨ok,k,hh⟩ := start
  have eq : read data = record p a b other n := by
    funext i
    cases i <;> first | rfl | exact congrFun hh _
  have fresh : choiceOK terms r s data c := by
    intro q h root
    refine ⟨(ok q h root).1,?_⟩
    rintro (i|i) y hy
    · cases i <;> first | exact (ok q h root).2 _ _ hy | rw [(fixed q h).2] at hy; contradiction
    exact (ok q h root).2 _ _ hy
  have prep := prepare p out a b other cut day amount terms r s data c fresh ord last n
    (BookChronology.range .. |>.mpr (fit [])) eq
  obtain ⟨w,h,readEq,chosen⟩ := seed p out a b other cut day amount terms r s data c n prep
  refine ⟨valid,_,extend p out a b other cut day amount terms r s fixed w h f fit,?_⟩
  intro xs
  constructor
  · rw [read_patch,readEq]
    funext i
    rcases i with (_|_|_|_|_|_)|_ <;> rfl
  intro j
  by_cases e : j = U
  · subst j
    exact ⟨_,suit_patch p out a b other cut day amount terms r s f w xs,HEq.rfl⟩
  obtain ⟨x,hx,pick⟩ := chosen j
  exact ⟨x,(other_patch p out a b other cut day amount terms r s f w xs j e).trans hx,
    unchanged p out a b other cut day amount terms s c j e x n _ pick⟩


def certified (f : FilingBounds → Nat) (test : Full V → Prop) :=
  (Valid) ∧ ∃ w : Worlds, (OK) w ∧ ∀ xs,
    test ((Read) w xs) ∧ (Read) w xs = setSurviving o (f ((Sig) xs)) ∧
    ∀ j, ∃ x, (Sheet) w xs (.inr j) = some x ∧ (Match) (f ((Sig) xs)) j x

theorem strengthen (f : FilingBounds → Nat) (test : Full V → Prop)
    (proof : ∀ xs o, allFit terms xs r s o → test o)
    (h : synced p out a b other cut day amount terms r s o c f) :
    certified p out a b other cut day amount terms r s o c f test := by
  obtain ⟨v,w,h,t⟩ := h
  exact ⟨v,w,h,fun xs => ⟨proof xs _
    (BookAuthorArchive.fromWorld p out a b other cut day amount terms r s w h xs),t xs⟩⟩

theorem forget (f : FilingBounds → Nat) (test : Full V → Prop)
    (h : certified p out a b other cut day amount terms r s o c f test) :
    BookAuthorArchive.unified p out a b other cut day amount terms r s
      (fun xs n => f ((Sig) xs) = n) test := by
  obtain ⟨v,w,h,t⟩ := h
  refine ⟨v,w,h,?_,fun xs => (t xs).1⟩
  rintro xs n rfl
  rw [(t xs).2.1]
  rfl

section
variable {I : Type} (days caps : I → Nat)
local notation "Link" => fun i xs => Assessment.history (docket out cut (days i) (caps i) xs)
local notation "Plan" => fun i => BookAuthorArchive.unified p out a b other cut (days i) (caps i) terms r s

theorem family (start : I) (ord : b ≤ a) (fixed : staticRows s) (f : FilingBounds → Nat)
    (test : Full V → Prop) (proof : ∀ xs o, allFit terms xs r s o → test o) :
    (∀ i, (Plan) i (fun xs n => f ((Link) i xs) = n) test) ↔
    ∃ o c, ∀ i, certified p out a b other cut (days i) (caps i) terms r s o c f test := by
  constructor
  · intro yes
    obtain ⟨_,w,h,_⟩ := yes start
    obtain ⟨last,data,picks,baseOk⟩ := chooseBase p out a b other cut (days start) (caps start)
      terms r s ord w (h _ rfl)
    refine ⟨data,picks,?_⟩
    intro i
    obtain ⟨v,y,ok,t,_⟩ := yes i
    apply strengthen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proof
    apply synchronize _ _ _ _ _ _ _ _ _ _ _ _ _ ord last fixed baseOk v
    intro xs
    have requested := t xs _ rfl
    obtain ⟨x,_,wx,fit⟩ := BookEffective.oneSlot p out a b other cut (days i) (caps i)
      terms r s y xs (ok _ rfl) (index (refsAt (location p cut (days i) D)) (paragraph Tag.suit,()))
    have eq : some (f ((Link) i xs)) = some (show Nat from x) :=
      requested.symm.trans (fit (.inl .surviving) _ rfl)
    rw [Option.some.inj eq]
    exact (BookChronology.range ..).mp wx
  rintro ⟨data,picks,h⟩ i
  exact forget p out a b other cut (days i) (caps i) terms r s data picks f test (h i)
end


theorem identical {Y Z : Type} (q k : Paragraph) (hq : q ∈ roots) (hk : k ∈ roots)
    (n m : Nat) (x : Y) (y : Z) (same : q = k)
    (amounts : selectTag q = some .suit → n = m)
    (hx : matchesPick p a b other s c n q hq x)
    (hy : matchesPick p a b other s c m k hk y) : HEq x y := by
  subst k
  unfold matchesPick at hx hy
  revert hy
  split at hx <;> intro hy <;> first | exact HEq.trans hx (HEq.symm hy) |
    (rename_i e; rw [amounts e] at hx; exact HEq.trans hx (HEq.symm hy))

theorem suit_exact {Y Z : Type} (q : Paragraph) (hq : q ∈ roots)
    (n m : Nat) (x : Y) (y : Z) (tag : selectTag q = some .suit)
    (hx : matchesPick p a b other s c n q hq x)
    (hy : matchesPick p a b other s c m q hq y) : HEq x y ↔ n = m := by
  constructor
  · intro h
    unfold matchesPick at hx hy
    revert hy
    split at hx <;> intro hy <;> first | (rename_i e; rw [tag] at e; cases e; done) |
      exact eq_of_heq (HEq.trans (HEq.symm hx) (HEq.trans h hy))
  exact fun e => identical p a b other s c q q hq hq n m x y rfl (fun _ => e) hx hy

end Obligations.Audit.BookInside
