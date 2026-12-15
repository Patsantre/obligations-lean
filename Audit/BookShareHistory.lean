import Audit.BookLossRange
namespace Obligations.Audit.BookShareHistory
open BookBeneficiary BookLossRange Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Row where
  loss : Nat
  paidBack : Nat
  low : Nat
  high : Nat

abbrev Schedule := Nat → Nat → Nat

def bounded (p : Nat) (x : Row) :=
  x.loss ≤ p ∧ x.paidBack ≤ p

def localOK (p : Nat) (x : Row) :=
  x.low ≤ x.loss ∧ x.low ≤ x.paidBack ∧ x.loss ≤ x.high + (p - x.paidBack)

def fitsPair (x y : Row) :=
  x.low ≤ y.high + (x.loss - y.loss) + (x.paidBack - y.paidBack)

def valid (p : Nat) (xs : List Row) :=
  (∀ x ∈ xs, bounded p x ∧ localOK p x) ∧ ∀ x ∈ xs, ∀ y ∈ xs, fitsPair x y

def floorAt (p : Nat) : List Row → Schedule
  | [], n, r => n - (p-r)
  | x::xs, n, r => max (x.low - (x.loss-n) - (x.paidBack-r)) (floorAt p xs n r)

def smooth (f : Schedule) :=
  ∀ n r m s, f n r ≤ f m s + (n-m) + (r-s)

def records (xs : List Row) (f : Schedule) :=
  ∀ x ∈ xs, x.low ≤ f x.loss x.paidBack ∧ f x.loss x.paidBack ≤ x.high

def legal (p : Nat) (f : Schedule) :=
  smooth f ∧ ∀ n ≤ p, consistent p n [] (f n)

variable (p : Nat) (xs : List Row)

theorem floor_le (n r b : Nat) :
    floorAt p xs n r ≤ b ↔ n ≤ b + (p-r) ∧
      ∀ x ∈ xs, x.low ≤ b + (x.loss-n) + (x.paidBack-r) := by
  induction xs with
  | nil => simp [floorAt]; omega
  | cons x xs ih =>
    simp only [floorAt,Nat.max_le,ih,List.forall_mem_cons]
    constructor
    · rintro ⟨a,h,b⟩
      exact ⟨h,by omega,b⟩
    · rintro ⟨a,h,b⟩
      exact ⟨by omega,a,b⟩

theorem regular : smooth (floorAt p xs) := by
  intro n r m s
  have t := (floor_le p xs m s _).mp (Nat.le_refl _)
  rw [floor_le]
  constructor
  · omega
  intro x hx
  have h := t.2 x hx
  omega

theorem schedule (v : valid p xs) : legal p (floorAt p xs) ∧ records xs (floorAt p xs) := by
  have h := regular p xs
  constructor
  · refine ⟨h,?_⟩
    intro n hn
    have a : allowed (floorAt p xs n) := by
      intro r s
      simpa using h n r n s
    have z : floorAt p xs n 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [floor_le]
      refine ⟨by omega,?_⟩
      intro x hx
      have l := (v.1 x hx).2.2.1
      omega
    have e : floorAt p xs n p = n := by
      have lo := ((floor_le p xs n p _).mp (Nat.le_refl _)).1
      have hi : floorAt p xs n p ≤ n := by
        rw [floor_le]
        refine ⟨by omega,?_⟩
        intro x hx
        have l := (v.1 x hx).2.1
        omega
      omega
    have b : extendsRows (floorAt p xs n) (anchors p n []) := by
      intro x hx
      simp [anchors] at hx
      rcases hx with rfl|rfl
      · exact z
      exact e
    exact ⟨a,b,BookBeneficiary.admissible p n [] _ a b⟩
  intro x hx
  have l := ((floor_le p xs x.loss x.paidBack _).mp (Nat.le_refl _)).2 x hx
  exact ⟨by omega,(floor_le ..).mpr ⟨(v.1 x hx).2.2.2,fun y hy => v.2 y hy x hx⟩⟩

theorem limits (f : Schedule) (h : legal p f) (n r : Nat) (hn : n ≤ p) (hr : r ≤ p) :
    f n r ≤ n ∧ f n r ≤ r ∧ n ≤ f n r + (p-r) := by
  have b := (h.2 n hn).2.1
  have z : f n 0 = 0 := b ⟨0,0⟩ (by simp [anchors])
  have e : f n p = n := b ⟨p,n⟩ (by simp [anchors])
  have t := h.1 n p n r
  have u := h.1 n r n 0
  have w := h.1 n r n p
  omega


theorem necessary (bounds : ∀ x ∈ xs, bounded p x) (f : Schedule) (h : legal p f) (e : records xs f) :
    valid p xs := by
  constructor
  · intro x hx
    have b := bounds x hx
    have w := limits p f h x.loss x.paidBack b.1 b.2
    have l := e x hx
    exact ⟨b,by unfold localOK; omega⟩
  intro x hx y hy
  have a := (e x hx).1
  have b := (e y hy).2
  have c := h.1 x.loss x.paidBack y.loss y.paidBack
  unfold fitsPair
  omega

theorem least (f : Schedule) (h : legal p f) (e : records xs f) (n r : Nat) (hn : n ≤ p) (hr : r ≤ p) :
    floorAt p xs n r ≤ f n r := by
  rw [floor_le]
  refine ⟨(limits p f h n r hn hr).2.2,?_⟩
  intro x hx
  exact Nat.le_trans (e x hx).1 (h.1 _ _ _ _)

def check (p : Nat) (xs : List Row) : Bool :=
  xs.all fun x => decide (x.loss ≤ p ∧ x.paidBack ≤ p ∧ x.low ≤ x.loss ∧
    x.low ≤ x.paidBack ∧ x.loss ≤ x.high + (p-x.paidBack)) &&
    xs.all fun y => decide (x.low ≤ y.high + (x.loss-y.loss) + (x.paidBack-y.paidBack))

theorem check_iff : check p xs = true ↔ valid p xs := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · intro a
    exact ⟨fun x hx => ⟨⟨(a x hx).1.1,(a x hx).1.2.1⟩,(a x hx).1.2.2⟩,fun x hx => (a x hx).2⟩
  intro a x hx
  exact ⟨⟨(a.1 x hx).1.1,(a.1 x hx).1.2,(a.1 x hx).2⟩,a.2 x hx⟩

def plans (f : Schedule) :=
  ∀ n, ∀ h : n ≤ 450, ∀ date, dated date n h ((n : Int) - f n 420)

theorem both (f : Schedule) (h : legal 450 f) : plans f := by
  intro n hn date
  apply (dated_iff n hn _ date).mpr
  have t := limits 450 f h n 420 hn (by decide)
  unfold BookLossRange.interval
  omega

def common (xs : List Row) (f : Schedule) :=
  legal 450 f ∧ records xs f ∧ plans f

theorem exact105 : check 450 xs = true ↔
    (∀ x ∈ xs, bounded 450 x) ∧ ∃ f, common xs f := by
  rw [check_iff]
  constructor
  · intro a
    have t := schedule 450 xs a
    exact ⟨fun x hx => (a.1 x hx).1,_,t.1,t.2,both _ t.1⟩
  rintro ⟨b,f,h,e,_⟩
  exact necessary 450 xs b f h e

theorem query105 (n r v : Nat) :
    check 450 (⟨n,r,v,v⟩::xs) = true ↔
    n ≤ 450 ∧ r ≤ 450 ∧ (∀ x ∈ xs, bounded 450 x) ∧ ∃ f, common xs f ∧ f n r = v := by
  rw [exact105]
  simp only [List.forall_mem_cons,common,records]
  constructor
  · rintro ⟨⟨⟨a,b⟩,bs⟩,f,h,⟨⟨l,u⟩,e⟩,g⟩
    exact ⟨a,b,bs,f,⟨h,e,g⟩,Nat.le_antisymm u l⟩
  rintro ⟨a,b,bs,f,⟨h,e,g⟩,eq⟩
  exact ⟨⟨⟨a,b⟩,bs⟩,f,h,⟨⟨Nat.le_of_eq eq.symm,Nat.le_of_eq eq⟩,e⟩,g⟩


abbrev Input := Assessment (List Row) Unit
abbrev Key := Nat × Nat
abbrev Band := Nat × Nat

def model : Model (List Row) Unit Row Key Band Schedule where
  admissible a := a.cut = BookBankGap.actual.cut ∧ a.knownThrough = BookBankGap.actual.known ∧
    valid 450 a.history
  possible _ f := legal 450 f ∧ plans f
  derives a x k b := x ∈ a.history ∧ k = (x.loss,x.paidBack) ∧ b = (x.low,x.high)
  satisfies f k b := b.1 ≤ f k.1 k.2 ∧ f k.1 k.2 ≤ b.2
  gap a k := ∃ f g, common a.history f ∧ common a.history g ∧ f k.1 k.2 ≠ g k.1 k.2

theorem joint105 : JointlyRealizable model := by
  intro a h
  obtain ⟨u,v⟩ := schedule 450 a.history h.2.2
  refine ⟨_,⟨u,both _ u⟩,?_⟩
  rintro x k b ⟨hx,rfl,rfl⟩
  exact v x hx

theorem compatible105 : Compatible model := joint_implies_compatible _ joint105

theorem gap105 (a : Input) (ha : model.admissible a) (n r : Nat) (hn : n ≤ 450) (hr : r ≤ 450) :
    model.gap a (n,r) ↔ ∃ v, floorAt 450 a.history n r < v ∧
      check 450 (⟨n,r,v,v⟩::a.history) = true := by
  have b : ∀ x ∈ a.history, bounded 450 x := fun x hx => (ha.2.2.1 x hx).1
  constructor
  · rintro ⟨f,g,u,w,ne⟩
    change f n r ≠ g n r at ne
    have l := least 450 a.history f u.1 u.2.1 n r hn hr
    have m := least 450 a.history g w.1 w.2.1 n r hn hr
    by_cases h : floorAt 450 a.history n r = f n r
    · exact ⟨_,show floorAt 450 a.history n r < g n r by omega,
        (query105 ..).mpr ⟨hn,hr,b,g,w,rfl⟩⟩
    exact ⟨_,show floorAt 450 a.history n r < f n r by omega,
      (query105 ..).mpr ⟨hn,hr,b,f,u,rfl⟩⟩
  rintro ⟨v,h,q⟩
  obtain ⟨_,_,_,g,w,eq⟩ := (query105 ..).mp q
  have u := schedule 450 a.history ha.2.2
  refine ⟨_,g,⟨u.1,u.2,both _ u.1⟩,w,?_⟩
  change floorAt 450 a.history n r ≠ g n r
  omega

theorem clash :
    check 450 [⟨50,420,35,35⟩] = true ∧ check 450 [⟨51,420,37,37⟩] = true ∧
    ¬ ∃ f, common [⟨50,420,35,35⟩,⟨51,420,37,37⟩] f := by
  refine ⟨rfl,rfl,?_⟩
  intro e
  have h := (exact105 _).mpr ⟨by simp [bounded],e⟩
  contradiction

theorem live : ∃ a : Input, model.admissible a ∧ model.gap a (50,420) := by
  let a : Input := ⟨[⟨50,420,35,36⟩],BookBankGap.actual.cut,BookBankGap.actual.known,()⟩
  have h : model.admissible a := ⟨rfl,rfl,(check_iff ..).mp rfl⟩
  refine ⟨a,h,(gap105 a h 50 420 (by decide) (by decide)).mpr ?_⟩
  exact ⟨36,by decide,rfl⟩


open BookAuthorArchive BookCoercion BookFill.ChargeTests
open IndependentGuarantee.BeneficiaryLiability (Finding)
open BookAnnex (Ground Cause cost)
open BookUnified (burden)
set_option maxHeartbeats 4200000

def bank (f : Schedule) := (50 : Int) - f 50 420

def entries (zs : List Point) :=
  zs.map fun z => Row.mk 50 z.reimbursed z.attributable z.attributable

theorem accepted (f : Schedule) (h : legal 450 f) (zs : List Point)
    (prev : ∀ z ∈ zs, z.reimbursed ≤ 420) (e : records (entries zs) f) :
    BookUnified.accept zs (bank f) = true := by
  apply (BookExpenseLink.accepted ..).mpr
  have l := limits 450 f h 50 420 (by decide) (by decide)
  have a := h.2 50 (by decide)
  have rows : extendsRows (f 50) (anchors 450 50 zs) := by
    intro z hz
    simp [anchors] at hz
    rcases hz with rfl|rfl|hz
    · exact a.2.1 _ (by simp [anchors])
    · exact a.2.1 _ (by simp [anchors])
    have hit : Row.mk 50 z.reimbursed z.attributable z.attributable ∈ entries zs :=
      List.mem_map.mpr ⟨z,hz,rfl⟩
    have w := e _ hit
    exact Nat.le_antisymm w.2 w.1
  refine ⟨by unfold bank; omega,⟨?_,?_⟩,prev,f 50,⟨a.1,rows,a.2.2⟩,?_⟩
  · simp [BookRecourse.explains]
  · exact Nat.le_refl 420
  change f 50 420 = (50 - (50 - (f 50 420 : Int))).toNat
  rw [show (50 : Int) - (50 - (f 50 420 : Int)) = f 50 420 by omega]
  simp

theorem integrated (f : Schedule) (h : legal 450 f) (zs : List Point)
    (prev : ∀ z ∈ zs, z.reimbursed ≤ 420) (e : records (entries zs) f)
    (date : Bool) (q : Journal → Nat → Prop) (g : Ground) (a b : Cause)
    (x y i j : Nat) (fs : List Finding)
    (eq : BookFinding.equivalent [BookFinding.report (BookAnnex.grounds g)] fs)
    (left : cost g x a = some i) (right : cost g y b = some j)
    (req : demands (record date) endDate (atDay date) (cap date) q) :
    BookDoubt.verified .author date (bank f) 0 q zs g x y a b
      ((bank f).toNat+i) (f 50 420+j) fs := by
  apply (BookDoubt.replacePlan ..).mpr
  apply (BookDoubt.archive105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq).mpr
  apply (BookAnnex.exact105 ..).mpr
  refine ⟨accepted f h zs prev e,rfl,req,i,j,left,right,rfl,?_⟩
  unfold burden bank
  rw [show (50 : Int) - (50 - (f 50 420 : Int)) = f 50 420 by omega]
  simp


def archive (xs : List Row) (zs : Bool → List Point) :=
  xs ++ (entries (zs false) ++ entries (zs true))

theorem across105 (zs : Bool → List Point) (prev : ∀ t, ∀ z ∈ zs t, z.reimbursed ≤ 420)
    (ok : check 450 (archive xs zs) = true) :
    ∃ f, common (archive xs zs) f ∧
      ∀ date q g a b x y i j fs,
        BookFinding.equivalent [BookFinding.report (BookAnnex.grounds g)] fs →
        cost g x a = some i → cost g y b = some j →
        demands (record date) endDate (atDay date) (cap date) q →
        BookDoubt.verified .author date (bank f) 0 q (zs date) g x y a b
          ((bank f).toNat+i) (f 50 420+j) fs := by
  obtain ⟨_,f,w⟩ := (exact105 _).mp ok
  refine ⟨f,w,?_⟩
  intro date
  apply integrated f w.1 (zs date) (prev date)
  intro x hx
  apply w.2.1 x
  apply List.mem_append_of_mem_right
  cases date
  · exact List.mem_append_of_mem_left _ hx
  exact List.mem_append_of_mem_right _ hx


def sample (date : Bool) : List Point :=
  if date then [⟨420,35⟩] else [⟨410,25⟩]

theorem forced :
    check 450 (archive [] sample) = true ∧
    ∀ f, common (archive [] sample) f → bank f = 15 := by
  refine ⟨rfl,?_⟩
  intro f h
  have t := h.2.1 ⟨50,420,35,35⟩ (by change _ ∈ [Row.mk 50 410 25 25,Row.mk 50 420 35 35]; exact List.Mem.tail _ (List.Mem.head _))
  change 35 ≤ f 50 420 ∧ f 50 420 ≤ 35 at t
  unfold bank
  omega

end Obligations.Audit.BookShareHistory
