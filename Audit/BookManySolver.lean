import Audit.BookManyPayments
namespace Obligations.Audit.BookManySolver
open BookAcrossPayments BookAfterCut BookManyPayments
open BookSameData (Facts Expenses)
open PaymentComponents (Debt)
open SuretyConsistency (FilingBounds)
open BookJointChoice (bind_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {I : Type} {z : Facts} {d : Debt}

structure Entry (z : Facts) (d : Debt) where
  versions : List (Version z d)
  low : Nat
  high : Nat

variable (r : Policy) (ps : List (Version z d × Nat)) (a : I → Entry z d)
def requests (i : I) : Request z d := ⟨pending (a i).versions,(a i).low,(a i).high⟩

def lowsAt (i : I) := (a i).low :: lows r ps (a i).versions
def highsAt (i : I) := (a i).high :: highs r ps (a i).versions

theorem memL (i : I) (n : Nat) :
    n ∈ lowsAt r ps a i ↔ lower r (fixed ps) (requests a) i n := by
  rw [lowsAt,List.mem_cons,memLow]
  exact Iff.rfl

theorem memU (i : I) (n : Nat) :
    n ∈ highsAt r ps a i ↔ upper r (fixed ps) (requests a) i n := by
  rw [highsAt,List.mem_cons,memHigh]
  exact Iff.rfl

def linked (i j : I) :=
  (now (a i).versions).any fun x => (now (a j).versions).any fun y => decide (below r x y)

theorem linked_iff (i j : I) : linked r a i j = true ↔ edge r (requests a) i j := by
  simp only [linked,List.any_eq_true,decide_eq_true_iff,memNow]
  constructor
  · rintro ⟨x,b,y,c,h⟩
    exact ⟨x,y,b,c,h⟩
  rintro ⟨x,y,b,c,h⟩
  exact ⟨x,b,y,c,h⟩

variable [DecidableEq I] (nodes : List I)
def table (f : I → I → Bool) : I → I → Bool :=
  let pairs := nodes.bind fun i => (nodes.filter (f i)).map (fun j => (i,j))
  fun i j => decide ((i,j) ∈ pairs)

theorem lookup (all : ∀ i, i ∈ nodes) (f : I → I → Bool) (i j : I) :
    table nodes f i j = f i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [table,decide_eq_true_iff,bind_mem,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨x,_,y,⟨_,h⟩,eq⟩
    cases eq
    exact h
  exact fun h => ⟨i,all i,j,⟨all j,h⟩,rfl⟩

def reach : List I → I → I → Bool
  | [] => table nodes fun i j => decide (i = j) || linked r a i j
  | k::ks =>
    let prev := reach ks
    table nodes fun i j => prev i j || (prev i k && prev k j)

variable (all : ∀ i, i ∈ nodes)

theorem reach_nil (h : ∀ i, i ∈ nodes) (i j : I) :
    reach r a nodes [] i j = true ↔ i = j ∨ edge r (requests a) i j := by
  rw [reach,lookup nodes h,Bool.or_eq_true,decide_eq_true_iff,linked_iff]

theorem reach_cons (h : ∀ i, i ∈ nodes) (k : I) (ks : List I) (i j : I) :
    reach r a nodes (k::ks) i j = true ↔ reach r a nodes ks i j = true ∨
    reach r a nodes ks i k = true ∧ reach r a nodes ks k j = true := by
  rw [reach,lookup nodes h,Bool.or_eq_true,Bool.and_eq_true]

theorem sound (hAll : ∀ i, i ∈ nodes) (ks : List I) (i j : I) (h : reach r a nodes ks i j = true) : Path r (requests a) i j := by
  induction ks generalizing i j with
  | nil =>
    simp only [reach_nil r a nodes hAll] at h
    rcases h with rfl|e
    · exact .here _
    exact .step (.here _) e
  | cons k ks ih =>
    rw [reach_cons r a nodes hAll] at h
    rcases h with x|⟨x,y⟩
    · exact ih _ _ x
    exact join _ _ (ih _ _ x) (ih _ _ y)

theorem via (hAll : ∀ i, i ∈ nodes) (ks : List I) (i j k : I) (hit : k ∈ ks)
    (x : reach r a nodes ks i k = true) (y : reach r a nodes ks k j = true) :
    reach r a nodes ks i j = true := by
  induction ks generalizing i j with
  | nil => cases hit
  | cons t ts ih =>
    simp only [reach_cons r a nodes hAll] at x y ⊢
    rcases List.mem_cons.mp hit with eq|mem
    · subst t
      exact .inr ⟨x.elim id And.left,y.elim id And.right⟩
    rcases x with h|⟨b,h⟩ <;> rcases y with g|⟨g,c⟩
    · exact .inl (ih _ _ mem h g)
    · exact .inr ⟨ih _ _ mem h g,c⟩
    · exact .inr ⟨b,ih _ _ mem h g⟩
    exact .inr ⟨b,c⟩

theorem complete (hAll : ∀ i, i ∈ nodes) (ks : List I) (all : ∀ i, i ∈ ks) (i j : I) (p : Path r (requests a) i j) :
    reach r a nodes ks i j = true := by
  have direct (x y : I) (h : x = y ∨ edge r (requests a) x y) : reach r a nodes ks x y = true := by
    clear all
    induction ks with
    | nil => simpa only [reach_nil r a nodes hAll]
    | cons t ts ih => exact (reach_cons r a nodes hAll _ _ _ _).mpr (.inl ih)
  induction p with
  | here => exact direct _ _ (.inl rfl)
  | step _ b ih => exact via r a nodes hAll _ _ _ _ (all _) ih (direct _ _ (.inr b))


def peak : List Nat → Nat
  | [] => 0
  | x::xs => max x (peak xs)

def floorAt (fallback : Nat) : List Nat → Nat
  | [] => fallback
  | x::xs => min x (floorAt fallback xs)

theorem peak_iff (xs : List Nat) (n : Nat) : peak xs ≤ n ↔ ∀ k ∈ xs, k ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    rw [peak]
    simp only [List.mem_cons,forall_eq_or_imp,←ih]
    omega

theorem floor_iff (b : Nat) (xs : List Nat) (n : Nat) :
    n ≤ floorAt b xs ↔ n ≤ b ∧ ∀ k ∈ xs, n ≤ k := by
  induction xs with
  | nil => simp [floorAt]
  | cons x xs ih =>
    rw [floorAt]
    constructor
    · intro k
      have h := ih.mp (by omega)
      refine ⟨h.1,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|g
      · omega
      exact h.2 _ g
    rintro ⟨k,a⟩
    have l := a x (.head _)
    have m := ih.mpr ⟨k,fun y b => a y (.tail _ b)⟩
    omega

abbrev Relation (I : Type) := I → I → Bool
def left (t : Relation I) (j : I) :=
  peak ((nodes.filter fun i => t i j).bind (lowsAt r ps a))
def right (t : Relation I) (i : I) :=
  floorAt (a i).high ((nodes.filter fun j => t i j).bind (highsAt r ps a))
def matrix := reach r a nodes nodes
local notation "A" => requests a
local notation "L" => left r ps a nodes (matrix r a nodes)
local notation "U" => right r ps a nodes (matrix r a nodes)
local notation "P" => Path r (requests a)
local notation "Low" => lower r (fixed ps) (requests a)
local notation "High" => upper r (fixed ps) (requests a)
local notation "Safe" => safe r (fixed ps) (requests a)

theorem reach_iff (h : ∀ i, i ∈ nodes) (i j : I) :
    matrix r a nodes i j = true ↔ P i j :=
  ⟨sound r a nodes h nodes i j,complete r a nodes h nodes h i j⟩

theorem left_iff (h : ∀ i, i ∈ nodes) (j : I) (n : Nat) :
    L j ≤ n ↔ ∀ i, P i j → ∀ k, Low i k → k ≤ n := by
  simp only [left,peak_iff,bind_mem,List.mem_filter,reach_iff r a nodes h,memL]
  constructor
  · exact fun b i t k u => b k ⟨i,⟨h i,t⟩,u⟩
  rintro b k ⟨i,⟨_,t⟩,u⟩
  exact b i t k u

theorem right_iff (h : ∀ i, i ∈ nodes) (i : I) (n : Nat) :
    n ≤ U i ↔ ∀ j, P i j → ∀ k, High j k → n ≤ k := by
  simp only [right,floor_iff,bind_mem,List.mem_filter,reach_iff r a nodes h,memU]
  constructor
  · exact fun b j t k u => b.2 k ⟨j,⟨h j,t⟩,u⟩
  intro b
  refine ⟨b i (.here i) _ (.inl rfl),?_⟩
  rintro k ⟨j,⟨_,t⟩,u⟩
  exact b j t k u

theorem ranges (h : ∀ i, i ∈ nodes) (i : I) (n : Nat) :
    L i ≤ n ∧ n ≤ U i ↔ allowed r (fixed ps) A i n :=
  and_congr (left_iff _ _ _ _ h _ _) (right_iff _ _ _ _ h _ _)

theorem closed (h : ∀ i, i ∈ nodes) :
    Safe ↔ ∀ i, L i ≤ U i := by
  constructor
  · intro ok i
    apply (left_iff _ _ _ _ h _ _).mpr
    intro j path k b
    exact (right_iff _ _ _ _ h _ _).mpr fun m q u c =>
      ok j m (join _ _ path q) k u b c
  intro ok i j t l u b c
  have k := (left_iff _ _ _ _ h j _).mp (ok j) i t l b
  exact (right_iff _ _ _ _ h j _).mp k j (.here j) u c

theorem endpoints (h : ∀ i, i ∈ nodes) (ok : Safe) :
    fits r (fixed ps) A L ∧ fits r (fixed ps) A U := by
  have l (i) := (left_iff r ps a nodes h i _).mp (Nat.le_refl _)
  have u (i) := (right_iff r ps a nodes h i _).mp (Nat.le_refl _)
  have b := (closed r ps a nodes h).mp ok
  refine ⟨⟨fun i => l i i (.here i),fun i k m => Nat.le_trans (b i) (u i i (.here i) k m),?_⟩,
    fun i k m => Nat.le_trans (l i i (.here i) k m) (b i),fun i => u i i (.here i),?_⟩
  · exact fun i j e => (left_iff _ _ _ _ h i _).mpr fun k t => l j k (.step t e)
  exact fun i j e => (right_iff _ _ _ _ h j _).mpr fun k t =>
    u i k (join _ _ (.step (.here i) e) t)

abbrev Band := Nat × Nat
def report : Option (List Band) :=
  let t := matrix r a nodes
  let bounds := nodes.map fun i => (left r ps a nodes t i,right r ps a nodes t i)
  if consistent r ps && bounds.all (fun b => decide (b.1 ≤ b.2)) then some bounds else none

theorem report_iff (h : ∀ i, i ∈ nodes) (bs : List Band) :
    report r ps a nodes = some bs ↔
      coherent r (priorKeys (fixed ps)) ∧ Safe ∧ bs = nodes.map (fun i => (L i,U i)) := by
  rw [closed _ _ _ _ h]
  have allOk : ((nodes.map fun i => (L i,U i)).all (fun b => decide (b.1 ≤ b.2))) = true ↔
      ∀ i, L i ≤ U i := by
    rw [List.all_eq_true]
    constructor
    · exact fun k i => of_decide_eq_true (k _ (List.mem_map.mpr ⟨i,h i,rfl⟩))
    intro k b m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true (k i)
  simp only [report,Bool.and_eq_true,previous,allOk]
  split
  · rename_i b
    rw [Bool.and_eq_true,previous,allOk] at b
    simp [b.1,b.2,eq_comm]
  rename_i no
  rw [Bool.and_eq_true,previous,allOk] at no
  exact ⟨fun b => by contradiction,fun b => False.elim (no ⟨b.1,b.2.1⟩)⟩

variable (e : Expenses) (rows : List BookShareHistory.Row) (points : List BookBeneficiary.Point)
local notation "Sol" => solves r (fixed ps) (requests a) e rows points

theorem decision105 (h : ∀ i, i ∈ nodes) (start : BookSameData.View z)
    (link : BookNetReceipts.linked d z) (bg : background e rows points) :
    (∃ bs, report r ps a nodes = some bs) ↔ ∃ f, Sol f := by
  rw [many105 _ _ _ _ _ _ start,base,and_iff_right link,and_iff_right bg]
  constructor
  · rintro ⟨bs,g⟩
    obtain ⟨c,s,_⟩ := (report_iff _ _ _ _ h bs).mp g
    exact ⟨c,s⟩
  rintro ⟨c,s⟩
  exact ⟨_,(report_iff _ _ _ _ h _).mpr ⟨c,s,rfl⟩⟩

theorem bands105 (h : ∀ i, i ∈ nodes) (start : BookSameData.View z)
    (link : BookNetReceipts.linked d z) (bg : background e rows points)
    (bs : List Band) (g : report r ps a nodes = some bs) :
    bs = nodes.map (fun i => (L i,U i)) ∧ Sol L ∧ Sol U ∧
      ∀ i n, (∃ f, Sol f ∧ f i = n) ↔ L i ≤ n ∧ n ≤ U i := by
  obtain ⟨c,s,eq⟩ := (report_iff _ _ _ _ h bs).mp g
  have b : base r (fixed ps) e rows points := ⟨link,bg,c⟩
  obtain ⟨l,u⟩ := endpoints r ps a nodes h s
  refine ⟨eq,(exact105 _ _ _ _ _ _ start _).mpr ⟨b,l⟩,
    (exact105 _ _ _ _ _ _ start _).mpr ⟨b,u⟩,?_⟩
  intro i n
  rw [BookManyPayments.interval105 _ _ _ _ _ _ start,and_iff_right b,and_iff_right s,
    ranges _ _ _ _ h]

def compatible (choices : List (I × Nat)) :=
  let t := matrix r a nodes
  consistent r ps && nodes.all (fun i => decide (left r ps a nodes t i ≤ right r ps a nodes t i)) &&
    choices.all fun b =>
      decide (left r ps a nodes t b.1 ≤ b.2 ∧ b.2 ≤ right r ps a nodes t b.1) &&
      choices.all fun c => decide (t b.1 c.1 = true → b.2 ≤ c.2)

theorem compatible105 (h : ∀ i, i ∈ nodes) (start : BookSameData.View z)
    (link : BookNetReceipts.linked d z) (bg : background e rows points)
    (choices : List (I × Nat)) :
    compatible r ps a nodes choices = true ↔
      ∃ f, Sol f ∧ respects (fun i n => (i,n) ∈ choices) f := by
  rw [extend105 _ _ _ _ _ _ start,base,and_iff_right link,and_iff_right bg,closed _ _ _ _ h]
  simp only [compatible,List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff,previous,
    ranges r ps a nodes h,reach_iff r a nodes h]
  constructor
  · rintro ⟨⟨c,s⟩,b⟩
    exact ⟨c,fun i => s i (h i),fun i n m => (b (i,n) m).1,
      fun i j n k m l => (b (i,n) m).2 (j,k) l⟩
  rintro ⟨c,s,b,k⟩
  exact ⟨⟨c,fun i _ => s i⟩,fun ⟨i,n⟩ m => ⟨b i n m,fun ⟨j,t⟩ l => k i j n t m l⟩⟩

def lookupPair (pairs : List (I × I)) (i j : I) := decide ((i,j) ∈ pairs)

def build (f : I → I → Bool) :=
  nodes.bind fun i => (nodes.filter (f i)).map (fun j => (i,j))

def cache : List I → List (I × I)
  | [] => build nodes fun i j => decide (i = j) || linked r a i j
  | k::ks =>
    let t := cache ks
    build nodes fun i j => lookupPair t i j || (lookupPair t i k && lookupPair t k j)

theorem cacheEq (ks : List I) :
    lookupPair (cache r a nodes ks) = reach r a nodes ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [cache,reach]
    dsimp only
    rw [ih]
    rfl

def cachedReport : Option (List Band) :=
  let t := lookupPair (cache r a nodes nodes)
  let bounds := nodes.map fun i => (left r ps a nodes t i,right r ps a nodes t i)
  if consistent r ps && bounds.all (fun b => decide (b.1 ≤ b.2)) then some bounds else none


theorem sameReport : cachedReport r ps a nodes = report r ps a nodes := by
  unfold cachedReport report matrix
  rw [cacheEq]

def cachedCompatible (choices : List (I × Nat)) :=
  let t := lookupPair (cache r a nodes nodes)
  consistent r ps && nodes.all (fun i => decide (left r ps a nodes t i ≤ right r ps a nodes t i)) &&
    choices.all fun b =>
      decide (left r ps a nodes t b.1 ≤ b.2 ∧ b.2 ≤ right r ps a nodes t b.1) &&
      choices.all fun c => decide (t b.1 c.1 = true → b.2 ≤ c.2)


theorem sameCompatible (choices : List (I × Nat)) :
    cachedCompatible r ps a nodes choices = compatible r ps a nodes choices := by
  unfold cachedCompatible compatible matrix
  rw [cacheEq]

end Obligations.Audit.BookManySolver
