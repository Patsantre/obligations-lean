import Audit.OwnAccount
import Audit.CapitalReview

namespace Obligations.Audit.OwnBalance
open IndependentGuarantee.Cover OwnRecords OwnAccount ReturnCapacity
open Surety (Moment)
open IndependentGuarantee (Terms)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (a : Account K P) (g : Terms K P) (cash : K) (t : Moment)
variable (es : List (Entry K P)) (rs : List (Back K))

theorem permission_bound (i : K) (n : Nat) :
    permission a g t i ≤ n ↔ ∀ c ∈ a.consents, applies g t i c = true → c.limit ≤ n := by
  let f := fun (m : Nat) (c : Consent K P) => if applies g t i c then max m c.limit else m
  have aux (cs : List (Consent K P)) (m : Nat) :
      cs.foldl f m ≤ n ↔ m ≤ n ∧ ∀ c ∈ cs, applies g t i c = true → c.limit ≤ n := by
    induction cs generalizing m with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldl,ih]
      cases h : applies g t i c <;> simp [f,h,Nat.max_le,and_assoc]
  simpa using aux a.consents 0

theorem ceiling (e : Entry K P) (n : Nat) :
    allowed a g t e ≤ n ↔ agreement a g e ≤ n ∧
      ∀ c ∈ a.consents, applies g t e.1 c = true → min c.limit e.2.receipt.amount ≤ n := by
  have q := permission_bound a g t e.1 n
  unfold allowed
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    intro c m ok
    by_cases small : permission a g t e.1 ≤ n
    · have l := q.mp small c m ok; omega
    omega
  · rintro ⟨h,all⟩
    by_cases small : e.2.receipt.amount ≤ n
    · omega
    have le : permission a g t e.1 ≤ n := q.mpr (by
      intro c m ok
      have l := all c m ok
      omega)
    omega

theorem cap (e : Entry K P) : allowed a g t e ≤ e.2.receipt.amount := by
  rw [ceiling]
  exact ⟨Share.withinPayment ..,fun _ _ _ => Nat.min_le_right ..⟩

def contribution (i : K) (x : Back K) := if x.2.payment = i then x.2.amount else 0

theorem back_sum (i : K) : back rs i = sum (contribution i) rs := by
  let f := fun (n : Nat) (x : Back K) => if x.2.payment = i then n + x.2.amount else n
  have aux (xs : List (Back K)) (n : Nat) :
      xs.foldl f n = n + sum (contribution i) xs := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl,ih,sum]
      by_cases h : x.2.payment = i <;> simp [f,contribution,h,Nat.add_assoc]
  simpa using aux rs 0

theorem unique (d : distinct (es.map Prod.fst)) (e : Entry K P) (m : e ∈ es) :
    es.lookup e.1 = some e.2 := by
  induction es with
  | nil => cases m
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    rcases List.mem_cons.mp m with rfl | m
    · simp [List.lookup]
    · have ne : e.1 ≠ k := fun h => d.1 (List.mem_map.mpr ⟨e,m,h⟩)
      simp [List.lookup,(beq_eq_false_iff_ne ..).mpr ne,ih d.2 m]

theorem allocated (v : Verified a g cash t es rs) (e : Entry K P) (m : e ∈ es) :
    (line a g t rs e).refunded = back rs e.1 := by
  cases s : skipRow g e with
  | false => simp [line,s]
  | true =>
    have eq := unique es (kept _ _ v.1).1 e m
    simp only [line,s,if_true,back_sum]
    apply Eq.symm
    apply CapitalReview.zeros
    intro x hx
    by_cases h : x.2.payment = e.1
    · obtain ⟨z,l,_,pos,payer,title⟩ := v.2.2.1 x hx
      rw [h,eq] at l
      cases l
      simp [skipRow,payer,title,Nat.ne_of_gt pos] at s
    · simp [contribution,h]

theorem all_back (v : Verified a g cash t es rs) :
    (total a g t rs es).refunded = sum (fun x => x.2.amount) rs := by
  have mapped (xs : List (Entry K P)) (sub : ∀ x ∈ xs, x ∈ es) :
      (total a g t rs xs).refunded = sum (back rs) (xs.map Prod.fst) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (line a g t rs x).refunded + (total a g t rs xs).refunded = _
      rw [allocated a g cash t es rs v x (sub _ (.head _)),ih (fun _ m => sub _ (.tail _ m))]
      rfl
  rw [mapped es (fun _ m => m)]
  have d := (kept _ _ v.1).1
  have aux (ys : List (Back K)) (sub : ∀ y ∈ ys, y ∈ rs) :
      sum (back ys) (es.map Prod.fst) = sum (fun x => x.2.amount) ys := by
    induction ys with
    | nil => exact CapitalReview.zeros _ _ (fun _ _ => rfl)
    | cons y ys ih =>
      obtain ⟨z,l,_⟩ := v.2.2.1 y (sub _ (.head _))
      have m : y.2.payment ∈ es.map Prod.fst := List.mem_map.mpr ⟨_,found _ _ _ l,rfl⟩
      have e : back (y :: ys) = fun i => contribution i y + back ys i := by
        funext i; rw [back_sum,back_sum,sum]
      rw [e,ReturnCapacity.add,CapitalReview.spike _ d _ m _ (by intro j h; simp [contribution,h]),
        ih (fun _ mem => sub _ (.tail _ mem)),sum]
      simp [contribution]
  exact aux rs (fun _ m => m)

def excess (b : LiabilityBalance) := b.refunded - b.allowed

def Bounds (b : LiabilityBalance) :=
  b.allowed ≤ b.paid ∧ b.refunded ≤ b.paid ∧ b.due ≤ b.allowed ∧ b.due + b.refunded ≤ b.paid

theorem row (e : Entry K P) (h : good g rs e) :
    let b := line a g t rs e
    Bounds b ∧ b.due = b.allowed - b.refunded := by
  have limit := cap a g t e
  cases s : skipRow g e with
  | true => simp [Bounds,line,s]
  | false =>
    have l := (h s).2
    simp [Bounds,line,s]
    omega

def surplus := sum (fun e => excess (line a g t rs e)) es

theorem balance (valid : ∀ e ∈ es, good g rs e) :
    let b := total a g t rs es
    Bounds b ∧ b.due + b.refunded = b.allowed + surplus a g t es rs ∧
    (b.due = 0 ↔ ∀ e ∈ es, (line a g t rs e).allowed ≤ (line a g t rs e).refunded) := by
  induction es with
  | nil => simp [Bounds,total,surplus,sum]
  | cons e es ih =>
    obtain ⟨le,eq,zero⟩ := ih (fun x m => valid x (.tail _ m))
    obtain ⟨cap,net⟩ := row a g t rs e (valid e (.head _))
    let l := line a g t rs e
    let b := total a g t rs es
    change Bounds (plus l b) ∧ (plus l b).due + (plus l b).refunded =
      (plus l b).allowed + (excess l + surplus a g t es rs) ∧
      ((plus l b).due = 0 ↔ _)
    simp only [Bounds,plus,excess,l,b] at le cap ⊢
    refine ⟨by omega,by omega,?_⟩
    rw [List.forall_mem_cons,← zero]
    omega

theorem net_iff (valid : ∀ e ∈ es, good g rs e) :
    let b := total a g t rs es
    b.due = b.allowed - b.refunded ↔ b.due = 0 ∨ surplus a g t es rs = 0 := by
  have eq := (balance a g t es rs valid).2.1
  dsimp only
  omega

end Obligations.Audit.OwnBalance
