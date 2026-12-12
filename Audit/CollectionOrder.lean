import Audit.CollectionDocuments

namespace Obligations.Audit.CollectionDocuments
open MultipleSureties Consistency Surety

variable {I P : Type}

/-- Обе версии содержат те же фактические поступления. Для платежа
должника допускается другое сопоставление с выплатой поручителя. -/
def movement (x : Receipt I) :=
  (x.ref,if x.debtor then none else some x.payer,x.amount)

def SameMoney (xs ys : List (Receipt I)) :=
  ∀ m, m ∈ xs.map movement ↔ m ∈ ys.map movement

private theorem filtered (v : Receipt I → Nat) (rs : List (Receipt I)) (key : String) :
    byPayer Receipt.ref v rs key = total v (rs.filter (fun x => x.ref == key)) := by
  unfold byPayer
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.ref = key
    · simp [total,List.filter,e,ih]
    · simp [total,List.filter,e,ih,(beq_eq_false_iff_ne _ _).mpr e]

private theorem one (v : Receipt I → Nat) (rs : List (Receipt I))
    (len : rs.length ≤ 1) (x) (mem : x ∈ rs) : total v rs = v x := by
  cases rs with
  | nil => cases mem
  | cons a rest =>
    cases rest with
    | nil => simp at mem; subst x; simp [total]
    | cons => simp at len

variable [DecidableEq I]

private theorem dominated (xs ys rs ss : List (Receipt I))
    (l : canonical xs = some rs) (r : canonical ys = some ss) (same : SameMoney xs ys)
    (v : Receipt I → Nat) (respect : ∀ x y, movement x = movement y → v x = v y) :
    total v rs ≤ total v ss := by
  apply compare_grouped Receipt.ref
  intro key
  rw [filtered,filtered]
  cases h : rs.filter (fun x => x.ref == key) with
  | nil => exact Nat.zero_le _
  | cons x tail =>
    have mem : x ∈ rs.filter (fun x => x.ref == key) := by rw [h]; exact .head _
    have left := one v _ (no_duplicate _ _ l key) x mem
    rw [h] at left
    obtain ⟨mx,id⟩ := List.mem_filter.mp mem
    have old := ((canonical_iff ..).mp l).2.2 x
    obtain ⟨y,my,e⟩ := List.mem_map.mp ((same (movement x)).mp (List.mem_map.mpr ⟨x,old.mp mx,rfl⟩))
    have ref : y.ref = x.ref := congrArg Prod.fst e
    have inS := (((canonical_iff ..).mp r).2.2 y).mpr my
    have right := one v _ (no_duplicate _ _ r key) y (List.mem_filter.mpr ⟨inS,by rw [ref]; exact id⟩)
    rw [left,right,respect y x e]
    exact Nat.le_refl _

theorem same_payments (xs ys : List (Receipt I)) (same : SameMoney xs ys)
    (ps qs) (l : payments xs = some ps) (r : payments ys = some qs) :
    total Payment.debtor ps = total Payment.debtor qs ∧ ∀ i, offered ps i = offered qs i := by
  obtain ⟨rs,ok,ord,mem,g⟩ := payments_exact _ _ l
  obtain ⟨ss,ok',ord',mem',g'⟩ := payments_exact _ _ r
  have a := (canonical_iff xs rs).mpr ⟨ok,ord,mem⟩
  have b := (canonical_iff ys ss).mpr ⟨ok',ord',mem'⟩
  have totals (v : Receipt I → Nat) (respect : ∀ x y, movement x = movement y → v x = v y) :
      total v rs = total v ss :=
    Nat.le_antisymm (dominated _ _ _ _ a b same v respect)
      (dominated _ _ _ _ b a (fun m => (same m).symm) v respect)
  constructor
  · rw [(amounts g).1,(amounts g').1]
    apply totals
    intro x y e
    cases hx : x.debtor <;> cases hy : y.debtor <;>
      simp [movement,hx,hy] at e <;> simp [debtorCash,hx,hy,e]
  · intro i
    rw [(amounts g).2.2 i,(amounts g').2.2 i]
    unfold byPayer
    apply totals
    intro x y e
    cases hx : x.debtor <;> cases hy : y.debtor <;>
      simp [movement,hx,hy] at e <;> simp [suretyCash,hx,hy,e]

variable [DecidableEq P]

theorem residual (f : NovationSurety.File I P) (ids : Identified f) (t : Moment)
    (a b : Batch I P) (same : SameMoney a.receipts b.receipts)
    (sale) (p : Priority) (h k : NovationCollections.History I P)
    (l : prepare f t a sale = .ok h) (r : prepare f t b sale = .ok k)
    (x y : NovationCollections.Outcome I P)
    (wx : Composition.Witness (NovationCollections.model I P) ⟨h,t,t,p⟩ x)
    (wy : Composition.Witness (NovationCollections.model I P) ⟨k,t,t,p⟩ y) :
    left x.before.balance x.rows = left y.before.balance y.rows := by
  obtain ⟨_,_,docs,base,_,valid⟩ := (prepared_iff f ids t a sale h p).mp l
  obtain ⟨_,_,docs',base',_,valid'⟩ := (prepared_iff f ids t b sale k p).mp r
  have calcL := (NovationSurety.calculated f t h.file).mpr ⟨base,valid.1⟩
  have calcR := (NovationSurety.calculated f t k.file).mpr ⟨base',valid'.1⟩
  obtain ⟨d,c⟩ := same_payments _ _ same _ _ docs docs'
  exact NovationCollections.same_residual _ _ valid valid' x y wx wy
    (Except.ok.inj (calcL.symm.trans calcR)) d c

end Obligations.Audit.CollectionDocuments

namespace Obligations.Audit.CollectionDocuments.OrderExample
open MultipleSureties Consistency Surety NovationCollections.Example
open NovationSetoff.Example (day)

private def packet (i j : Nat) : Batch Bool String :=
  ⟨documents.deed.replacement.target,day 20,
    [⟨"второй",j,true,false,30⟩,⟨"должник",i,false,true,30⟩,
     ⟨"первый",i,false,false,30⟩,⟨"должник",i,false,true,30⟩]⟩

private def sale := some (NovationCollections.Sale.mk pledge 35)
private def early := (sample [⟨false,30,30⟩,⟨true,0,30⟩] .originalFirst).history
private def late := (sample [⟨true,0,30⟩,⟨false,30,30⟩] .originalFirst).history

private theorem ids : Identified documents := by
  intro i j
  cases i <;> cases j
  · exact fun _ => rfl
  · exact fun e => False.elim ((by decide : "П" ≠ "П2") e)
  · exact fun e => False.elim ((by decide : "П2" ≠ "П") e)
  · exact fun _ => rfl

example : prepare documents (day 20) (packet 1 1) sale = .error .incompatibleReceipts := by rfl

theorem two_orders :
    let a : Assessment (NovationCollections.History Bool String) Priority :=
      ⟨early,day 20,day 20,.originalFirst⟩
    let b : Assessment (NovationCollections.History Bool String) Priority :=
      ⟨late,day 20,day 20,.originalFirst⟩
    prepare documents (day 20) (packet 1 2) sale = .ok early ∧
    prepare documents (day 20) (packet 2 1) sale = .ok late ∧
    SameMoney (packet 1 2).receipts (packet 2 1).receipts ∧
    ∃ x y, Composition.Witness (NovationCollections.model Bool String) a x ∧
      Composition.Witness (NovationCollections.model Bool String) b y ∧
      left x.before.balance x.rows = left y.before.balance y.rows ∧
      x.distribution = some ⟨0,20,15,⟨0,0⟩⟩ ∧ y.distribution = some ⟨0,30,5,⟨0,0⟩⟩ := by
  intro a b
  have l : prepare documents (day 20) (packet 1 2) sale = .ok early := by rfl
  have r : prepare documents (day 20) (packet 2 1) sale = .ok late := by rfl
  have same : SameMoney (packet 1 2).receipts (packet 2 1).receipts := fun _ => Iff.rfl
  obtain ⟨x,y,wx,wy,_,shares⟩ := NovationCollections.Example.different_surplus
  exact ⟨l,r,same,x,y,wx,wy,residual _ ids _ _ _ same _ .originalFirst _ _ l r x y wx wy,shares⟩

end Obligations.Audit.CollectionDocuments.OrderExample
