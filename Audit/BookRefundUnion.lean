import Audit.BookRefundLedger
namespace Obligations.Audit.BookRefund
open BookUndue BookApportion
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem separated (xs ys : List String) : distinct (xs ++ ys) ↔
    distinct xs ∧ distinct ys ∧ ∀ x ∈ xs, x ∉ ys := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    change distinct (x :: (xs ++ ys)) ↔ _
    simp only [distinct,ChoiceLossBook.mem_append,ih,List.mem_cons]
    constructor
    · rintro ⟨h,a,b,c⟩
      refine ⟨⟨fun m => h (.inl m),a⟩,b,?_⟩
      rintro i (rfl|m)
      · exact fun m => h (.inr m)
      exact c i m
    rintro ⟨⟨h,a⟩,b,c⟩
    exact ⟨fun m => m.elim h (c x (.inl rfl)),a,b,fun i m => c i (.inr m)⟩

theorem together (xs ys : List Row) (key : String) :
    usage (xs ++ ys) key = usage xs key + usage ys key := by
  induction xs with
  | nil => simp [usage]
  | cons x xs ih =>
    change usage (x :: (xs ++ ys)) key = _
    simp only [usage,BookCoheir.add,ih,Nat.add_assoc]

variable (cut seen : Moment) (os : Sources) (cs : List Case) (ws : List Wire)

theorem append_rows (ds : List Case) :
    entries cut (cs ++ ds) = entries cut cs ++ entries cut ds := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change actual cut c ++ entries cut (cs ++ ds) = (actual cut c ++ entries cut cs) ++ entries cut ds
    rw [ih,List.append_assoc]

def budget (ds : List Case) :=
  ∀ w ∈ ws, usage (entries cut ds) w.id ≤ w.units - usage (entries cut cs) w.id

theorem merge_exact (ds : List Case) :
    backed cut seen os (cs ++ ds) ws ↔
      backed cut seen os cs ws ∧ backed cut seen os ds ws ∧
      (∀ x ∈ ids cs, x ∉ ids ds) ∧ budget cut cs ws ds := by
  have idEq : ids (cs ++ ds) = ids cs ++ ids ds := by simp [ids]
  unfold backed budget
  rw [idEq,separated]
  simp only [ChoiceLossBook.mem_append,append_rows,together]
  constructor
  · rintro ⟨⟨a,b,c⟩,sep,localOK,globalOK⟩
    refine ⟨⟨a,sep,fun i m => localOK i (.inl m),?_⟩,
       ⟨b,sep,fun i m => localOK i (.inr m),?_⟩,c,?_⟩
    · intro w m
      obtain ⟨f,g⟩ := globalOK w m
      exact ⟨fun k => f (.inl k),by omega⟩
    · intro w m
      obtain ⟨f,g⟩ := globalOK w m
      exact ⟨fun k => f (.inr k),by omega⟩
    intro w m
    have bound := (globalOK w m).2
    omega
  rintro ⟨⟨a,sep,s,h⟩,⟨b,_,t,g⟩,c,bounds⟩
  refine ⟨⟨a,b,c⟩,sep,fun i m => m.elim (s i) (t i),?_⟩
  intro w m
  have le := (h w m).2
  have both := bounds w m
  exact ⟨fun bad => bad.elim (h w m).1 (g w m).1,by omega⟩

end Obligations.Audit.BookRefund
