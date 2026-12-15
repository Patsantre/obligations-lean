import Audit.BookReconcileArchive
namespace Obligations.Audit.BookReconcile
open BookRefund BookUndue BookPostings BookChronology BookFill
open PersonalLiquidationConsistency (Sequence)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
  (delta : Int) (xs : Lawsuits String String)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BookCascade

variable (x e : Nat) (v : Option Nat) (p : Proof) (rs : List Row)
    (os : Sources) (n m : Nat) (cs : List Case) (ss : List Step) (facts : String → Facts)
local notation "c₀" => heirCase x e v p rs n
local notation "at₀" => stamp 13




local notation "F" => fileOf (c₀ :: cs) ss
local notation "T" => ss.map (distributed at₀ (c₀ :: cs))

theorem reconcile105 (ds : List Note) :
    (integrated mode part objected intact yes seq delta xs x e v p rs os n m cs ss facts ∧
      ∀ d ∈ ds, supports F T d) ↔
    BookRefund.linked mode part objected intact yes seq delta xs x e v p rs os n m cs
      (BookCascade.wires ss) ∧ cleared at₀ (c₀ :: cs) ss facts ∧
      BookRefine.factor ss (opening (c₀ :: cs)) = 1 ∧ T ∈ BookReconcile.solve F ds := by
  constructor
  · rintro ⟨⟨l,c,a⟩,g⟩
    have v := ready _ _ _ _ c
    obtain ⟨k,m⟩ := (replay_equiv _ _ _ v).mp a
    exact ⟨l,c,k,(solve_exact F ds T v).mpr ⟨m,g⟩⟩
  rintro ⟨l,c,k,m⟩
  have v := ready _ _ _ _ c
  have a := (solve_exact F ds T v).mp m
  exact ⟨⟨l,c,(replay_equiv _ _ _ v).mpr ⟨k,a.1⟩⟩,a.2⟩

theorem verdict105 (ds : List Note)
    (h : integrated mode part objected intact yes seq delta xs x e v p rs os n m cs ss facts) :
    review F ds = some (if ds.all (confirm F T) then .unique else .conflict) := by
  have ok := valid_archive _ _ _ _ _ _ h.1.2 h.2.1
  have v := ok.2.2.1
  obtain ⟨k,a⟩ := (replay_equiv _ _ _ v).mp h.2.2
  have forced : ∀ y, consistent F ds y → T = y :=
    fun y m => (BookQuota.unique_iff _ _ v).mpr k _ _ a m.1
  rw [review,if_pos ((valid_exact _).mpr ok)]
  apply congrArg some
  split
  · rename_i e
    exact (BookReconcile.unique _ _ v).mpr ⟨T,⟨a,fun d m =>
      (confirm_exact _ _ _).mp (List.all_eq_true.mp e d m)⟩,forced⟩
  rename_i no
  apply (conflict _ _ v).mpr
  rintro ⟨y,m⟩
  apply no
  rw [forced y m]
  exact List.all_eq_true.mpr fun d g => (confirm_exact _ _ _).mpr (m.2 d g)

end Obligations.Audit.BookReconcile
