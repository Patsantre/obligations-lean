import Audit.BookOrderMixedStageTrace
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def issued (s : Stage P) := delivery s.notice.id (s.notice.delivered.getD s.decision)
def precedes (r : Relation) (ys : Stages P) :=
  aligned r ys && ys.all fun s => r (issued s,event s)
def reads (xs : Stages P) := edges xs ++ xs.map fun s => (issued s,event s)

theorem order_local (f g : Relation) (xs ys : Stages P)
    (ord : StageOrder xs ys) (eq : ∀ e ∈ reads xs, f e = g e) :
    precedes f ys = true ↔ precedes g ys = true := by
  have within (s) (m : s ∈ ys) := (order_mem ord s).mpr m
  have same := local_order f g ys (fun x a y b => eq _ (List.mem_append_of_mem_left _
    ((Composition.member_bind ..).mpr ⟨x,within x a,List.mem_map_of_mem
      (fun z => (event x,event z)) (within y b)⟩)))
  have exactAt (s) (m : s ∈ ys) := eq _ (List.mem_append_of_mem_right _
    (List.mem_map_of_mem (fun z => (issued z,event z)) (within s m)))
  simp only [precedes,Bool.and_eq_true,List.all_eq_true,same]
  exact and_congr_right (fun _ => ⟨fun h s m => (exactAt s m).symm.trans (h s m),
    fun h s m => (exactAt s m).trans (h s m)⟩)

def examine (xs : Stages P) (accept : Stages P → Bool) : Constraint where
  reads := reads xs
  run := fun r => someStageOrder xs (fun ys => precedes r ys && accept ys)
  stable := by
    intro f g same
    apply Bool.eq_iff_iff.mpr
    simp only [someStageOrder_iff,Bool.and_eq_true]
    apply exists_congr
    intro ys
    exact and_congr_right (fun ord => and_congr (order_local f g xs ys ord same) Iff.rfl)

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
abbrev Response (P : Type) := Except (Damages.Issue String) (Setoff.Result P)

def check (accept : Response P → Bool) : Constraint :=
  match noticeStages b ns seen with
  | .error e => ⟨[],fun _ => accept (.error e),fun _ _ _ => rfl⟩
  | .ok xs => examine (byDecision xs) (fun ys => accept (replay b ns seen ys))

def trace (r : Relation) (ys : Stages P) :=
  ∃ xs, noticeStages b ns seen = .ok xs ∧ StageOrder (byDecision xs) ys ∧ precedes r ys = true

def responds (r : Relation) (y : Response P) :=
  (∃ e, noticeStages b ns seen = .error e ∧ y = .error e) ∨
    ∃ ys, trace b ns seen r ys ∧ replay b ns seen ys = y

theorem check_exact (accept : Response P → Bool) (r : Relation) :
    (check b ns seen accept).run r = true ↔ ∃ y, responds b ns seen r y ∧ accept y = true := by
  cases h : noticeStages b ns seen with
  | error e => simp [check,responds,trace,h]
  | ok xs =>
    simp only [check,h,examine,someStageOrder_iff,Bool.and_eq_true]
    constructor
    · rintro ⟨ys,ord,clock,pass⟩
      exact ⟨_,.inr ⟨ys,⟨xs,h,ord,clock⟩,rfl⟩,pass⟩
    rintro ⟨y,(⟨e,eq,_⟩|⟨ys,⟨zs,read,ord,clock⟩,rfl⟩),pass⟩
    · rw [h] at eq; contradiction
    rw [h] at read
    cases read
    exact ⟨ys,ord,clock,pass⟩


theorem unique {r : Relation} (ok : chronological r) {y z : Response P}
    (l : responds b ns seen r y) (m : responds b ns seen r z) : y = z := by
  rcases l with ⟨e,h,rfl⟩|⟨ys,⟨xs,h,o,u⟩,rfl⟩ <;>
    rcases m with ⟨d,k,rfl⟩|⟨zs,⟨ws,k,p,v⟩,rfl⟩ <;> rw [h] at k <;> cases k
  · rfl
  rw [oneOrder ok o p (Bool.and_eq_true _ _ |>.mp u).1 (Bool.and_eq_true _ _ |>.mp v).1]

theorem sameBook {r : Relation} (ok : chronological r) (first second : Response P → Bool) :
    (check b ns seen first).run r = true ∧ (check b ns seen second).run r = true ↔
      (check b ns seen (fun y => first y && second y)).run r = true := by
  simp only [check_exact,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨y,a,h⟩,⟨z,c,k⟩⟩
    cases unique b ns seen ok a c
    exact ⟨y,a,h,k⟩
  rintro ⟨y,c,h,k⟩
  exact ⟨⟨y,c,h⟩,y,c,k⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
