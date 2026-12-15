import Audit.BookClaimMixedLedger
namespace Obligations.Audit.BookClaimMixedDate
open BookClaimMixed BookClaimDivision
open BookClaimCession (original deal Letter)
open BookClaimChannelsAccount (informed)
variable (buyer : String) (n : Letter)
def silent (r : Row) :=
  match n.state (deal buyer) r.money.whenPaid with
  | .ok .absent => true
  | _ => false

def announced (r : Row) :=
  match n.state (deal buyer) r.money.whenPaid with
  | .ok .effective => original r.money || r.money.recipient == buyer
  | _ => false

def divide : List Row → List Row × List Row
  | [] => ([],[])
  | r::rs => if silent buyer n r then
      let p := divide rs
      (r::p.1,p.2)
    else ([],r::rs)

theorem cover (rows : List Row) :
    (divide buyer n rows).1 ++ (divide buyer n rows).2 = rows ∧
    ∀ r ∈ (divide buyer n rows).1, n.state (deal buyer) r.money.whenPaid = .ok .absent := by
  induction rows with
  | nil => exact ⟨rfl,by simp [divide]⟩
  | cons r rs ih =>
    rw [divide]
    split
    · rename_i h
      have a : n.state (deal buyer) r.money.whenPaid = .ok .absent := by
        unfold silent at h
        split at h <;> first | assumption | contradiction
      exact ⟨congrArg (List.cons r) ih.1,fun q m =>
        (List.mem_cons.mp m).elim (fun e => e.symm ▸ a) (ih.2 q)⟩
    exact ⟨rfl,by simp⟩

theorem unique (rs us : List Row) (v : prior buyer n rs) (w : informed buyer n us) :
    divide buyer n (rs ++ us) = (rs,us) := by
  induction rs with
  | nil =>
    cases us with
    | nil => rfl
    | cons r us =>
      simp [divide,silent,(w r (List.mem_cons_self ..)).1]
  | cons r rs ih =>
    have u := ih (fun q m => v q (List.mem_cons_of_mem _ m))
    simp [divide,silent,(v r (List.mem_cons_self ..)).1,u]

def split (rows : List Row) : Option (List Row × List Row) :=
  let p := divide buyer n rows
  if p.1.all (fun r => original r.money) && p.2.all (announced buyer n) then some p else none

theorem late (r : Row) : announced buyer n r = true ↔
    n.state (deal buyer) r.money.whenPaid = .ok .effective ∧
    (original r.money = true ∨ r.money.recipient = buyer) := by
  unfold announced
  cases n.state (deal buyer) r.money.whenPaid with
  | error => simp
  | ok s => cases s <;> simp

theorem split_iff (rows rs us : List Row) :
    split buyer n rows = some (rs,us) ↔
    rows = rs ++ us ∧ prior buyer n rs ∧ informed buyer n us := by
  have h := cover buyer n rows
  unfold split
  simp only [Bool.and_eq_true,List.all_eq_true,late]
  constructor
  · intro a
    split at a
    · rename_i g
      rw [Option.some.inj a] at h g
      simp only [Bool.and_eq_true,List.all_eq_true,late] at g
      exact ⟨h.1.symm,fun r m => ⟨h.2 r m,g.1 r m⟩,g.2⟩
    contradiction
  rintro ⟨rfl,v,w⟩
  rw [unique buyer n rs us v w]
  apply if_pos
  simp only [Bool.and_eq_true,List.all_eq_true,late]
  exact ⟨fun r m => (v r m).2,w⟩

end Obligations.Audit.BookClaimMixedDate
