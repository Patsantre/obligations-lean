import Audit.BookClaimChannels
namespace Obligations.Audit.BookClaimChannelsSplit
open BookClaimChannels BookClaimDivision
open BookClaimJournal (follows checked portions)
open BookClaimCession (original direct)
open BookPointLinks (Receipt)
set_option maxHeartbeats 5000000

def selected (p : Receipt → Bool) : List Row → List Line → List Line
  | r::rs,x::xs => if p r.money then x :: selected p rs xs else selected p rs xs
  | _,_ => []
def oldRows (rs : List Row) := rs.filter fun r => original r.money
def newRows (rs : List Row) := rs.filter fun r => direct r.money

variable (s : State) (rs : List Row) (ls : List Line)
def two :=
  rs.length = ls.length ∧
  follows s.held (oldRows rs) (selected original rs ls) ∧
  follows ⟨s.acquired,0⟩ (newRows rs) (selected direct rs ls)

theorem split_iff : legal s rs ls ↔ two s rs ls := by
  induction rs generalizing s ls with
  | nil => cases ls <;> simp [legal,two,selected,oldRows,newRows,follows]
  | cons r rs ih =>
    cases ls with
    | nil => simp [legal,two]
    | cons x xs =>
      rw [legal,ih]
      cases v : original r.money <;>
        simp [two,State.atRow,State.next,oldRows,newRows,List.filter,selected,
          v,direct,follows,after,Nat.zero_sub] <;>
        first | exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,a,d⟩,fun ⟨b,c,a,d⟩ => ⟨a,b,c,d⟩⟩ |
          exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,⟨a,c⟩,d⟩,fun ⟨b,⟨a,c⟩,d⟩ => ⟨a,b,c,d⟩⟩

theorem verify (h : legal s rs ls) :
    checked s.held (oldRows rs) (selected original rs ls) ∧
    checked ⟨s.acquired,0⟩ (newRows rs) (selected direct rs ls) ∧
    (portions rs ls).map Receipt.id = rs.map (fun r => r.money.id) := by
  obtain ⟨len,a,b⟩ := (split_iff ..).mp h
  refine ⟨BookClaimJournal.certify _ _ _ a,BookClaimJournal.certify _ _ _ b,?_⟩
  clear a b h
  induction rs generalizing ls with
  | nil => cases ls <;> simp [portions] at *
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons x xs =>
      simp only [portions,List.map,ih _ (Nat.succ.inj len)]

end Obligations.Audit.BookClaimChannelsSplit
