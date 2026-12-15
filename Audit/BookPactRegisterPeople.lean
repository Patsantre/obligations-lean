import Audit.BookPactRegisterCore
namespace Obligations.Audit.BookPactRegister
open BookRanks Intercreditor

def names (v : Version) := (pact v).senior :: (pact v).junior.map Entry.holder

theorem named (v : Version) (who : String) :
    who ∈ names v ↔ bound (pact v) who := by
  simp only [names,List.mem_cons,List.mem_map,bound]

def blank : Line := ⟨0,0,false,false⟩

theorem outside (v : Version) (who : String) (h : ¬ bound (pact v) who) :
    line v who = blank := by
  have empty : own v who = [] := by
    cases e : own v who with
    | nil => rfl
    | cons x xs =>
      have m : x ∈ own v who := by rw [e];simp
      obtain ⟨b,ok,_⟩ := List.mem_map.mp m
      obtain ⟨mem,eq⟩ := List.mem_filter.mp ok
      exact (h (.inr ⟨b,mem,(beq_iff_eq ..).mp eq⟩)).elim
  have ne : who ≠ "старший" := fun e => h (.inl e)
  have no : member v who = false := Bool.eq_false_iff.mpr (mt (memberExact ..).mp h)
  rw [line,empty,if_neg ne,no]
  rfl

def same (a b : Version) :=
  (names a ++ names b).all fun who => decide (line a who = line b who)

theorem sameExact (a b : Version) : same a b = true ↔ line a = line b := by
  simp only [same,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all
    funext who
    by_cases ha : bound (pact a) who
    · exact all who (List.mem_append_of_mem_left _ ((named ..).mpr ha))
    by_cases hb : bound (pact b) who
    · exact all who (List.mem_append_of_mem_right _ ((named ..).mpr hb))
    rw [outside a who ha,outside b who hb]
  intro eq who _
  rw [eq]

def law (v : Version) (o : Position) (who : String) (l : Line) :=
  l.claim + total Row.paid (own v who) =
    (if who = (pact v).senior then o.claims.senior else 0) +
      total Row.opening (own v who) + total Row.sent (own v who) ∧
  l.left + total Row.sent (own v who) = total Row.promised (own v who) ∧
  (l.party = true ↔ bound (pact v) who) ∧
  (l.breach = true ↔ prohibited (pact v) who (v.aimed who = true))

theorem lawExact (v : Version) (o : Position) (ok : valid (pact v) o)
    (who : String) (l : Line) : law v o who l ↔ l = line v who := by
  have e : o.claims.senior = (totalsOf v).senior := congrArg Summary.senior (readExact v o ok)
  have good : law v o who (line v who) := by
    rw [law,e]
    exact ⟨(balances ..).1,(balances ..).2,memberExact ..,action ..⟩
  constructor
  · intro given
    have b := given.2.2.1.trans good.2.2.1.symm
    have c := given.2.2.2.trans good.2.2.2.symm
    have p := Nat.add_right_cancel (given.1.trans good.1.symm)
    have q := Nat.add_right_cancel (given.2.1.trans good.2.1.symm)
    have ext (x y : Line) (a : x.claim = y.claim) (d : x.left = y.left)
        (b : x.party = true ↔ y.party = true) (c : x.breach = true ↔ y.breach = true) : x = y := by
      rcases x with ⟨_,_,i,j⟩
      rcases y with ⟨_,_,k,m⟩
      cases i <;> cases j <;> cases k <;> cases m <;> simp at a d b c ⊢ <;> exact ⟨a,d⟩
    exact ext _ _ p q b c
  rintro rfl
  exact good

end Obligations.Audit.BookPactRegister
