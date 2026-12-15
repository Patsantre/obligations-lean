import Audit.BookApportionPin
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

open BookSync (history freeze key file)
open BookPrior (earlier)
def two (a b x y : Nat) : Losses :=
  ⟨["I","II"],fun j => if j = "I" then a else b,fun j => if j = "I" then x else y⟩
def sample := two 160 130 50 0
def archive := [earlier 50]
def notes := receipts (some 140) (some 100)
def current := pair (some 140) (some 100)
def instance105 (g f : Allocation) (u v : Tables) :=
  complete (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive (fun _ => sample) current g f u v

theorem exists105 : ∃ g f u v, instance105 g f u v := by
  have rep : represents (read (BookCaseKey.second 15) notes) current :=
    entries_exact _ _ [()] (by intros; simp)
  have h : ∃ f, claim 20 50 (some 140) (some 100) f := counterexample.2.2.2.2
  obtain ⟨f,ok⟩ := h
  obtain ⟨g,b⟩ := (BookPrior.prior_exact (ledger 50) archive current).mp (by decide)
  exact ⟨g,f,(extension105 _ _ _ _ _ _ _ _ _ _ _ rep g f).mpr
    ⟨(BookPrior.documents _ _ _ _ _ _ _ _ _ _ rep _ _).mpr ⟨ok,b⟩,
      fun _ _ => (inspect_exact (ledger 50 "") sample).mp (by decide)⟩⟩

theorem interval105 (n : Nat) :
    (∃ g f u v, instance105 g f u v ∧ v "цена" "A" "I" = n) ↔ 10 ≤ n ∧ n ≤ 110 := by
  have pin (g f u v) (h : instance105 g f u v) :
      (∃ m, fits "цена" f (remaining sample) sample.keys (compact current) m ∧ m "A" "I" = n)
        ↔ 10 ≤ n ∧ n ≤ 110 := by
    have q : claim 20 50 (some 140) (some 100) f := h.1.1
    obtain ⟨_,_,x,y⟩ := (pair_law ..).mp q
    have fa := x 140 rfl
    have fb := y 100 rfl
    unfold current
    rw [canonical]
    have sep : Separate [left (some 140),right (some 100)] := by rw [← canonical]; exact separate _
    have hd : distinct ["I","II"] := (names _).mp (by decide)
    have e := pin_exact "цена" f (remaining sample) "I" ["II"] _ _ sep rfl hd n
    refine e.trans ?_
    change (f "A" + (f "B" + 0) ≤ 110 + (130 + 0) ∧ n ≤ 110 ∧ n ≤ f "A" ∧
      f "A" ≤ n + (130 + 0)) ↔ _
    rw [fa,fb]
    omega
  constructor
  · rintro ⟨g,f,u,v,h,eq⟩
    exact (pin g f u v h).mp ⟨v "цена",(h.2 (earlier 50) (.head _)).2.2,eq⟩
  intro le
  obtain ⟨g,f,u,v,h⟩ := exists105
  obtain ⟨m,good,eq⟩ := (pin g f u v h).mpr le
  refine ⟨g,f,u,fun _ => m,⟨h.1,?_⟩,eq⟩
  intro r t
  have e : r.body.pool = "цена" := by
    change r ∈ [earlier 50,left (some 140),right (some 100)] at t
    simp at t
    rcases t with rfl|rfl|rfl <;> rfl
  exact ⟨(h.2 r t).1,(h.2 r t).2.1,by rw [e]; exact good⟩

end Obligations.Audit.BookApportion
