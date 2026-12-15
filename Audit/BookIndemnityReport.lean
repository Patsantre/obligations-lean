import Audit.BookIndemnityCopies
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

variable (a : Accounts) (xs : Book) (p : String)

structure Summary where
  received : Nat
  eligible : Nat
  credited : Nat
  outside : Nat
  left : Nat
  deriving Repr, DecidableEq

def report (f : Allocation) : Summary :=
  let n := total p (atKey f) (compact xs)
  let paid := total p cash (compact xs)
  ⟨paid,total p gross (compact xs),n,paid - n,room (a p) - n⟩

def balance (s : Summary) :=
  s.credited + s.outside = s.received ∧ s.credited ≤ s.eligible ∧
  s.eligible ≤ s.received ∧ s.credited + s.left = room (a p) ∧
  (s.left = 0 ∨ s.credited = s.eligible)

theorem conserved (f : Allocation) (h : settled a xs f) :
    balance a p (report a xs p f) := by
  have le := monotone p gross cash (compact xs) (fun x m => (valid_compact _ _ h.1 x m).2)
  have eq := ((correspondence ..).mp h).2.2 p
  unfold balance report
  dsimp only
  unfold required at eq
  omega

theorem no_double (f : Allocation) (h : settled a xs f)
    (live : ∃ r ∈ xs, r.body.pool = p) :
    (a p).prior + (report a xs p f).credited + (report a xs p f).left = (a p).face := by
  obtain ⟨r,m,rfl⟩ := live
  have v := (h.1.2.1 _ m).2.2.1
  have sum := (conserved _ _ r.body.pool f h).2.2.2.1
  unfold room at sum
  omega

theorem fixed_total (f g : Allocation) (h : settled a xs f) (k : settled a xs g) :
    report a xs p f = report a xs p g := by
  simp only [report,((correspondence ..).mp h).2.2,((correspondence ..).mp k).2.2]

theorem copy_total (ys : Book) (e : sameFiles xs ys) (f g : Allocation)
    (h : settled a xs f) (k : settled a ys g) :
    report a xs p f = report a ys p g := by
  rw [fixed_total _ _ _ _ _ h ((stable _ e g).mpr k)]
  simp only [report,invariant e h.1.1 k.1.1]

theorem duplicate_issue (f : Allocation) (h : settled a xs f)
    (x y : Line) (m : x ∈ xs) (n : y ∈ xs) :
    (x.key = y.key ↔ x.body.bank = y.body.bank) ∧
      (x.key = y.key → x.body = y.body ∧ f x.key = f y.key) := by
  have common (k : x.key = y.key) := (h.1.1 x m y n k).1
  exact ⟨⟨fun k => congrArg Body.bank (common k),h.1.2.2 x m y n⟩,
    fun k => ⟨common k,congrArg f k⟩⟩

theorem excess (h : total p low (compact xs) > room (a p)) :
    ¬∃ f, settled a xs f := by
  rintro ⟨f,ok⟩
  have cap := ((exact a xs ok.1).mp ⟨f,ok⟩ p).1
  unfold required at cap
  omega

theorem insufficient (h : total p high (compact xs) < required a xs p) :
    ¬∃ f, settled a xs f := by
  rintro ⟨f,ok⟩
  exact (Nat.not_lt_of_le ((exact _ _ ok.1).mp ⟨f,ok⟩ p).2) h

end Obligations.Audit.BookIndemnity
