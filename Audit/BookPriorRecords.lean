import Audit.BookIndemnityExtension
namespace Obligations.Audit.BookPrior
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

def start (a : Accounts) : Accounts := fun p => {a p with prior := 0}

def apart (old now : Book) :=
  ∀ x ∈ old, ∀ y ∈ now, x.key ≠ y.key ∧ x.body.bank ≠ y.body.bank

def backed (a : Accounts) (old now : Book) (g : Allocation) :=
  settled (start a) old g ∧ apart old now ∧
  ∀ r ∈ old ++ now, (a r.body.pool).prior = (report (start a) old r.body.pool g).credited

def verifyPrior (a : Accounts) (old now : Book) :=
  BookIndemnity.check (start a) old &&
  old.all (fun x => now.all fun y => decide (x.key ≠ y.key ∧ x.body.bank ≠ y.body.bank)) &&
  (old ++ now).all (fun r => decide ((a r.body.pool).prior = required (start a) old r.body.pool))

theorem prior_exact (a : Accounts) (old now : Book) :
    verifyPrior a old now = true ↔ ∃ g, backed a old now g := by
  simp only [verifyPrior,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    BookIndemnity.check_exact]
  constructor
  · rintro ⟨⟨⟨g,h⟩,sep⟩,s⟩
    exact ⟨g,h,sep,fun r m => (s r m).trans (((correspondence ..).mp h).2.2 _).symm⟩
  rintro ⟨g,h,sep,s⟩
  exact ⟨⟨⟨g,h⟩,sep⟩,fun r m => (s r m).trans (((correspondence ..).mp h).2.2 _)⟩

theorem combined (a : Accounts) (old now : Book) (g f : Allocation)
    (h : backed a old now g) (k : settled a now f) (p : String)
    (live : ∃ r ∈ old ++ now, r.body.pool = p) :
    let u := report (start a) old p g
    let v := report a now p f
    u.credited + v.credited + v.left = (a p).face ∧
    u.credited + v.credited = min (a p).face (u.eligible + v.eligible) := by
  obtain ⟨r,m,rfl⟩ := live
  have e := h.2.2 r m
  have x := conserved _ _ r.body.pool _ h.1
  have y := conserved _ _ r.body.pool _ k
  unfold balance room at x y
  simp only [start,Nat.sub_zero] at x
  dsimp only
  simp only [start] at e ⊢
  omega

end Obligations.Audit.BookPrior
