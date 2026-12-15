import Audit.BookApportionTotals
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

structure Losses where
  keys : List String
  face : Amounts
  prior : Amounts

def remaining (l : Losses) : Amounts := fun j => l.face j - l.prior j

def matchesAccount (a : Account) (l : Losses) :=
  distinct l.keys ∧ sum l.face l.keys = a.face ∧ sum l.prior l.keys = a.prior ∧
  ∀ j ∈ l.keys, l.prior j ≤ l.face j

def inspect (a : Account) (l : Losses) :=
  uniqueNames l.keys && decide (sum l.face l.keys = a.face) &&
  decide (sum l.prior l.keys = a.prior) && l.keys.all (fun j => decide (l.prior j ≤ l.face j))

theorem inspect_exact (a : Account) (l : Losses) :
    inspect a l = true ↔ matchesAccount a l := by
  simp only [inspect,matchesAccount,Bool.and_eq_true,decide_eq_true_eq,names,List.all_eq_true,and_assoc]

theorem space (a : Account) (l : Losses) (h : matchesAccount a l) :
    sum (remaining l) l.keys = room a := by
  have e := delta _ _ _ h.2.2.2
  rw [h.2.1,h.2.2.1] at e
  unfold remaining room
  omega

variable (p : String) (l : Losses) (old now : Book) (g f : Allocation)

def splitBoth (u v : Matrix) :=
  fits p g l.prior l.keys (compact old) u ∧
  fits p f (remaining l) l.keys (compact now) v

theorem refineBoth (a : Accounts) (doc : BookPrior.backed a old now g)
    (ok : settled a now f) (live : ∃ r ∈ old ++ now, r.body.pool = p)
    (h : matchesAccount (a p) l) :
    splitBoth p l old now g f (distribute p g l.prior l.keys (compact old))
      (distribute p f (remaining l) l.keys (compact now)) := by
  obtain ⟨r,m,rfl⟩ := live
  constructor
  · apply construct _ _ _ _ _ (separate _) h.1
    rw [h.2.2.1,doc.2.2 r m]
    exact Nat.le_refl _
  apply construct _ _ _ _ _ (separate _) h.1
  change total _ _ (compact now) ≤ _
  rw [space _ _ h,((correspondence ..).mp ok).2.2,required]
  omega

theorem each_loss (a : Accounts) (doc : BookPrior.backed a old now g)
    (live : ∃ r ∈ old ++ now, r.body.pool = p)
    (h : matchesAccount (a p) l) (u v : Matrix) (s : splitBoth p l old now g f u v)
    (j : String) (mem : j ∈ l.keys) :
    used p (compact old) u j = l.prior j ∧
    used p (compact old) u j + used p (compact now) v j ≤ l.face j := by
  obtain ⟨r,m,rfl⟩ := live
  have e := exhausted _ _ _ _ _ _ s.1 (by rw [h.2.2.1,doc.2.2 r m]; rfl) j mem
  have b : used r.body.pool (compact now) v j ≤ l.face j - l.prior j := s.2.2 j mem
  have t := h.2.2.2 _ mem
  exact ⟨e,by omega⟩

end Obligations.Audit.BookApportion
