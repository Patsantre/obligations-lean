import Audit.BookClaimTwoTests
namespace Obligations.Audit.BookClaimPartial
open ClaimTransfer
open BookPointLinks (Receipt paid)
open BookClaimCession (original direct Letter deal)
open BookUnified (ledger105)
set_option maxHeartbeats 4000000

abbrev Ledger (face : Nat) := Account Nat String face
variable {face : Nat}
def start (buyer : String) (face part : Nat) : Ledger face :=
  {holder := buyer, remaining := face, discharged := 0, balanced := rfl, finding := .passed,
   retained := face - part, withinRemaining := Nat.sub_le .., splitAtTransfer := true}

def old (r : Receipt) := if original r then r.amount else 0
def fresh (r : Receipt) := if direct r then r.amount else 0
def early (buyer : String) (n : Letter) (r : Receipt) : Bool :=
  match n.state (deal buyer) r.whenPaid with
  | .ok .absent => original r
  | _ => false

def supported (buyer : String) (n : Letter) (r : Receipt) :=
  match n.state (deal buyer) r.whenPaid with
  | .ok .absent => original r
  | .ok .effective => original r || r.recipient == buyer
  | _ => false

def post (s : Ledger face) (r : Receipt) (z : Nat) :=
  (s.credit (old r-z) true).credit (fresh r+z)

theorem step (s : Ledger face) (r : Receipt) (z : Nat) :
    (post s r z).otherUnapplied = s.otherUnapplied ↔
    old r-z ≤ s.retained ∧ fresh r+z ≤ s.holderBalance := by
  simp only [post,Account.credit,if_true,Bool.false_eq_true,if_false,Account.holderBalance]
  have := s.withinRemaining
  omega

theorem shares (s : Ledger face) (r : Receipt) (z : Nat)
    (ok : (post s r z).otherUnapplied = s.otherUnapplied) :
    (post s r z).retained + (old r-z) = s.retained ∧
    (post s r z).holderBalance + (fresh r+z) = s.holderBalance := by
  obtain ⟨a,b⟩ := (step ..).mp ok
  unfold Account.holderBalance at *
  simp only [post,Account.credit,if_true,Bool.false_eq_true,if_false,Account.holderBalance]
  have := s.withinRemaining
  omega

variable (buyer : String) (n : Letter)
def trace (s : Ledger face) : List Receipt → Nat → Ledger face → Prop
  | [],z,t => z = 0 ∧ t = s
  | r::rs,z,t => supported buyer n r = true ∧
    ∃ x, x ≤ (if early buyer n r then r.amount else 0) ∧ x ≤ z ∧
      (post s r x).otherUnapplied = s.otherUnapplied ∧ trace (post s r x) rs (z-x) t

theorem cap (r : Receipt) :
    (if early buyer n r then r.amount else 0) ≤ old r := by
  unfold early old
  cases n.state (deal buyer) r.whenPaid with
  | error => simp
  | ok t => cases t <;> simp

def bounds (s : Ledger face) (rs : List Receipt) (z : Nat) :=
  (∀ r ∈ rs, supported buyer n r = true) ∧
  z ≤ paid (early buyer n) rs ∧ paid original rs ≤ s.retained + z ∧
  paid direct rs + z ≤ s.holderBalance

theorem early_le (rs : List Receipt) : paid (early buyer n) rs ≤ paid original rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.add_le_add (cap buyer n r) ih

theorem exact (s : Ledger face) (rs : List Receipt) (z : Nat) :
    (∃ t, trace buyer n s rs z t) ↔ bounds buyer n s rs z := by
  induction rs generalizing s z with
  | nil => simp [trace,bounds,paid];omega
  | cons r rs ih =>
    have c := cap buyer n r
    have d := early_le buyer n rs
    simp only [bounds,List.forall_mem_cons,paid]
    change _ ↔ (_ ∧ _) ∧ z ≤ _ ∧ old r + paid original rs ≤ _ ∧ fresh r + paid direct rs + z ≤ _
    constructor
    · rintro ⟨t,a,x,hx,hz,ok,tr⟩
      obtain ⟨u,v⟩ := shares s r x ok
      obtain ⟨w,i,j,k⟩ := (ih (post s r x) (z-x)).mp ⟨t,tr⟩
      exact ⟨⟨a,w⟩,by omega,by omega,by omega⟩
    rintro ⟨⟨a,w⟩,i,j,k⟩
    let x := min z (if early buyer n r then r.amount else 0)
    have ok := (step s r x).mpr (by constructor <;> omega)
    obtain ⟨u,v⟩ := shares s r x ok
    obtain ⟨t,tr⟩ := (ih (post s r x) (z-x)).mpr
      ⟨w,by omega,by omega,by omega⟩
    exact ⟨t,a,x,Nat.min_le_right ..,Nat.min_le_left ..,ok,tr⟩

theorem final (s : Ledger face) (rs : List Receipt) (z : Nat) (t : Ledger face)
    (h : trace buyer n s rs z t) :
    t.retained + paid original rs = s.retained + z ∧
    t.holderBalance + paid direct rs + z = s.holderBalance ∧
    t.otherUnapplied = s.otherUnapplied ∧
    t.remaining + paid (fun _ => true) rs = s.remaining := by
  induction rs generalizing s z with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨_,x,hx,hz,ok,tr⟩ := h
    obtain ⟨u,v⟩ := shares s r x ok
    obtain ⟨p,q,l,_⟩ := ih _ _ tr
    have c := cap buyer n r
    rw [←BookClaimCession.splitPaid]
    change t.retained + (old r + paid original rs) = _ ∧
      t.holderBalance + (fresh r + paid direct rs) + z = _ ∧ _ ∧
      t.remaining + ((old r + paid original rs) + (fresh r + paid direct rs)) = _
    have a : t.retained + t.holderBalance = t.remaining :=
      Nat.add_sub_of_le t.withinRemaining
    have b : s.retained + s.holderBalance = s.remaining :=
      Nat.add_sub_of_le s.withinRemaining
    exact ⟨by omega,by omega,l.trans ok,by omega⟩

end Obligations.Audit.BookClaimPartial
