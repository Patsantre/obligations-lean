import Audit.BookClaimTwoFunds
namespace Obligations.Audit.BookClaimTwoJoint
open BookClaimHolders BookClaimRecipients BookClaimTwoFunds BookClaimCession BookClaimCessionLedger
open BookClaimCessionJoint BookClaimPrecision BookClaimPortions BookClaimScale BookClaimJournal
open BookPointLinks (Receipt paid sure relevant)
open BookUnified (ledger105)
open BookClaimDivision (Line)
open BookClaimFrameFamily (family Request)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable (d : Case) (buyer : String) (n m : Letter) (f : Payee) (k : Nat) (ls : List Line)
def beforeRows := d.rows.map (magnify k)
def actual := (beforeRows d k).map (route f)

theorem matchFirst (a : accepted d) (h : journal d k ls) :
    aligns d k ls (portions (actual d f k) ls) := by
  have q : ∀ r ∈ beforeRows d k, sure ledger105 d.seen r.money = true := by
    intro r u
    obtain ⟨s,v,rfl⟩ := List.mem_map.mp u
    exact a.2.2.2.2.2 s v
  have v := (confirmed d.seen _ _ _ h q).1
  unfold aligns actual
  rw [receipts,List.map_map]
  change List.map _ (portions (beforeRows d k) ls) = portions (beforeRows d k) ls
  change ∀ r ∈ portions (beforeRows d k) ls, sure ledger105 d.seen r = true at v
  generalize portions (beforeRows d k) ls = ps at *
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have yes := v p (List.mem_cons_self ..)
    simp only [sure,relevant,Bool.and_eq_true,beq_iff_eq] at yes
    have eq : template (send f p) = p := by
      have t := yes.1.1.1.1.2
      cases p
      simp [template,send] at *
      exact t.symm
    simp only [List.map,Function.comp_apply,eq,ih (fun r u => v r (List.mem_cons_of_mem _ u))]

variable (e : BookSameData.Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (closed : Bool) (qs : List Request)

def ready :=
  family e xs zs d closed qs ∧ pair d buyer ∧ 0 < k ∧ journal d k ls ∧
  aligned d buyer n m f (beforeRows d k)

def result (x y : Nat) (seen : Bool) :=
  let b := scale k (opening d)
  let rs := actual d f k
  checked b rs ls ∧ balanced b rs ls ∧ remits b rs ls x y ∧
    outcome d k ls (portions rs ls) x seen

theorem criterion (h : ready d buyer n m f k ls e xs zs closed qs) (x y : Nat) (seen : Bool) :
    result d f k ls x y seen ↔
    x = paid original (portions (actual d f k) ls) ∧ y = paid original (others (actual d f k) ls) ∧
    (seen = true ↔ closed = true ∧ paid direct (portions (actual d f k) ls) = 0) := by
  obtain ⟨fam,titles,pos,j,letters⟩ := h
  have ok := ((joint105 ..).mp ((BookClaimFrameFamily.family105 ..).mp fam).1).2.1
  have sc : scenario e xs zs d closed qs buyer n k ls (portions (actual d f k) ls) :=
    ⟨fam,titles.1,pos,j,matchFirst d f k ls ok j,obey d buyer n m f _ ls letters⟩
  have runOK : follows (scale k (opening d)) (actual d f k) ls := by
    rw [←run_iff,actual,unchanged,run_iff]
    exact j
  unfold result
  simp only [and_iff_right (certify _ _ _ runOK),and_iff_right (conservation _ _ _ runOK),
    BookClaimTwoFunds.exact _ _ _ runOK,classify _ _ _ _ _ _ _ _ _ _ _ sc]
  exact ⟨fun u => ⟨u.1.1,u.1.2,u.2.2⟩,fun u => ⟨⟨u.1,u.2.1⟩,u.1,u.2.2⟩⟩

end Obligations.Audit.BookClaimTwoJoint
