import Audit.BookClaimScale
namespace Obligations.Audit.BookClaimPrecision
open BookClaimScale BookClaimJournal BookClaimPortions BookClaimDivision BookPointLinks
open BookUnified (ledger105)
open BookSameData (bill Expenses)
open BookEditionsTests (points)
open BookClaimSeriesTests (two equal)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def adjusted (k : Nat) := {ledger105 with balance := k*ledger105.balance}

def breach (y : BookPointBank.Result) (k : Nat) (d : Case) (ls : List Line) :=
  ¬ BookText.satisfies (conduct (adjusted k) (portions (d.rows.map (magnify k)) ls) (fun _ => true))
    (BookPointBank.recorded y)

theorem counted (a : PaymentAllocation.Amounts) (rs : List Row) (ls : List Line) (h : follows a rs ls) :
    paid (fun _ => true) (portions rs ls) = (sums ls).share.first := by
  induction rs generalizing a ls with
  | nil => cases ls <;> simp [follows,paid,portions,sums] at *
  | cons r rs ih =>
    cases ls with
    | nil => simp [follows] at h
    | cons x xs =>
      rw [follows] at h
      simp [paid,portions,sums,ih _ _ h.2]

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
variable (d : Case) (answer : Bool)
def journal (k : Nat) (ls : List Line) :=
  follows (scale k (opening d)) (d.rows.map (magnify k)) ls

theorem criterion (y : BookPointBank.Result) (b : bankFacts y) (k : Nat) (ls : List Line)
    (h : journal d k ls) :
    breach y k d ls ↔ (final (scale k (opening d)) ls).first = 0 := by
  have eq : BookPointBank.recorded y = (fun a => a = demand (adjusted k)) := by
    funext a
    exact propext (and_iff_right b.1)
  rw [breach,eq]
  apply (breach_iff ..).trans
  unfold received
  rw [counted _ _ _ h]
  have bal := (conservation _ _ _ h).1
  change (scale k (opening d)).first ≤ _ ↔ _
  omega

def joint :=
  ∃ core, BookClaimSeries.uniform e xs zs core ∧ accepted d ∧
    ∃ y, bankFacts y ∧ ∃ k, 0 < k ∧ ∃ ls, journal d k ls ∧
      checked (scale k (opening d)) (d.rows.map (magnify k)) ls ∧
      balanced (scale k (opening d)) (d.rows.map (magnify k)) ls ∧
      (breach y k d ls ↔ answer = true)

def unit (d : Case) := unitFor d.rows.length (opening d) d.rows

theorem joint105 : joint e xs zs d answer ↔ BookAcrossPayments.background e xs zs ∧
    accepted d ∧ known d.rows ∧ (∀ ls, journal d (unit d) ls →
      ((final (scale (unit d) (opening d)) ls).first = 0 ↔ answer = true)) := by
  constructor
  · rintro ⟨core,u,ok,y,b,k,pos,ls,h,_,_,ans⟩
    have kn := necessary _ _ _ _ h
    refine ⟨(BookClaimSeries.uniform105 ..).mp ⟨core,u⟩,ok,kn,?_⟩
    intro ms g
    exact (stable _ _ _ _ _ _ ((BookClaimScale.complete ..).mp kn).1 pos g h).trans
      ((criterion d y b k ls h).symm.trans ans)
  rintro ⟨bg,ok,kn,ans⟩
  obtain ⟨core,u⟩ := (BookClaimSeries.uniform105 ..).mpr bg
  refine ⟨core,u,ok,?_⟩
  obtain ⟨_,_,all⟩ := u.2
  obtain ⟨_,_,_,fields⟩ := all _ (BookFilingIdentity.totalChoice 0) _ BookAfterCut.early
  obtain ⟨⟨ext,_⟩,_⟩ := fields []
  obtain ⟨pos,ls,h⟩ := (BookClaimScale.complete (opening d) d.rows).mp kn
  exact ⟨_,ext.2.1,unit d,pos,ls,h,certify _ _ _ h,conservation _ _ _ h,
    (criterion d _ ext.2.1 _ _ h).trans (ans ls h)⟩

theorem unique105 (h : joint e xs zs d answer) (v : Bool) (g : joint e xs zs d v) : answer = v := by
  obtain ⟨_,_,kn,a⟩ := (joint105 ..).mp h
  obtain ⟨_,_,_,b⟩ := (joint105 ..).mp g
  obtain ⟨_,ls,t⟩ := (BookClaimScale.complete (opening d) d.rows).mp kn
  have eq := (a ls t).symm.trans (b ls t)
  cases answer <;> cases v <;> simp_all

def splitCase := two 39 1 equal equal
def shares : List Line := [⟨⟨1131,390⟩,0⟩,⟨⟨29,10⟩,0⟩]

theorem witness105 :
    joint bill [] points splitCase false ∧ ¬ joint bill [] points splitCase true ∧
    journal splitCase 39 shares ∧ solve splitCase = some (.error ⟨1,.amount .fractionalUnit⟩) := by
  have h : journal splitCase 39 shares := (run_iff ..).mp rfl
  have ok : accepted splitCase := (prepared_iff ..).mp rfl
  have kn := necessary _ _ _ _ h
  have a : joint bill [] points splitCase false := by
    refine (joint105 ..).mpr ⟨BookAcrossPayments.bg,ok,kn,?_⟩
    intro ms g
    apply (stable _ _ _ _ _ _ ((BookClaimScale.complete ..).mp kn).1 (by decide : 0 < 39) g h).trans
    decide
  exact ⟨a,fun g => Bool.false_ne_true (unique105 _ _ _ _ _ a _ g),h,rfl⟩

end Obligations.Audit.BookClaimPrecision
