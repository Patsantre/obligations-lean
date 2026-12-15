import Audit.BookClaimPosting
namespace Obligations.Audit.BookClaimReview
open BookClaimOpening BookClaimPosting BookPointLinks
open BookUnified (ledger105)
open Surety (Moment)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Bundle where
  files : List File
  transfers : List Slip
  seen : Moment
  main : String
  limits : List Limit

def start : Moment := ⟨ledger105.day,0⟩
variable (b : Bundle)
def key : Key := ⟨ledger105.debt,b.main,ledger105.principal,ledger105.beneficiary⟩
def keys := key b :: b.files.map (fun x => (source x).target)

def carried :=
  BookCashCloseTests.compute .sarbash2016 BookCashBondTests.capped BookCashClosingTests.closing =
    some BookCashCloseTests.sample ∧
  BookCash.bankLedger BookCashTests.cash BookCashSaleTests.sale BookCashEstateTests.h
    BookCashBankTests.over BookCashCloseTests.sample = ledger105 ∧
  BookCashBankTests.joint BookCashBankTests.over BookCashBankTests.award2

theorem carry : carried :=
  ⟨BookCashCloseTests.computed,rfl,BookCashBankTests.case2⟩

def initial :=
  (BookBank.sent ledger105).before start = false ∧ b.seen.before (BookBank.sent ledger105) = false ∧
  (∀ x ∈ b.files, conditions start b.seen x) ∧
  (∀ x ∈ b.files, ∀ y ∈ b.files, (source y).target = (source x).target → source y = source x) ∧
  (∀ x ∈ b.files, (source x).target ≠ key b) ∧
  separate (b.transfers.map Slip.transfer) ∧
  ∀ r ∈ b.transfers, ledger105.day < r.transfer.whenPaid.day

def ready :=
  !(b.seen.before (BookBank.sent ledger105)) &&
  valid start b.seen b.files &&
  (b.files.all fun x => decide ((source x).target ≠ key b)) &&
  distinct (b.transfers.map Slip.transfer) &&
  b.transfers.all (fun r => decide (ledger105.day < r.transfer.whenPaid.day))

theorem ready_iff : ready b = true ↔ initial b := by
  have time : (BookBank.sent ledger105).before start = false := rfl
  simp only [ready,initial,time,true_and,Bool.and_eq_true,Bool.not_eq_true',
    List.any_eq_true,List.all_eq_true,decide_eq_true_eq,distinct_iff,valid_iff,and_assoc]

def recordFor (ps : List Posting) := path (key b) ps

def check (v : Bool) :=
  ready b && (versions (keys b) b.transfers).any fun ps =>
    test b.limits ps && decide (verdict ledger105 b.seen (recordFor b ps) ≠ some (!v))

def supported (p : Posting) :=
  p.1 = target p.2 p.1.duty ∧
  ((p.1 = key b ∧ carried) ∨ (∃ x ∈ b.files, (source x).target = p.1 ∧
    Formation.established (source x) start b.seen ∧ rights start b.seen x ∧
    FormationCheck.lookup (b.files.map source) p.1 = .ok (source x)))

def sound (ps : List Posting) :=
  (carried ∧ (∀ x ∈ b.files, Formation.established (source x) start b.seen ∧ rights start b.seen x) ∧
    ∀ p ∈ ps, supported b p) ∧
  ps.map Prod.snd = b.transfers.map Slip.transfer ∧
  separate (recordFor b ps) ∧
  ∀ i j, i ≠ j → booked ps i + booked ps j ≤ paid (fun _ => true) (b.transfers.map Slip.transfer)

theorem soundness (ok : initial b) (ps : List Posting) (e : explains (keys b) b.transfers ps) :
    sound b ps := by
  have val := (valid_iff start b.seen b.files).mpr ⟨ok.2.2.1,ok.2.2.2.1⟩
  have same := conserved _ _ _ e
  have clean : separate (ps.map Prod.snd) := same.symm ▸ ok.2.2.2.2.2.1
  refine ⟨⟨carry,?_,?_⟩,same,separate_path _ _ clean,
    fun i j ne => simultaneous _ _ _ i j ne _ _ ((exact_versions ..).mpr e)⟩
  · intro x h
    have a := claims start b.seen x ((Bool.and_eq_true ..).mp (List.all_eq_true.mp val x h)).1
    exact ⟨a.1,a.2.1⟩
  intro p m
  obtain ⟨eq,membership⟩ := item _ _ _ p e m
  refine ⟨eq,?_⟩
  rcases List.mem_cons.mp membership with main|other
  · exact .inl ⟨main,carry⟩
  obtain ⟨x,i,h⟩ := List.mem_map.mp other
  obtain ⟨a,c⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp val x i)
  have right := claims start b.seen x a
  exact .inr ⟨x,i,h,right.1,right.2.1,h ▸ (identified b.files x).mp c⟩

def solution (y : BookPointBank.Result) (v : Bool) :=
  initial b ∧ bankFacts y ∧ ∃ ps, explains (keys b) b.transfers ps ∧ sound b ps ∧ fits b.limits ps ∧
    ∃ f, history ledger105 b.seen (recordFor b ps) f ∧
      (BookPointBank.breached y (recordFor b ps) f ↔ v = true)

theorem exact (y : BookPointBank.Result) (h : BookPointBank.classified y) (v : Bool) :
    check b v = true ↔ solution b y v := by
  simp only [check,Bool.and_eq_true,ready_iff,List.any_eq_true,exact_versions,test_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,ps,e,t,a⟩
    have c := soundness b ok ps e
    exact ⟨ok,h.1,ps,e,c,t,((h.2 _ _ c.2.2.1).2.1 v).mpr a⟩
  rintro ⟨ok,_,ps,e,c,t,f⟩
  exact ⟨ok,ps,e,t,((h.2 _ _ c.2.2.1).2.1 v).mp f⟩

def matching (ps : List Posting) := explains (keys b) b.transfers ps ∧ fits b.limits ps

theorem some_answer :
    (check b true = true ∨ check b false = true) ↔ initial b ∧ ∃ ps, matching b ps := by
  simp only [check,Bool.and_eq_true,ready_iff,List.any_eq_true,exact_versions,test_iff,decide_eq_true_eq]
  constructor
  · rintro (⟨i,p,a,c,_⟩|⟨i,p,a,c,_⟩) <;> exact ⟨i,p,a,c⟩
  rintro ⟨i,p,a,c⟩
  by_cases h : verdict ledger105 b.seen (recordFor b p) = some false
  · exact .inr ⟨i,p,a,c,by rw [h]; decide⟩
  exact .inl ⟨i,p,a,c,h⟩

def review : Option (Bool × Bool) :=
  if ready b then some (check b false,check b true) else none

theorem declined : review b = none ↔ ¬ initial b := by
  rw [review,←ready_iff]
  cases ready b <;> simp

theorem impossible : review b = some (false,false) ↔ initial b ∧ ¬ ∃ ps, matching b ps := by
  have h := some_answer b
  rw [←ready_iff] at h
  rw [review,←ready_iff]
  cases a : ready b <;> cases c : check b true <;> cases d : check b false <;>
    simp [a,c,d] at h ⊢ <;> assumption

end Obligations.Audit.BookClaimReview
