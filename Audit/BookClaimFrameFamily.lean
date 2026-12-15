import Audit.BookClaimFrameJoint
namespace Obligations.Audit.BookClaimFrameFamily
open BookClaimFrameJoint (paired)
open BookClaimFramePair (Version)
open BookClaimFrameOriginal (native amounts keep)
open BookSameData (Expenses bill minorFile)
open BookAfterCut (payments9 early)
open BookFilingFamily (Core)
open BookEditionsTests (points)
open BookClaimExposure (paid audited)
open BookClaimRevisedEvidence (matchesAt match_iff)
open BookClaimCausation (add distribution)
open BookShareHistory (Row)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

structure Request where
  amount : Nat
  share : Nat
  bank : Nat
  principal : Nat

def row (q : Request) := add q.amount q.share
def consistent (e : Expenses) (q : Request) :=
  q.amount ≤ 450 ∧ BookClaimRevision.net e q.amount q.share q.bank q.principal

variable (e : Expenses) (xs : List Row) (zs : List BookBeneficiary.Point)
variable (d : BookClaimPortions.Case) (closed : Bool) (rs : List Request)

def revision (core : Core) (a : Version) (q : Request) :=
  core.schedule (450-q.amount) 420 = q.share ∧
  matchesAt e q.amount core.schedule q.bank q.principal ∧
  ∃ b : Version, b.schedule = core.schedule ∧ b.amount = q.amount ∧ b.costs = e ∧
    b.bank = q.bank ∧ b.principal = q.principal ∧ paired a b

def family :=
  ∃ (core : Core) (a : Version),
    audited e (rs.map row ++ xs) zs d closed core ∧
    a.schedule = core.schedule ∧ a.amount = 400 ∧ a.costs = e ∧
    a.bank = core.guarantor ∧ a.principal = core.principal ∧
    (∃ o, native minorFile a.schedule e a.bank a.principal o) ∧
    ∀ q ∈ rs, revision e core a q

theorem family105 :
    family e xs zs d closed rs ↔
    BookClaimPrecision.joint e (rs.map row ++ xs) zs d closed ∧ ∀ q ∈ rs, consistent e q := by
  constructor
  · rintro ⟨core,a,hit,_,_,_,_,_,_,all⟩
    refine ⟨(BookClaimExposure.joint105 ..).mp ⟨core,hit⟩,?_⟩
    intro q h
    obtain ⟨eq,ok,b,_,bn,_⟩ := all q h
    have valid := (BookClaimCause.state _ _ _ _ hit.1).1
    have net := (BookClaimRevisedCosts.costs _ _ valid _ _ _).mp ((match_iff ..).mp ok)
    simp only [distribution,eq,BookBeneficiary.assigned] at net
    exact ⟨bn ▸ b.bounded,net⟩
  rintro ⟨yes,net⟩
  obtain ⟨core,hit⟩ := (BookClaimExposure.joint105 ..).mpr yes
  obtain ⟨valid,records,_⟩ := BookClaimCause.state _ _ _ _ hit.1
  obtain ⟨seed,source⟩ := hit.1.2
  have original : native minorFile core.schedule e core.guarantor core.principal seed := source
  let a : Version := ⟨core.schedule,400,e,core.guarantor,core.principal,by decide,valid,
    amounts _ _ _ _ _ valid seed original payments9 early⟩
  refine ⟨core,a,hit,rfl,rfl,rfl,rfl,rfl,⟨seed,original⟩,?_⟩
  intro q h
  obtain ⟨le,charges⟩ := net q h
  have bound := records (row q) (List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _
    (List.mem_map.mpr ⟨q,h,rfl⟩)))
  have eq : core.schedule (450-q.amount) 420 = q.share := Nat.le_antisymm bound.2 bound.1
  have ok : BookClaimRevisedCosts.accepted core.schedule q.amount e q.bank q.principal := by
    rw [BookClaimRevisedCosts.costs _ _ valid]
    simp only [distribution,eq,BookBeneficiary.assigned]
    exact charges
  let b : Version := ⟨core.schedule,q.amount,e,q.bank,q.principal,le,valid,ok⟩
  refine ⟨eq,(match_iff ..).mpr ok,b,rfl,rfl,rfl,rfl,rfl,⟨seed,original⟩,?_⟩
  intro o old
  have prior : a.has o := keep _ _ _ _ _ valid o old payments9 early
  refine ⟨prior,b.write o,BookClaimFramePair.replace a b o prior,BookClaimFramePair.costsOnly a b o prior,
    BookClaimFramePair.allViews a b o prior,BookClaimFramePair.align a b o prior,
    BookClaimFramePair.undo a b o prior,?_,fun x hx off => (BookClaimFramePair.unique a b o x prior hx off).1⟩
  rw [BookClaimFramePair.identical a b o prior]
  change (400 = q.amount ∧ core.schedule (450-400) 420 = core.schedule (450-q.amount) 420) ↔ q.amount = 400
  exact ⟨fun k => k.1.symm,fun k => ⟨k.symm,by rw [k]⟩⟩

def check (requests : List Request) :=
  requests.all (fun q => decide (q.amount ≤ 450 ∧ q.bank = 450-q.amount-q.share+3 ∧
    q.principal = q.share+7)) &&
  BookShareHistory.check 450 (requests.map row ++ BookShareHistory.entries points)

theorem check_iff : check rs = true ↔ family bill [] points paid true rs := by
  obtain ⟨⟨prev,_,fees⟩,ok⟩ := (BookClaimPrecision.joint105 ..).mp BookClaimExposure.paid105
  rw [family105,BookClaimPrecision.joint105,and_iff_left ok]
  have each (q : Request) : consistent bill q ↔ q.amount ≤ 450 ∧
      q.bank = 450-q.amount-q.share+3 ∧ q.principal = q.share+7 := by
    change (q.amount ≤ 450 ∧ ∃ i j, some 3 = some i ∧ some 7 = some j ∧
      q.bank = 450-q.amount-q.share+i ∧ q.principal = q.share+j) ↔ _
    simp
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_iff,each,
    BookAcrossPayments.background,and_iff_right prev,and_iff_left fees,List.append_nil]
  exact and_comm

def sample (n p : Nat) : Request := ⟨n,p,450-n-p+3,p+7⟩

theorem witness105 :
    family bill [] points paid true [sample 400 35,sample 0 420,sample 399 36] ∧
    family bill [] points paid true [sample 398 35] ∧
    ¬ family bill [] points paid true [sample 399 36,sample 398 35] := by
  rw [←check_iff,←check_iff,←check_iff]
  decide

end Obligations.Audit.BookClaimFrameFamily
