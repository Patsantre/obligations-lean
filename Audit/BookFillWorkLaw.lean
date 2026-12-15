import Audit.BookFillWorkRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookElection (Act)
variable {P : Type} [DecidableEq P]
variable (job : WorkCase P) (t : BookReadings.Terms) (r : Profile)
local notation "F" => job.file
local notation "C" => job.contract
local notation "H" => job.hearing
local notation "I" => job.incident
local notation "Q" => job.quote
local notation "J" => workBlock P
local notation "S" => workSource job
variable (y : (workBlock P).values)
local notation "A" => BookWork.lossBy F Q job.spot job.method
set_option maxHeartbeats 1500000

def coverResult :=
  if job.method == .deal then
    (y .cover) .current = .error .replacementExists ∧
    (y .cover) (.deals true) = .ok ⟨1,1,0,job.file.amount,job.quote.fee,0,
      BookWork.lossBy F Q job.spot .deal,0⟩
  else (y .cover) .current = .ok ⟨1,0,1,job.file.amount,job.spot,0,
      BookWork.lossBy F Q job.spot .current,0⟩

theorem cover_result (ok : WorkOK job) (h : Block.solved t r J S y) :
    coverResult job y := by
  obtain ⟨a,b,wa,wb,invalid,deal,spot,_⟩ :=
    BookWork.cover_read F C H I Q job.spot ok.delay.1 ok.same ok.liable
  have same := Block.cell_unique t r J S (work_valid job t r ok)
  unfold coverResult
  split
  · next e =>
      have eq : y .cover = a := by
        apply same .cover (h .cover)
        change Witness (CoverPriceConsistency.model String P) (BookWork.coverAt F C H I Q job.spot (job.method == .deal)) a
        rw [e]
        exact wa
      rw [eq]
      exact ⟨invalid,deal true⟩
  · next e =>
      have eq : y .cover = b := by
        apply same .cover (h .cover)
        change Witness (CoverPriceConsistency.model String P) (BookWork.coverAt F C H I Q job.spot (job.method == .deal)) b
        rw [Bool.eq_false_iff.mpr e]
        exact wb
      rw [eq]
      exact spot

def workConclusions :=
  coverResult job y ∧
  y .choice = some (BookElection.pair F).substitute ∧
  y .substitute = some (BookElection.pair F).main ∧
  y .court = BookElection.accrued F H job.record job.day ∧
  (∀ p, (y .retained).2 (job.file.seller,job.file.buyer,p) ↔
    p = (BookElection.pair F).substitute ∧ (BookElection.hearing F H).BasisForCoercion) ∧
  (y .route).1.status = .stillPossible ∧ (y .route).2.status = .unaffected ∧
  BookWork.mayRefuse F C H job.blocked (BookWork.moment F 3) = .ok (decide ((y .delay).1 ≤ 1)) ∧
  (y .expense).additionalCost = BookWork.expense F Q ∧
  (y .extra).1.primary + job.flow.paid = A ∧
  (y .extra).1.againstAdditional = min (y .extra).1.primary job.called ∧
  (y .priority).claims.total + job.flow.paid = job.flow.seniorDebt + A

theorem work_read (ok : WorkOK job) (h : Block.solved t r J S y) :
    workConclusions job y := by
  have same := Block.cell_unique t r J S (work_valid job t r ok)
  have pick := BookElection.fixes F (BookElection.pair F).substitute (Or.inr rfl)
  have court := (BookElection.judgment_exact F H job.record job.day ok.hearingDay _).mpr rfl
  obtain ⟨offers,wo,rights⟩ := BookWork.retained F C H I ok.delay.1 ok.same
  obtain ⟨_,u,v,wr,possible,unaffected,_⟩ := (BookWork.route_exact F C job.issuer job.route).mpr ok.possible
  obtain ⟨_,early,_,⟨d,wd,_,denied⟩,_⟩ := (BookWork.delay_exact F C H job.blocked _).mpr ⟨ok.delay,rfl⟩
  obtain ⟨e,we,_,cost,_⟩ := (BookWork.cost_exact F C H I Q ok.delay.1 ok.same ok.liable _).mpr rfl
  obtain ⟨_,⟨_,p,wp,_,_,_,total⟩,pos,w,_,primary,other,_,sum,_⟩ :=
    (BookWork.recovery_exact F H job.flow job.called _ _).mpr ⟨ok.paid,rfl,rfl⟩
  unfold workConclusions
  rw [same .retained (h .retained) wo,same .route (h .route) wr,same .delay (h .delay) wd,
      same .expense (h .expense) we,same .extra (h .extra) w,same .priority (h .priority) wp]
  rw [denied] at early
  exact ⟨cover_result job t r y ok h,same .choice (h .choice) pick.1,same .substitute (h .substitute) (BookElection.compare F).1,
    same .court (h .court) court.2.2.2.1,rights,possible,unaffected,early,cost,
    by change pos.primary + _ = _; rw [primary]; exact sum,
    by change pos.againstAdditional = min pos.primary _; rw [primary]; exact other,total⟩

end Obligations.Audit.BookFill
