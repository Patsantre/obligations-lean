import Audit.BookInside
namespace Obligations.Audit.BookInsideCase
open BookDoubt BookSameData
open BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion
variable (z : BookSameData.Facts)
local notation "Mode" => BookCoercion.Reading.author
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  revised (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (job Mode))

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment

local notation "F" => finish z.part z.objected z.intact z.yes z.seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T

local notation "S" => withTitle limited z.sale provedIV 5 endDate enteredIV z.acct A
local notation "Cells" => (plus limited 1500 z.other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 z.sale) both z.cash (withIV limited 1500 endDate z.sale provedIV S))))))
local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "Work" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))



variable (e : Expenses) (u v : Nat) (f : Choice)
def checks (o : Output) :=
  (fullFields Mode z.part z.objected z.intact z.yes z.seq delta o ∧ (Work) o .court = (0 : Nat)) ∧
    BookAnnex.agrees (bankAt o) e.g delta e.x e.y e.a e.b u v

def aligned :=
  ∃ data picks, ∀ t : BookSameData.View z,
    BookInside.certified limited (ledger z) 1500 1500 z.other endDate t.day t.amount Terms₀ sarbash
      Cells data picks f (checks z delta e u v)

theorem bindAll (start : BookSameData.View z)
    (h : ∀ t : BookSameData.View z, BookSameData.full t e delta u v f) :
    aligned z delta e u v f := by
  have fixed : staticRows Cells := all_static limited Q 1500 z.other c cappedOut endDate (some 16) 40 staff
    (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct BookBankGap.actual (some delta)
    K C F (till_last groupCase counter)
  have net := (BookDoubt.match_iff _ _ _ _ _ _ _ _ _ e.eq).mp (h start).2.2
  have proof (xs : Journal) (o : Output) (g : allFit Terms₀ xs sarbash Cells o) :
      checks z delta e u v o := by
    have ok := revisedFields Mode z.part z.objected z.intact z.yes z.seq delta z.other z.cash
      z.sale z.acct xs o g
    exact ⟨⟨ok,ok.1.2.2.2.1.1⟩,BookAnnex.combine ok.1.1 net⟩
  exact (BookInside.family limited (ledger z) 1500 1500 z.other endDate Terms₀ sarbash Cells
    (fun t : BookSameData.View z => t.day) (fun t => t.amount) start (by decide) fixed
    f (checks z delta e u v) proof).mp (fun t => (h t).1)


open BookBeneficiary (Point)
open BookShareHistory (Row bank)
variable (xs : List Row) (zs : List Point)

def linked (q : Requests z) (s : BookShareHistory.Schedule) (g : Choice) (l m : Nat) :=
  BookSameData.together q e xs zs s g l m ∧ aligned z (bank s) e l m g

theorem same105 (start : BookSameData.View z) (q : Requests z)
    (s : BookShareHistory.Schedule) :
    linked z e xs zs q s f u v ↔ BookSameData.together q e xs zs s f u v :=
  ⟨And.left,fun h => ⟨h,bindAll z (bank s) e u v f start h.2.2.2.2⟩⟩

theorem decision105 (start : BookSameData.View z) (ts : Batch z) :
    decision ts e xs zs = true ↔
      (∀ x ∈ xs ++ BookShareHistory.entries zs, BookShareHistory.bounded 450 x) ∧
        ∃ s g l m, linked z e xs zs (requested ts) s g l m := by
  rw [BookSameData.decision105 start,feasible]
  refine and_congr Iff.rfl (exists_congr fun s => exists_congr fun g =>
    exists_congr fun l => exists_congr fun m => ?_)
  exact (same105 z e l m g xs zs start (requested ts) s).symm

def model (start : BookSameData.View z) :=
  { BookSameData.model start e xs zs with
    possible := fun _ (o : BookSameData.Result) => linked z e xs zs (fun _ _ _ => False) o.share o.choose o.guarantor o.principal }

theorem joint105 (start : BookSameData.View z) :
    JointlyRealizable (model z e xs zs start) := by
  intro a h
  obtain ⟨o,p,t⟩ := BookSameData.all105 start e xs zs a h
  exact ⟨o,(same105 z e _ _ _ xs zs start _ _).mpr p,t⟩

theorem example105 (n m : Nat) :
    (∃ s g, linked minorFile bill [] [⟨410,25⟩,⟨420,35⟩] (requested (request n m)) s g 18 42) ↔
      n ≤ 500 ∧ n = m := by
  rw [←BookSameData.sample]
  constructor
  · rintro ⟨s,g,h⟩
    exact ⟨s,g,18,42,h.1⟩
  rintro ⟨s,g,l,k,h⟩
  obtain ⟨_,rfl,rfl⟩ := fixedAward _ _ _ _ _ h
  exact ⟨s,g,(same105 _ _ _ _ _ _ _ firstDay _ _).mpr h⟩

end Obligations.Audit.BookInsideCase
