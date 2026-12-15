import Audit.BookSettledSupply
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
variable (court : PostedPayments String Party)
local notation "B" => court
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable {K : Type} [DecidableEq K] (grp : Block K) (src : grp.Source)
variable (endFile : Finale Party) (last : LastGroup grp)
local notation "S" => closeRows endFile grp last
local notation "T" => Block.add grp src S


local notation "A" => withBank bank gap T
local notation "J" => withTitle p d m onDay cut g acct A
local notation "Y" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (datedBond p hearing out pool cash onDay (withoutResale p b cut d m J)))))
local notation "D" => rest terms Y
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D
set_option maxHeartbeats 1500000
theorem empty_static : staticRows Y := by
  unfold plus withCharges withOffset withActor datedBond withoutResale withTitle withBank Block.add closeRows
  repeat' apply static_add
  all_goals try exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; cases i <;> exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; cases i <;> exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  intro i h
  exact ⟨fun _ _ => rfl,fun _ => rfl⟩

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem empty_works (ok : BookSanctions.valid q)
    (ord : b ≤ a) (cap : b ≤ principal p) (base : aligned p q b)
    (prior : matchesLast p out b) (posted : matchesLast p court b)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (balance : out.file.balances onDay = .ok pool)
    (actual : Surety.Distribution)
    (paidOut : pool.distribute cash (choose q.reading terms .priority) = .ok actual)
    (act : actorOK q u) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) (doc : sameDocument p d m cut g)
    (legal : grp.valid terms q.reading src) (endOK : FinalOK endFile q.reading)
    (allowed : BookSanctions.allowed q x) (bankTest : bankOK bank gap = true) :
    works R (BookColumns.plan R W) (histories cut day) q.reading := by
  obtain ⟨answers,computed⟩ := Block.exists_solution _ _ _ _ legal
  rw [all_paragraphs (location p cut day D)]
  apply (sixteen_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok ord posted act fault).mpr
  refine ⟨base,same,fun files => ?_⟩
  obtain ⟨y,possible⟩ := (bankOK_exact bank gap q.reading).mp bankTest
  obtain ⟨z,paid⟩ := (BookSanctions.extend q ok x).mpr allowed
  obtain ⟨v,hv⟩ := DefaultInterestConsistency.interest_realizable _ ok.1
  have good := final_valid endFile terms q.reading endOK
  obtain ⟨answer,ha⟩ := final_exists endFile terms q.reading good
  let summary := summaryOf B cut day files
  have bounds := (range cut day amount summary _).mp
    (endpoints cut day amount summary (summary_ok B cut day files).2).1
  let report := finalReport endFile answer
  let t0 := bankTail (V := grp.extend (FinalValue endFile)) y (grp.append answers report)
  let o := fullRecord p b other c a (lo amount summary) (extras q x v
    (output z (episodeTail q (saleTail (some actual)
      (extendIV p b cut d m (titleTail p d m onDay cut g acct t0))))))
  have done := close_all endFile terms q.reading grp files last good answer ha o (fun _ => rfl)
  let t := bankTail (V := grp.extend (FinalValue endFile)) y (grp.append answers report)
  let tt := titleTail p d m onDay cut g acct t
  let ti := extendIV p b cut d m tt
  have rb := (grp.ready_all terms files q.reading src S legal).mpr done.1
  have fb := (grp.fit_all terms files q.reading src o S).mpr ⟨computed,done.2⟩
  have ra := (bank_all_ready terms files q.reading bank gap T).mpr rb
  have fa := (bank_all_fit terms files q.reading bank gap o T).mpr ⟨possible,fb⟩
  have rj := (title_all_ready p terms files d m onDay cut q.reading g acct A valid).mpr ra
  have fj := (title_all_fit p terms files d m onDay cut q.reading g acct o A deal valid rfl).mpr
    ⟨⟨doc,rfl⟩,fa⟩
  have ri := (silent_ready p q terms files b cut onDay d m J deal).mpr rj
  have fi := silent_fit p q terms files b cut onDay d m J deal cap o rfl rfl fj
  refine ⟨dated_ready _ _ _ _ _ _ _ _ _ _ ri,_,bounds,z,v,saleTail (some actual) ti,paid,hv,?_⟩
  exact dated_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual prior bondOK balance paidOut rfl fi

end Obligations.Audit.BookFill
