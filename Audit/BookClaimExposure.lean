import Audit.BookClaimCause
namespace Obligations.Audit.BookClaimExposure
open BookClaimSecurity BookClaimCause BookClaimPrecision BookClaimScale
open BookClaimPortions BookClaimJournal BookClaimDivision
open BookSameData (Expenses bill)
open BookBeneficiary (Point)
open BookFilingFamily (Core)
open BookEditionsTests (points)
open BookClaimSeriesTests (two equal)
open IndependentGuarantee.BeneficiaryLiability (allocate)
open BookUnified (ledger105)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List Point)
variable (d : Case) (closed : Bool)

def consequence (f : BookShareHistory.Schedule) (y : Bank) :=
  agrees y ∧ ∀ r x,
    let s := divide f r closed
    evaluate (anyway r closed) (some s) x =
      .ok (s,some (y .cover).2,s.bank,s.principal+x) ∧
    s.bank + (s.principal+x) = loss r closed + x ∧ s.bank ≤ (y .cover).2 ∧
    (allocate ⟨(y .cover).2,420,0⟩ (loss r closed) (some (divide f .recorded closed)) =
       .ok (divide f .recorded closed) ↔ r = .recorded ∨ closed = false)

theorem account (f : BookShareHistory.Schedule) (h : BookShareHistory.legal 450 f)
    (y : Bank) (a : source y) : consequence closed f y := by
  have hit := BookClaimSecurity.extract y a
  refine ⟨hit,?_⟩
  intro r x
  rw [hit.2.2.2.2.2.1]
  obtain ⟨u,v,w⟩ := settled f h r closed x
  exact ⟨u,v,w,reuse f h r closed⟩

def audited (core : Core) :=
  BookClaimSeries.uniform e xs zs core ∧ accepted d ∧
  BookBeneficiary.check (BookBeneficiary.anchors 450 50 zs) = true ∧
  (∀ y, source y → consequence closed core.schedule y) ∧
  ∃ y, source y ∧ ∃ k, 0 < k ∧ ∃ ls, journal d k ls ∧
    checked (scale k (opening d)) (d.rows.map (magnify k)) ls ∧
    balanced (scale k (opening d)) (d.rows.map (magnify k)) ls ∧
    (breach y k d ls ↔ closed = true)

theorem joint105 : (∃ core, audited e xs zs d closed core) ↔
    BookClaimPrecision.joint e xs zs d closed := by
  constructor
  · rintro ⟨core,u,ok,_,test,y,a,k,pos,ls,h,w,b,eq⟩
    exact ⟨core,u,ok,y,(test y a).1.1,k,pos,ls,h,w,b,eq⟩
  intro good
  obtain ⟨_,ok,kn,ans⟩ := (BookClaimPrecision.joint105 ..).mp good
  obtain ⟨core,u,_⟩ := good
  obtain ⟨legal,_,valid⟩ := state e xs zs core u
  refine ⟨core,u,ok,valid,account closed core.schedule legal,?_⟩
  obtain ⟨_,_,all⟩ := u.2
  obtain ⟨_,_,_,fields⟩ := all _ (BookFilingIdentity.totalChoice 0) _ BookAfterCut.early
  obtain ⟨⟨ext,_⟩,_⟩ := fields []
  obtain ⟨pos,ls,h⟩ := (BookClaimScale.complete (opening d) d.rows).mp kn
  exact ⟨_,ext.1.1.1.2.1,unit d,pos,ls,h,certify _ _ _ h,conservation _ _ _ h,
    (criterion d _ ext.2.1 _ _ h).trans (ans ls h)⟩

def kept (r : Reading) :=
  ∃ core, audited e xs zs d closed core ∧
    allocate ⟨30,420,0⟩ (loss r closed) (some (divide core.schedule .recorded closed)) =
      .ok (divide core.schedule .recorded closed)

theorem kept_iff (r : Reading) :
    kept e xs zs d closed r ↔ BookClaimPrecision.joint e xs zs d closed ∧
      (r = .recorded ∨ closed = false) := by
  constructor
  · rintro ⟨core,a,m⟩
    exact ⟨(joint105 ..).mp ⟨core,a⟩,(reuse _ (state _ _ _ _ a.1).1 r closed).mp m⟩
  rintro ⟨h,ok⟩
  obtain ⟨core,a⟩ := (joint105 ..).mpr h
  exact ⟨core,a,(reuse _ (state _ _ _ _ a.1).1 r closed).mpr ok⟩

def paid := two 39 351 equal equal
theorem paid105 : BookClaimPrecision.joint bill [] points paid true := by
  have ok : accepted paid := (prepared_iff ..).mp rfl
  have h : journal paid 1 [⟨⟨29,10⟩,0⟩,⟨⟨261,90⟩,0⟩] := (run_iff ..).mp rfl
  have kn := necessary _ _ _ _ h
  refine (BookClaimPrecision.joint105 ..).mpr ⟨BookAcrossPayments.bg,ok,kn,?_⟩
  intro ms g
  apply (stable _ _ _ _ _ _ ((BookClaimScale.complete ..).mp kn).1 (by decide : 0 < 1) g h).trans
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem witness105 :
    kept bill [] points splitCase false .noCallIfPaid ∧
    kept bill [] points paid true .recorded ∧
    ¬ kept bill [] points paid true .noCallIfPaid ∧
    ∃ core, audited bill [] points paid true core ∧
      divide core.schedule .recorded true = ⟨15,35,0⟩ ∧
      divide core.schedule .noCallIfPaid true = ⟨30,420,0⟩ ∧
      ¬ BookBeneficiary.consistent 450 450 [⟨420,35⟩] (core.schedule 450) := by
  refine ⟨(kept_iff ..).mpr ⟨BookClaimPrecision.witness105.1,.inr rfl⟩,
    (kept_iff ..).mpr ⟨paid105,.inl rfl⟩,?_,?_⟩
  · intro bad
    have no := ((kept_iff ..).mp bad).2
    cases no <;> contradiction
  obtain ⟨core,a⟩ := (joint105 ..).mpr paid105
  obtain ⟨legal,records,_⟩ := state _ _ _ _ a.1
  have eq : core.schedule 50 420 = 35 := by
    have atEnd := records ⟨50,420,35,35⟩ (by simp [points,BookShareHistory.entries])
    exact Nat.le_antisymm atEnd.2 atEnd.1
  refine ⟨core,a,?_,?_,?_⟩
  · change BookBeneficiary.assigned 50 (core.schedule 50 420) = _
    rw [eq]; rfl
  · change BookBeneficiary.assigned 450 (core.schedule 450 420) = _
    rw [full _ legal 420 (by decide)]; rfl
  rw [conflict _ legal 420 35 (by decide)]
  decide

end Obligations.Audit.BookClaimExposure
