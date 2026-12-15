import Audit.TransferRunProof
import Audit.PaymentPrefix

namespace Obligations.Audit.TransferRun
open ClaimTransfer Priority TransferPriority TransferDelta TransferReplay
open Surety (Moment)
variable {P : Type} [DecidableEq P]

theorem normalized (c : Contest P) (t u : Moment) (le : u.before t = false)
    (a b : List (Wire P)) (ha : raw c t = .ok a) (hb : raw c u = .ok b) :
    ∃ tail, b = a ++ tail := by
  unfold raw at ha hb
  apply PaymentPrefix.initial a b
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ ha)
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hb)
  · intro x m
    obtain ⟨mem,id,limit,start⟩ := (VisiblePayments.exact _ _ _ _ _ _ ha x).mp m
    apply (VisiblePayments.exact _ _ _ _ _ _ hb x).mpr
    refine ⟨mem,id,?_,start⟩
    simp [Moment.before] at limit le ⊢
    omega
  intro x mx y my earlier
  have limit := ((VisiblePayments.exact _ _ _ _ _ _ ha x).mp mx).2.2.1
  obtain ⟨mem,id,_,start⟩ := (VisiblePayments.exact _ _ _ _ _ _ hb y).mp my
  apply (VisiblePayments.exact _ _ _ _ _ _ ha y).mpr
  refine ⟨mem,id,?_,start⟩
  simp [Moment.before] at limit earlier ⊢
  omega

theorem longer (k : Case P) (seen t u : Moment) (x y : Book P)
    (order : u.before t = false) (left : archive k t seen = .ok x)
    (right : archive k u seen = .ok y) :
    x.title = y.title ∧ x.start = y.start ∧ ∃ more, y.lines = x.lines ++ more :=
  extend _ _ _ _ _ _ _ ((run_iff ..).mp left) ((run_iff ..).mp right)
    (normalized _ _ _ order)

theorem covered (c : Contest P) (w : Wire P) (stop seen : Moment) (b : Book P)
    (ok : follows c w stop seen b) (v : Wire P) :
    v ∈ b.lines.map Line.wire ↔ v ∈ c.original ∧ v.right = c.bundle.link.origin.target.duty ∧
      w.time.before v.time = true ∧ stop.before v.time = false := by
  obtain ⟨_,_,est,ws,rows,_,_,proof,_⟩ := ok
  have clock := est.1.2.2.1
  rw [(accounts _ _ _ _ _ _ _ proof).1,suffix,List.mem_filter]
  unfold raw at rows
  rw [VisiblePayments.exact _ _ _ _ _ _ rows v]
  constructor
  · rintro ⟨⟨old,right,limit,_⟩,after⟩
    exact ⟨old,right,after,limit⟩
  rintro ⟨old,right,after,limit⟩
  refine ⟨⟨old,right,limit,Or.inl ?_⟩,after⟩
  change c.bundle.link.origin.arose.before v.time = true
  simp [Moment.before] at clock after ⊢
  omega

theorem sorted (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (ws : List (Wire P)) (ls : List (Line P))
    (ok : path c seen g prev a ws ls) :
    PaymentPrefix.sorted (ls.map Line.wire) ∧
      ∀ v ∈ ls.map Line.wire, prev.before v.time = true := by
  induction ws generalizing prev a ls with
  | nil => cases ls <;> simp_all [path,PaymentPrefix.sorted]
  | cons w ws ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨⟨time,wire,_⟩,rest⟩ := ok
      obtain ⟨so,earlier⟩ := ih _ _ _ rest
      rw [List.map,wire]
      refine ⟨⟨earlier,so⟩,?_⟩
      intro v m
      rcases List.mem_cons.mp m with rfl|e
      · exact time
      exact PaymentPrefix.earlier _ _ _ time (earlier _ e)

theorem noHindsight (k : Case P) (stop seen : Moment)
    (d : List (DebtorFinding String P)) (f : List (Knowledge String P))
    (late : ∀ a ∈ d, seen.before a.knownOn = true)
    (later : ∀ a ∈ f, seen.before a.provedOn = true) :
    archive (TransferArchive.add k d f) stop seen = archive k stop seen := by
  unfold archive
  rw [TransferArchive.material_unchanged k seen d f late later]
  rfl

theorem originalOnly (c : Contest P) (w : Wire P) (stop seen : Moment) (b : Book P)
    (ok : run c w stop seen = .ok b) (v : Wire P) (mem : v ∈ c.original)
    (right : v.right = c.bundle.link.origin.target.duty)
    (start : v.time.before c.bundle.link.origin.arose = false)
    (limit : stop.before v.time = false) : authentic v v = true := by
  have good := ((run_iff ..).mp ok).2.2.1.2
  unfold clean at good
  simpa [right,start,limit] using (List.all_eq_true.mp good v mem)

end Obligations.Audit.TransferRun
