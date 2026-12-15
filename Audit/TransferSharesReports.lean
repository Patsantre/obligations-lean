import Audit.TransferSharesClaims

namespace Obligations.Audit.TransferSharesJoint
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferShares
open TransferContinuation (Plan Result chain)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

def corresponding : List EntryResult → List (String × Risk String P) → Prop
  | [],[] => True
  | r::rs,(id,x)::xs =>
    r.id = id ∧ r.paid = x.amountPaid ∧ r.seller + r.buyer ≤ r.recognized ∧
    r.recognized ≤ x.amountPaid ∧ corresponding rs xs
  | _,_ => False

theorem consistent (h : History P) (o : Output P) (ok : certified h o) :
    corresponding h.book.disputed (project h o).risks := by
  obtain ⟨acc,w⟩ := ok
  rw [model,DatedRegistry.exact,ParagraphSources.Applications.dated_iff] at w
  have aux (vs : List (Wire P)) (rs : List EntryResult)
      (trace : sameRows h vs rs) (sub : ∀ v ∈ vs, v ∈ rows h) :
      corresponding rs (vs.map fun v => (v.id,o.assessment v)) := by
    induction vs generalizing rs with
    | nil => cases rs <;> first | trivial | contradiction
    | cons v vs ih =>
      cases rs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨⟨id,cashEq,cap,bound,_⟩,rest⟩ := trace
        have gross : (o.assessment v).amountPaid = (cash v).quantity :=
          (w.1.2.2 v (sub v (.head _))).2.2.2
        have eq := cashEq.symm.trans gross.symm
        exact ⟨id.symm,eq,bound,by rw [← eq]; exact cap,ih rs rest (fun y m => sub y (.tail _ m))⟩
  exact aux _ _ (allRows h acc) (fun _ m => m)

theorem report (q : Request P) (v : Verdict P) (ok : evaluate q = .ok v) :
    corresponding v.book.disputed v.risks ∧
    v.book.result.retained + v.book.result.acquired + v.book.result.performance +
      v.book.result.identity = q.src.contest.bundle.link.origin.principal ∧
    ∀ x y, x ≠ y → ∀ a b nx ny, v.demand x a → v.demand y b →
      a.requested = .perform nx → b.requested = .perform ny →
      nx + ny + v.book.result.performance + v.book.result.identity =
        q.src.contest.bundle.link.origin.principal := by
  obtain ⟨b,o,cert,rfl⟩ := (exact ..).mp ok
  exact ⟨consistent _ _ cert,(TransferShares.conserved _ _ _ _ _ _ cert.1).1,
    demandsBound _ _ cert⟩

theorem incomplete (q : Request P) (ids : List String)
    (ok : evaluate q = .error (.incomplete ids)) :
    ∃ b, accepted (prepare q b) ∧ ¬ (∃ o, certified (prepare q b) o) ∧
      ∀ id, id ∈ ids ↔ ∃ v ∈ rows (prepare q b), v.id = id ∧
        ¬ ∃ x, risk (prepare q b) v = .ok (some x) := by
  unfold evaluate at ok
  split at ok
  · cases ok
  rename_i b old
  dsimp only at ok
  split at ok
  · contradiction
  rename_i bad
  cases ok
  refine ⟨b,old,fun w => bad ((certificate _).mp w).2,?_⟩
  intro id
  rw [List.mem_map]
  apply exists_congr
  intro v
  rw [List.mem_filter]
  cases risk (prepare q b) v with
  | error => simp [Except.toOption,Option.join]
  | ok x => cases x <;> simp [Except.toOption,Option.join]

end Obligations.Audit.TransferSharesJoint
