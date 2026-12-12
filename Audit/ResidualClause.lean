import Audit.ResidualArchive

namespace Obligations.Audit.ResidualClause
open Consistency Composition Damages CourtOffsetConsistency CourtCappedAward CourtAwardEvidence
open CourtAwardParagraphs AwardCredits ResidualAward ResidualArchive LiabilityCapConsistency
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)
open Surety (Moment)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (cut known : Moment)

/-- Извлекаем только факты, для которых доказана применимость
локальной модели гл. 5 § 9. Отсутствие результата не решает спор. -/
def extract : Option (History K P) :=
  match f.limit,f.limitTerms with
  | .full,some ⟨ref,some law,some c⟩ =>
    if ref = f.ref ∧ cut.before c.agreed = false ∧ c.agreed.before f.ref.occurred = true then
      match law.ceiling,c.adhesion.atTime known,c.consumerCreditor.atTime known,
        c.intentRecordClosed,c.intentionalBreach.atTime known,c.otherBar.atTime known with
      | some cap,some a,some b,none,some intent,some false => some ⟨f,law,c,cap,a,b,intent⟩
      | _,_,_,_,_,_ => none
    else none
  | _,_ => none

theorem extract_iff (v : History K P) :
    extract f cut known = some v ↔
      v.file = f ∧ (LiabilityCapConsistency.model K P).admissible ⟨v,cut,known,()⟩ := by
  constructor
  · intro found
    unfold extract at found
    split at found
    · rename_i ref law c mode entry
      split at found
      · rename_i checks
        obtain ⟨rfl,clock,early⟩ := checks
        split at found
        · rename_i cap a b intent amount adhesion consumer closed breach bar
          cases found
          exact ⟨rfl,mode,entry,amount,clock,early,adhesion,consumer,closed,breach,bar⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨rfl,mode,entry,amount,clock,early,adhesion,consumer,closed,breach,bar⟩
    change v.file.limitTerms = some ⟨v.file.ref,some v.statute,some v.clause⟩ at entry
    dsimp only at mode amount clock early adhesion consumer closed breach bar
    simp [extract,mode,entry,amount,clock,early,adhesion,consumer,closed,breach,bar]

variable (h : Hearing K P) (terms : TariffFile K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P))

theorem assessed (ok : Linked h terms f r s rows)
    (found : extract s.ledger.file s.cut s.known = some v) (n : Nat) :
    let z := min (s.ledger.loss.net-n) (effectiveCeiling v)
    let out := state rows n z
    measure s.ledger.file s.cut s.known (s.ledger.loss.net-n) = .ok z ∧
    Trace s.cut s.known (due n z) rows out ∧
    ∃ status action, Witness (LiabilityCapConsistency.model K P) ⟨v,s.cut,s.known,()⟩ (status,action) ∧
      action (s.ledger.loss.net-n) = z ∧
      (out.due.first,out.due.second) = shares n s.ledger.loss.net (effectiveCeiling v)
        (sumCredits rows .paidPenalty) (sumCredits rows .paidDamages) ∧
      Balances h s n out := by
  intro z out
  obtain ⟨file,valid⟩ := (extract_iff ..).mp found
  have bound : measure s.ledger.file s.cut s.known (s.ledger.loss.net-n) = .ok z := by
    apply same
    have read := amount_result v (s.ledger.loss.net-n) s.cut s.known valid
    rw [file] at read
    exact read
  have clock : s.known.before s.cut = false := ((facts_exact ..).mp ok.facts).2.1
  obtain ⟨⟨status,action⟩,w⟩ := limit_realizable _ valid
  refine ⟨bound,(trace_iff _ _ clock ..).mpr rfl,status,action,w,congrFun w.1.2.1 _,?_,
    transfer _ _ _ _ _ _ ok _ _ bound⟩
  dsimp only [out,state]
  rw [run_exact]
  rfl

theorem registered (ok : Linked h terms f r s rows)
    (found : extract s.ledger.file s.cut s.known = some v) :
    ∃ b : Basis h (ResidualArchive.cut s), ∀ n,
      let z := min (s.ledger.loss.net-n) (effectiveCeiling v)
      let out := state rows n z
      supports b n (out.due.first,out.due.second) := by
  obtain ⟨file,valid⟩ := (extract_iff ..).mp found
  let b : Basis h (ResidualArchive.cut s) :=
    .clause (ledger _ _ _ _ _ _ ok) v file valid
  refine ⟨b,fun n => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,both⟩ := assessed _ _ _ _ _ _ ok found n
  exact both.2 b

section Multiple
variable (requests : I → Request) (snap : I → Snapshot K P) (journal : I → List (Receipt K P))

theorem common (accepted : ∀ i, load h terms f (requests i) = .ok (snap i,journal i)) (i₀ : I) :
    ∃ x, ∀ i, (snap i).range.admits x := by
  have ok := fun i => loaded _ _ _ _ _ _ (accepted i)
  have valid := fun i => ((facts_exact ..).mp (ok i).facts).2
  have one := fun i => AwardArchive.available_nonempty h terms (snap i) (valid i) (ok i).rangeOk
  have eq := fun i => AwardArchive.range_of_file h terms f (requests i) (snap i) (ok i).history
    (valid i) (ok i).rangeOk
  by_cases seen : ∃ i doc, f.penalty = some doc ∧ (requests i).known.before doc.known = false
  · obtain ⟨i,doc,record,date⟩ := seen
    obtain ⟨x,mem⟩ := one i
    obtain ⟨base,unique⟩ := (eq i x).mp mem
    refine ⟨x,fun j => (eq j x).mpr ⟨base,?_⟩⟩
    intro other e _
    rw [← Option.some.inj (record.symm.trans e)]
    exact unique _ record date
  · obtain ⟨x,mem⟩ := one i₀
    exact ⟨x,fun j => (eq j x).mpr ⟨((eq i₀ x).mp mem).1,
      fun doc e d => False.elim (seen ⟨j,doc,e,d⟩)⟩⟩

theorem unrestricted_joint
    (accepted : ∀ i, load h terms f (requests i) = .ok (snap i,journal i)) (i₀ : I)
    (free : ∀ i, (requests i).observed = AwardArchive.unrestricted)
    (determined : ∀ i n, (snap i).range.admits (some n) →
      ∃ z, measure (snap i).ledger.file (snap i).cut (snap i).known
        ((snap i).ledger.loss.net-n) = .ok z) :
    ∃ x, Joint h terms f requests snap journal x := by
  obtain ⟨x,all⟩ := common _ _ _ _ _ _ accepted i₀
  refine ⟨x,fun i => ?_⟩
  have ok := loaded _ _ _ _ _ _ (accepted i)
  apply (verified_iff _ _ _ _ _ _ ok x).mpr
  refine ⟨all i,?_⟩
  cases x with
  | none =>
    change (snap i).observed.gapAllowed
    rw [ok.observed,free i]
    trivial
  | some n =>
    obtain ⟨z,w⟩ := determined i n (all i)
    refine ⟨z,w,?_⟩
    rw [ok.observed,free i]
    exact ⟨trivial,trivial,trivial⟩

theorem clause_joint
    (accepted : ∀ i, load h terms f (requests i) = .ok (snap i,journal i)) (i₀ : I)
    (free : ∀ i, (requests i).observed = AwardArchive.unrestricted)
    (found : ∀ i, ∃ v, extract (snap i).ledger.file (snap i).cut (snap i).known = some v) :
    ∃ x, Joint h terms f requests snap journal x ∧
      ∀ i, ∃ b : Basis h (ResidualArchive.cut (snap i)), ∀ n z,
        x = some n → measure (snap i).ledger.file (snap i).cut (snap i).known
          ((snap i).ledger.loss.net-n) = .ok z →
        let out := state (journal i) n z
        supports b n (out.due.first,out.due.second) := by
  have cert := fun i => loaded _ _ _ _ _ _ (accepted i)
  have total (i n) := (assessed _ _ _ _ _ _ (cert i) (found i).choose_spec n).1
  obtain ⟨x,joint⟩ := unrestricted_joint _ _ _ _ _ _ accepted i₀ free
    (fun i n _ => ⟨_,total i n⟩)
  refine ⟨x,joint,fun i => ?_⟩
  obtain ⟨b,proof⟩ := registered _ _ _ _ _ _ (cert i) (found i).choose_spec
  refine ⟨b,fun n z _ bound => ?_⟩
  rw [Except.ok.inj (bound.symm.trans (total i n))]
  exact proof n

end Multiple
end Obligations.Audit.ResidualClause
