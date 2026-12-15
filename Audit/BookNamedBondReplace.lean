import Audit.BookNamedBondAmount
namespace Obligations.Audit.BookNamedBond
open Surety BookFill BookFill.ChargeTests Consistency Composition Paragraphs ParagraphSources
open BookReadings BookChronology
open BookSuretyPayment
variable {X : Type} (V : X → Type)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def line (y : SuretyConsistency.Outcome String) : Sheet V
  | .inl .credit => some ((collectible limited y.result).toOption.map (min 1000))
  | .inl .closing => some ((collectible limited y.result).toOption.map (fun d => d - min 1000 d))
  | _ => none

def alternate (p : Paper) : Item String String V bondRoot :=
  ⟨whenPaid limited,whenPaid limited,⟨String,String,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => (file p).history,line V⟩

noncomputable def replace (s : Supply String String V missing) (p : Paper) :=
  add (need := missing) bondRoot (alternate V p) (fun q h => s q h.1)

variable (t : BookReadings.Terms) (xs : Lawsuits String String) (o : Full V)
def amounts := o (.inl .credit) = some 1000 ∧ o (.inl .closing) = some 500

theorem lineExact (ok : amounts V o) (p : Paper) :
    fits (alternate V p) t xs sarbash o ↔ amount p = .ok 1500 := by
  constructor
  · rintro ⟨y,w,h⟩
    have a : o (.inl .credit) = (collectible limited y.result).toOption.map (min 1000) :=
      h (.inl .credit) _ rfl
    have b : o (.inl .closing) = (collectible limited y.result).toOption.map (fun d => d - min 1000 d) :=
      h (.inl .closing) _ rfl
    rw [ok.1,(assessed p y w).1] at a
    rw [ok.2,(assessed p y w).1] at b
    cases eq : amount p with
    | error err => rw [eq] at a;cases a
    | ok n =>
      rw [eq] at b
      change some 500 = some (n - min 1000 n) at b
      have e := Option.some.inj b
      rw [show n = 1500 by omega]
  intro eq
  obtain ⟨y,h⟩ := SuretyConsistency.surety_realizable (file p) (bond_clock limited ordinary)
  have e := (assessed p y h).1.trans eq
  refine ⟨y,h,?_⟩
  change ParagraphFields.extendsReport o (line V y)
  rintro ((_ | _ | _ | _ | _ | _) | k) v hit
  all_goals first
    | exact ok.1.trans (Option.some.inj (by simpa only [line,e] using hit))
    | exact ok.2.trans (Option.some.inj (by simpa only [line,e] using hit))
    | cases hit

theorem replaceFit (s : Supply String String V missing) (old : allFit t xs sarbash s o)
    (ok : amounts V o) (p : Paper) :
    allFit t xs sarbash (replace V s p) o ↔ amount p = .ok 1500 := by
  rw [replace,add_fits (need := missing) bondRoot _ _ t xs sarbash rfl (leader_root bondRoot),
    lineExact V t xs o ok]
  exact and_iff_left (fun q h root => old q h.1 root)

end Obligations.Audit.BookNamedBond
