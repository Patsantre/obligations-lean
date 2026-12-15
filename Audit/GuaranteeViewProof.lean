import Audit.GuaranteeViews

namespace Obligations.Audit.GuaranteeViews
open Consistency Composition LocalVariants RegistryViews RegistrySearch SettlementPaths
open GuaranteeResponseConsistency.Liability (Account)
open VariantEnumeration (charge)
variable (h : Account) (gross net : Nat) (a : Date)

theorem criterion (ok : clock a) :
    (∃ out, Witness (combined h gross net) a out) ↔ ∃ b, charge h b = (gross,net) := by
  rw [← source_iff h gross net a]
  constructor
  · rintro ⟨⟨o,locals⟩,w⟩
    have rows := (RegistryViews.exact (V := fun _ => Nat) (apps h gross net) clock a o).mp
      ⟨locals,w⟩
    obtain ⟨⟨x,y⟩,src,hit⟩ := rows .source trivial
    obtain ⟨_,_,opening⟩ := rows .allocation trivial
    obtain ⟨z,proof,closing⟩ := rows .balance trivial
    have posted := SettlementPaths.final net 0 a ok
    have eq := fixed_same ⟨.termination,1⟩ rfl PUnit.unit _ z _
      ((valid h gross net a ok .balance trivial).1) proof posted
    change z = settled net 0 at eq
    subst z
    have left : x = gross := (hit false false x rfl).symm.trans (opening false false gross rfl)
    have right : y = net := (hit true true y rfl).symm.trans (closing true true net
      (by simp [apps,settled]))
    subst x
    subst y
    exact src
  intro src
  have fit : ∃ locals, Witness (combined h gross net) a (ledger gross net,locals) := by
    apply (RegistryViews.exact (V := fun _ => Nat) (apps h gross net) clock a _).mpr
    intro g _
    cases g with
    | source =>
      refine ⟨(gross,net),src,?_⟩
      intro i k v hit
      cases i <;> cases k <;> first | contradiction | exact Option.some.inj hit
    | allocation =>
      refine ⟨_,dist gross h.credited a ok,?_⟩
      intro i k v hit
      cases i <;> cases k <;> first | contradiction | exact Option.some.inj hit
    | balance =>
      refine ⟨_,SettlementPaths.final net 0 a ok,?_⟩
      intro i k v hit
      cases i <;> cases k <;> simp [apps,settled,ledger] at hit ⊢
      exact hit
  obtain ⟨locals,w⟩ := fit
  exact ⟨(_,locals),w⟩

theorem universal :
    JointlyRealizable (combined h gross net) ↔ ∃ b, charge h b = (gross,net) := by
  constructor
  · intro j
    let d : Date := ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩
    exact (criterion h gross net d rfl).mp (j d rfl)
  exact fun pair t ok => (criterion h gross net t ok).mpr pair

theorem residual (ok : clock a) (out) (w : Witness (combined h gross net) a out) :
    net = gross - h.credited := by
  obtain ⟨b,eq⟩ := (criterion h gross net a ok).mp ⟨out,w⟩
  have eq' : (charge h b).2 = (charge h b).1 - h.credited := rfl
  rw [eq] at eq'
  exact eq'

end Obligations.Audit.GuaranteeViews
