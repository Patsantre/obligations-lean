import Audit.GuaranteeViewProof

namespace Obligations.Audit.GuaranteeViews
open Consistency Composition LocalVariants RegistryViews RegistrySearch SettlementPaths
open GuaranteeResponseConsistency.Liability (Account)
open VariantEnumeration (charge)
variable (h : Account) (gross net : Nat) (a : Date)

def independent := RegistryModel.model
  (copies (V := fun _ => Nat) (apps h gross net)) clock

theorem separate (ok : clock a) :
    (∃ out, Witness (independent h gross net) a out) ↔
      (∃ b, (charge h b).1 = gross) ∧ (∃ c, (charge h c).2 = net) := by
  let u := copies (V := fun _ => Nat) (apps h gross net)
  constructor
  · rintro ⟨⟨o,locals⟩,w⟩
    have rows := (RegistryModel.witness_iff u clock a o).mp ⟨locals,w⟩
    obtain ⟨⟨x,y⟩,l,left⟩ := rows (.source,false) trivial
    obtain ⟨⟨v,z⟩,r,right⟩ := rows (.source,true) trivial
    obtain ⟨_,_,opening⟩ := rows (.allocation,false) trivial
    obtain ⟨last,proof,closing⟩ := rows (.balance,true) trivial
    have eq := fixed_same ⟨.termination,1⟩ rfl PUnit.unit _ last _
      ((valid h gross net a ok .balance trivial).1) proof (SettlementPaths.final net 0 a ok)
    change last = settled net 0 at eq
    subst last
    obtain ⟨b,hb⟩ := (source_iff h x y a).mp l
    obtain ⟨c,hc⟩ := (source_iff h v z a).mp r
    refine ⟨⟨b,?_⟩,⟨c,?_⟩⟩
    · rw [hb]
      exact (left false x rfl).symm.trans (opening false gross rfl)
    rw [hc]
    exact (right true z rfl).symm.trans (closing true net (by simp [u,copies,apps,settled]))
  rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
  have fit : ∀ p, accepts (u p) a (ledger gross net) := by
    rintro ⟨g,i⟩ _
    cases g with
    | source =>
      cases i with
      | false =>
        refine ⟨charge h b,(source_iff h _ _ a).mpr ⟨b,rfl⟩,?_⟩
        intro k v hit
        cases k
        · exact hb.symm.trans (Option.some.inj hit)
        contradiction
      | true =>
        refine ⟨charge h c,(source_iff h _ _ a).mpr ⟨c,rfl⟩,?_⟩
        intro k v hit
        cases k
        · contradiction
        exact hc.symm.trans (Option.some.inj hit)
    | allocation =>
      refine ⟨_,dist gross h.credited a ok,?_⟩
      intro k v hit
      cases i <;> cases k <;> first | contradiction | exact Option.some.inj hit
    | balance =>
      refine ⟨_,SettlementPaths.final net 0 a ok,?_⟩
      intro k v hit
      cases i <;> cases k <;> simp [u,copies,apps,ledger,settled] at hit ⊢
      exact hit
  obtain ⟨locals,w⟩ := (RegistryModel.witness_iff u clock a _).mpr fit
  exact ⟨(_,locals),w⟩

theorem bridge (ok : clock a) :
    (∃ out, Witness (combined h gross net) a out) ↔
      (∃ out, Witness (independent h gross net) a out) ∧ net = gross - h.credited := by
  rw [criterion _ _ _ _ ok,separate _ _ _ _ ok]
  constructor
  · rintro ⟨b,eq⟩
    have same : (charge h b).2 = (charge h b).1 - h.credited := rfl
    rw [eq] at same
    exact ⟨⟨⟨b,congrArg Prod.fst eq⟩,⟨b,congrArg Prod.snd eq⟩⟩,same⟩
  rintro ⟨⟨⟨b,left⟩,_⟩,right⟩
  refine ⟨b,Prod.ext left ?_⟩
  change (charge h b).1 - h.credited = net
  rw [left,right]

end Obligations.Audit.GuaranteeViews
