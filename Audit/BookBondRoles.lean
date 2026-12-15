import Audit.BookPartiesRights
import Audit.BondConfusionConsistency
namespace Obligations.Audit.BookBond
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties Confusion
open Surety (Moment)
variable {P : Type}

theorem no_self {A I : Type} (r : Relation P A I) (who : P) (c : Content A) :
    ¬ right r ⟨who,who,c⟩ := by
  rintro ⟨i,(e|⟨outside,_⟩),resp,_⟩
  · exact r.distinct i (resp.symm.trans e)
  exact outside ⟨i,.inl resp.symm⟩

inductive Route where
  | issuer | security
  deriving DecidableEq, Repr

def duty (o : BondPosition P) : Route → Option (Obligation P Nat)
  | .issuer => o.againstIssuer
  | .security => o.againstSurety

def active (o : BondPosition P) (q : Query P Nat) :=
  ∃ k x, duty o k = some x ∧ x.MatchesClaim q.claimant q.respondent q.content

def separate (o : BondPosition P) :=
  ∀ k x, duty o k = some x → x.debtor ≠ x.creditor

theorem distinct_iff (o : BondPosition P) :
    separate o ↔ ∀ p c, ¬ active o ⟨p,p,c⟩ := by
  constructor
  · rintro h p c ⟨k,x,m,e,f,_⟩
    exact h k x m (f.symm.trans e)
  intro h k x m e
  exact h x.creditor x.content ⟨k,x,m,rfl,e.symm,rfl⟩

abbrev Present (o : BondPosition P) :=
  {i : Route × Obligation P Nat // duty o i.1 = some i.2}

def parties (o : BondPosition P) (h : separate o) (i : Present o) : Relation P Nat (Present o) :=
  ⟨fun k => k.val.2,i,fun k => h _ _ k.property,fun _ => False,fun _ _ _ => False⟩

theorem same_claims (o : BondPosition P) (h : separate o) (i : Present o) (q : Query P Nat) :
    right (parties o h i) q ↔ active o q := by
  constructor
  · rintro ⟨k,(e|⟨_,_,bad⟩),rest⟩
    · exact ⟨_,_,k.property,e,rest⟩
    contradiction
  rintro ⟨k,x,m,e,rest⟩
  exact ⟨⟨(k,x),m⟩,.inl e,rest⟩

theorem representation (o : BondPosition P) :
    (∃ r : Relation P Nat (Present o), ∀ q, right r q ↔ active o q) ↔
    separate o ∧ Nonempty (Present o) := by
  constructor
  · rintro ⟨r,e⟩
    exact ⟨(distinct_iff o).mpr (fun p c h => no_self r p c ((e _).mpr h)),⟨r.first⟩⟩
  rintro ⟨h,⟨i⟩⟩
  exact ⟨_,same_claims o h i⟩

end Obligations.Audit.BookBond
