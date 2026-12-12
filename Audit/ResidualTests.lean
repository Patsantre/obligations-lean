import Audit.ResidualClause
import Audit.ResidualSearch

namespace Obligations.Audit.ResidualTests
open Consistency Damages ResidualAward ResidualArchive ResidualClause CourtAwardHistory.Examples
open Repeated
open Repeated.AwardsLedger (Observation)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)

def clause (intent : Evidence) (consumer := false) : CapClause String :=
  let no := Evidence.decided false ⟨1,0⟩
  ⟨"лимит",⟨0,0⟩,4,no,.decided consumer ⟨1,0⟩,intent,no,none⟩

def archive (intent : Evidence) (consumer := false) : File String String :=
  let f := beforeDecision.ledger.file
  let receipt : Receipt String String := ⟨f.ref,"взнос","рубль",⟨3,0⟩,⟨3,0⟩,.paidPenalty,16⟩
  {f with completeThrough := ⟨3,0⟩,receipts := [receipt],limitTerms := some ⟨f.ref,some ⟨"закон",false,some 20⟩,some (clause intent consumer)⟩}

def file := archive (.decided false ⟨1,0⟩)

inductive Date where | first | second | last
open Date

def day : Date → Moment
  | first => ⟨2,0⟩
  | second => ⟨2,1⟩
  | last => ⟨3,0⟩

def obs : Date → Observation
  | first => ⟨fun p => p ≤ 16,fun _ => True,fun _ => True,False,by
      unfold NatInterval; exact ⟨by intros; omega,by intros; trivial,by intros; trivial⟩⟩
  | second => ⟨fun p => 16 ≤ p,fun _ => True,fun _ => True,False,by
      unfold NatInterval; exact ⟨by intros; omega,by intros; trivial,by intros; trivial⟩⟩
  | last => ⟨fun _ => True,fun d => d = 0,fun _ => True,False,by
      unfold NatInterval; exact ⟨by intros; trivial,by intros; omega,by intros; trivial⟩⟩

def request (i : Date) : AwardArchive.Request := ⟨day i, day i, obs i⟩
private def data (i : Date) :=
  (load hearing terms file (request i)).toOption.get (by cases i <;> rfl)
def snap (i : Date) := (data i).1
def rows (i : Date) := (data i).2
theorem accepted (i : Date) : load hearing terms file (request i) = .ok (snap i,rows i) := by
  cases i <;> rfl

theorem clause_applies (i : Date) : ∃ v, extract (snap i).ledger.file (snap i).cut (snap i).known = some v ∧
    LiabilityCapConsistency.effectiveCeiling v = 4 ∧
    (LiabilityCapConsistency.model String String).admissible ⟨v,(snap i).cut,(snap i).known,()⟩ := by
  have someValue : (extract (snap i).ledger.file (snap i).cut (snap i).known).isSome := by
    cases i <;> rfl
  let v := (extract (snap i).ledger.file (snap i).cut (snap i).known).get someValue
  have found : extract (snap i).ledger.file (snap i).cut (snap i).known = some v := by
    cases i <;> rfl
  exact ⟨v,found,by cases i <;> rfl,((extract_iff ..).mp found).2⟩

def explains (i : Date) (n : Nat) :=
  Verified hearing terms file (request i) (snap i) (rows i) (some n)

theorem iff_allowed (i : Date) (n : Nat) : explains i n ↔ allowed (snap i) (rows i) (some n) :=
  verified_iff _ _ _ _ _ _ (loaded _ _ _ _ _ _ (accepted i)) _

private theorem left16 : explains first 16 :=
  (iff_allowed ..).mpr ⟨⟨by decide,by decide⟩,4,rfl,Nat.le_refl _,trivial,trivial⟩
private theorem right16 : explains second 16 :=
  (iff_allowed ..).mpr ⟨⟨by decide,by decide⟩,4,rfl,Nat.le_refl _,trivial,trivial⟩
private theorem left12 : explains first 12 :=
  (iff_allowed ..).mpr ⟨⟨by decide,by decide⟩,4,rfl,(by decide : 12 ≤ 16),trivial,trivial⟩
private theorem right20 : explains second 20 :=
  (iff_allowed ..).mpr ⟨⟨by decide,by decide⟩,0,rfl,(by decide : 16 ≤ 20),trivial,trivial⟩
private theorem last12 : explains last 12 :=
  (iff_allowed ..).mpr ⟨⟨by decide,by decide⟩,4,rfl,trivial,rfl,trivial⟩
private theorem last20 : explains last 20 :=
  (iff_allowed ..).mpr ⟨⟨by decide,by decide⟩,0,rfl,trivial,rfl,trivial⟩

theorem pairs : Pairwise explains := by
  intro i j
  cases i <;> cases j
  · exact ⟨16,left16,left16⟩
  · exact ⟨16,left16,right16⟩
  · exact ⟨12,left12,last12⟩
  · exact ⟨16,right16,left16⟩
  · exact ⟨16,right16,right16⟩
  · exact ⟨20,right20,last20⟩
  · exact ⟨12,last12,left12⟩
  · exact ⟨20,last20,right20⟩
  · exact ⟨12,last12,last12⟩

theorem conflict : ¬ ∃ x, Joint hearing terms file request snap rows x := by
  rintro ⟨_ | n,w⟩
  · exact (w first).2.2.2.2
  have one := (iff_allowed first n).mp (w first)
  have two := (iff_allowed second n).mp (w second)
  obtain ⟨_,x,_,a⟩ := one
  obtain ⟨_,y,_,b⟩ := two
  have l : n ≤ 16 := a.1
  have r : 16 ≤ n := b.1
  have eq := Nat.le_antisymm l r
  subst n
  obtain ⟨_,z,bound,c⟩ := (iff_allowed last 16).mp (w last)
  have same : 4 = z := Except.ok.inj (Eq.trans (by rfl : Except.ok 4 =
    measure (snap last).ledger.file (snap last).cut (snap last).known
      ((snap last).ledger.loss.net-16)) bound)
  subst z
  exact (by decide : (4 : Nat) ≠ 0) c.2.1

theorem split_rejects :
    ¬ ∃ k, Start rows k ∧ k ≤ 40 ∧ Pairwise (segment snap rows 40 k) := by
  intro hit
  exact conflict ((joint_iff _ _ _ _ _ _ accepted first).mpr (.inr hit))

def pending := archive .pending
example : pending.boundedDamages 20 (day last) (day last) = .error .intentEvidence ∧
    measure pending (day last) (day last) (20-16) = .ok 4 ∧
    measure pending (day last) (day last) (20-12) = .error .intentEvidence ∧
    extract pending (day last) (day last) = none := ⟨rfl,rfl,rfl,rfl⟩

example : (archive (.decided true ⟨1,0⟩)).boundedDamages 8 (day last) (day last) = .ok 8 ∧
    (archive (.decided false ⟨1,0⟩) true).boundedDamages 8 (day last) (day last) = .ok 8 ∧
    file.boundedDamages 8 (day last) (day last) = .ok 4 := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.ResidualTests

namespace Obligations.Audit.ResidualTests
open ResidualSearch CourtAwardHistory.Examples CourtAwardCandidates
open Date

def query (i : Date) : Query where
  request := request i
  test
    | .openMinimum => false
    | .settled _ p d => match i with
      | first => decide (p ≤ 16)
      | second => decide (16 ≤ p)
      | last => decide (d = 0)
  exact := by
    intro o
    cases i <;> cases o <;> simp [request,obs,Repeated.AwardsLedger.Observation.holds]

private def dates (xs : List Date) :=
  (review hearing terms file (xs.map query)).map (fun vs =>
    (vs.filter (fun v => v.2 == .confirmed)).map Prod.fst)

theorem all_excluded :
    (review hearing terms file [query first,query second,query last]).map
      (fun vs => (vs.length,vs.all (fun v => v.2 == .excluded))) = .ok (28,true) := by rfl

theorem two_only : dates [first,second] = .ok [some 16] ∧
    dates [first,last] = .ok [some 12] := by
  constructor <;> rfl

private def free : Query :=
  ⟨⟨day last,day last,AwardArchive.unrestricted⟩,fun _ => true,by
    intro o
    cases o <;> simp [AwardArchive.unrestricted,Repeated.AwardsLedger.Observation.holds]⟩

private def decisions (f : Damages.File String String) :=
  (review hearing terms f [free]).map (fun vs => (vs.take 5).map Prod.snd)

theorem pending_separate :
    decisions pending = .ok [.pending .intentEvidence,.pending .intentEvidence,
      .pending .intentEvidence,.pending .intentEvidence,.confirmed] := by rfl

example : decisions {file with completeThrough := day first} = .error .incomplete := by rfl

end Obligations.Audit.ResidualTests
