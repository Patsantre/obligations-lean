import Audit.GuaranteeBalances
import Audit.SettlementSearchTests

namespace Obligations.Audit.BalanceLinkTests
open Consistency Composition BalanceHistory BalanceLinks GuaranteeBalances
open Surety (Moment)
open SettlementPaths (Date)

def day : Bool → Moment
  | false => ⟨7,0⟩
  | true => ⟨8,0⟩

def book : File Unit :=
  [⟨⟨⟨9,0⟩,()⟩,30,50⟩,⟨⟨day true,()⟩,20,40⟩,
   ⟨⟨day false,()⟩,10,20⟩,⟨⟨day false,()⟩,10,20⟩]

def account (_ : Unit) : GuaranteeResponseConsistency.Liability.Account :=
  ⟨100,0,0,some 60,.unresolved,10⟩

def endAt (t : Moment) : Date := ⟨(),t,⟨9,0⟩,()⟩
def finalDate := endAt (day true)

def ids := [((),false),((),true)]
def keys : List (Key Unit Bool) :=
  [(((),false),false),(((),false),true),(((),true),false),(((),true),true)]

def run (b : Bool) (a : Date) (target : Key Unit Bool → Address Unit) :=
  review [] book (records account) (amounts account (fun _ => b))
    (uses account (fun _ => b)) (dates day) target a mask [()] ids keys
    (seed book account (fun _ => b) day a)

theorem run_iff (b : Bool) (a : Date) (target : Key Unit Bool → Address Unit) :
    let m := BalanceLinks.model [] book (records account) (amounts account (fun _ => b))
      (uses account (fun _ => b)) (dates day) target
    run b a target = true ↔ m.admissible a ∧ ∃ o, Witness m a o :=
  review_iff _ _ _ _ _ _ _ _ _ _ _ _ _
    (by intro i; cases i; decide)
    (by rintro ⟨⟨⟩,j⟩; cases j <;> decide)
    (by rintro ⟨⟨⟨⟩,j⟩,k⟩; cases j <;> cases k <;> decide)
    (foot account (fun _ => b)) (ready book account (fun _ => b) day a)

def stale (key : Key Unit Bool) : Address Unit := {addr day key with date := day false}
def future (key : Key Unit Bool) : Address Unit := {addr day key with date := day true}

def read (b : Bool) (t : Moment) :=
  let line := schedule book (amounts account (fun _ => b)) () t
  (line .opening,line .credited,line .closing,line .excess)

theorem changing :
    read false (day false) = (some 50,some 20,some 30,some 0) ∧
    read false (day true) = (some 50,some 50,some 0,some 10) ∧
    read true (day true) = (some 90,some 60,some 30,some 0) ∧
    read true ⟨9,0⟩ = (some 90,some 90,some 0,some 20) ∧
    between book () (day false) (day true) = 40 ∧
    between book () (day true) (day true) = 0 ∧
    between book () (day true) ⟨9,0⟩ = 50 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gaps :
    BalanceHistory.check [] book (fun _ => SettlementSearchTests.penny)
      (fun _ => none) finalDate [()] = true ∧
    BalanceHistory.check [] book (fun _ => SettlementSearchTests.penny)
      (fun _ => some 0) finalDate [()] = false ∧
    schedule book (fun _ => none) () (day true) .closing = none :=
  ⟨rfl,rfl,rfl⟩

theorem checks :
    run false finalDate (addr day) = true ∧ run true finalDate (addr day) = true ∧
    run false finalDate stale = false ∧ run true finalDate stale = false ∧
    run false finalDate future = false ∧
    run false (endAt (day false)) (addr day) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stale_impossible :
    ¬ ∃ o, Witness (BalanceLinks.model [] book (records account) (amounts account (fun _ => false))
      (uses account (fun _ => false)) (dates day) stale) finalDate o := by
  intro o
  have ok := (run_iff false finalDate (addr day)).mp checks.1
  have bad := (run_iff false finalDate stale).mpr ⟨ok.1,o⟩
  rw [checks.2.2.1] at bad
  contradiction

def auditEmpty (a : Date) (target : Key Unit Bool → Address Unit) :=
  let apps := uses (T := Bool) account (fun _ => false)
  let n := amounts account (fun _ => false)
  let evidence := seed [] account (fun _ => false) day a
  (BalanceHistory.check [] [] (records account) n a [()],
   keys.all (sourced [] apps (dates day) a mask ids),
   ids.all (timely [] apps (dates day) target a mask keys),
   ids.all (matchesUse [] n apps (dates day) target a keys evidence),
   review [] [] (records account) n apps (dates day) target a mask [()] ids keys evidence)

/-- При совпадении всех сумм нарушаем по одному условию. -/
theorem isolated :
    auditEmpty finalDate stale = (true,true,true,true,true) ∧
    auditEmpty finalDate future = (true,true,false,true,false) ∧
    auditEmpty (endAt (day false)) stale = (true,false,true,true,false) :=
  ⟨rfl,rfl,rfl⟩

def late (_ : Unit) : Moment := ⟨9,0⟩

theorem paid (b : Bool) :
    ∃ o, Witness (combined [] book account (fun _ => b) late) (endAt (late ())) o ∧
      o.2.2 ((),()) = some ((if b then 100 else 60),0) := by
  have clean : RegistryArchive.Clean [] (projection book (endAt (late ()))) := by
    exact ⟨rfl,(DocumentArchive.check_iff [] book (late ())).mp (by decide)⟩
  obtain ⟨o,w,_,answers⟩ := faithful [] book account (fun _ => b) late _ clean (fun _ => rfl)
  refine ⟨o,w,?_⟩
  cases b <;> exact answers ((),())

end Obligations.Audit.BalanceLinkTests
