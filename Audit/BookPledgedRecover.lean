import Audit.BookInvokeTests
import Obligations.AssumedSecurity
namespace Obligations.Audit.BookPledged
open DebtAssumption
open Surety (Moment)

def pledge (limit : Nat) (consent : Bool) : SecurityFile Nat Nat :=
  let r := (BookIncoming.deal ⟨true,true,true⟩ none).ref
  {ref := r,id := 9,provider := 10,asset := some 11,validFrom := ⟨0,0⟩,
   instrument := {securedId := 2,method := .pledge,effective := true,principalLimit := some limit},
   permissions := if consent then [⟨9,r,10,5,some [7],⟨1,0⟩,⟨1,0⟩,true⟩] else []}

def proceeds (cl : Clause) (consent : Bool) (debt limit value senior : Nat) :=
  (BookInvoke.file debt cl).pledgeProceeds (pledge limit consent) 11 ⟨value,senior⟩ ⟨4,0⟩ ⟨4,0⟩

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem recover [DecidableEq K] [DecidableEq P] {I : Type} [DecidableEq I]
    (f : File K P I) (c : SecurityFile K P) (asset : K) (value : Surety.Collateral)
    (cut known : Moment) (v : Cover P) (ok : f.securityAt c cut known = .ok v)
    (pledged : c.instrument.method = .pledge) (same : c.asset = some asset) :
    f.pledgeProceeds c asset value cut known =
      .ok (min v.principal (value.netSaleProceeds-value.aheadOfSurety)) := by
  simp [File.pledgeProceeds,ok,pledged,same,bind,Except.bind]
  rfl


theorem compare [DecidableEq K] [DecidableEq P] {I : Type} [DecidableEq I]
    (f g : File K P I) (c d : SecurityFile K P) (asset : K) (value : Surety.Collateral)
    (cut known : Moment) (u v : Cover P) (left : f.securityAt c cut known = .ok u)
    (right : g.securityAt d cut known = .ok v)
    (pc : c.instrument.method = .pledge) (pd : d.instrument.method = .pledge)
    (ac : c.asset = some asset) (ad : d.asset = some asset) :
    f.pledgeProceeds c asset value cut known = g.pledgeProceeds d asset value cut known ↔
      u.principal = v.principal ∨
      value.netSaleProceeds ≤ value.aheadOfSurety + min u.principal v.principal := by
  rw [recover f c asset value cut known u left pc ac,recover g d asset value cut known v right pd ad]
  simp only [Except.ok.injEq]
  omega

theorem regime (cl : Clause) (kind : cl = .release ∨ cl = .ordinary) (consent : Bool)
    (value senior : Nat) :
    proceeds cl consent 100 70 value senior = .ok
      (if cl == .release && !consent then 0 else min 70 (value-senior)) := by
  rcases kind with rfl|rfl <;> cases consent <;> try rfl
  change Except.ok (min 0 (value-senior)) = (Except.ok 0 : Except Problem Nat)
  simp

end Obligations.Audit.BookPledged
