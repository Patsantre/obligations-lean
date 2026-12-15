import Audit.BookProceedsInterval
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def documented (d : Distribution) :=
  ∃ a, TitleOK limited d provedIV endDate enteredIV a ∧
    sameDocument limited d provedIV endDate enteredIV

theorem evidenceOf (d : Distribution) (h : testDoc d.remaining.surety = true) :
    documented d := by
  let n := d.remaining.surety
  let f := titleFile limited d provedIV endDate enteredIV
  let doc := document limited d provedIV endDate enteredIV
  change (match doc.toOption with
    | none => false
    | some file =>
      match file.onTransfer.toOption with
      | none => false
      | some a => decide (a.finding.passes = true ∧ a.holder = provedIV.buyer ∧
        a.holderBalance = min 600 n ∧ a.retained = n - min 600 n ∧
        a.otherUnapplied = 0 ∧ a.discharged = 0) &&
        (f.atTime enteredIV.received).toOption.isSome) = true at h
  cases he : doc with
  | error e => simp [he,Except.toOption] at h
  | ok file =>
    cases ht : file.onTransfer with
    | error e => simp [he,ht,Except.toOption] at h
    | ok a =>
      simp only [he,ht,Except.toOption,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨passes,holder,owned,retained,other,discharged⟩,ha⟩ := h
      cases hb : f.atTime enteredIV.received with
      | error e => simp [hb,Except.toOption] at ha
      | ok acct =>
        refine ⟨acct,⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t hm; cases hm),by decide,
          by decide,rfl,rfl,rfl,by decide,?_,hb,registeredMinor.risk⟩,?_⟩
        · refine ⟨rfl,rfl,rfl,registeredMinor.registration.2.2.2.1,
            registeredMinor.registration.2.2.2.2.1,registeredMinor.registration.2.2.2.2.2.1,rfl,?_,file,a,he,ht,passes⟩
          intro e mem _
          change e ∈ [registerIV] at mem
          simp at mem
          subst e
          rfl
        change atMove doc = _
        rw [he]
        simp only [atMove,Except.toOption,ht,bind,Option.bind,pure,Option.some.injEq,
          holder,owned,retained,other,discharged]
        rfl

end Obligations.Audit.BookEarlySale
