import Audit.CapitalLedger
import Audit.CapitalTraceTests

namespace Obligations.Audit.CapitalLedgerTests
open IndependentGuarantee Variation PacketCoverTests CapitalLedger

def a := {raw with requested := 50000}
def b := {a with main := {a.main with demand := "Б",sent := ⟨20,18⟩,delivery := .received ⟨23,11⟩}}
def two : File String String :=
  let f := source true
  {f with
    withinDay := fun r => if r.demand = "Т" then some 6 else some 7
    caseData := {f.caseData with
      filings := some [a,b]
      receipts := [{receipt with demand := "Б",quantity := 50000},{receipt with quantity := 50000}]}}

def mandateTwo : Recourse String String :=
  {demands := [⟨a.demandAt sent,17⟩,⟨b.demandAt ⟨20,18⟩,18⟩],
   credits := some [("В2",⟨⟨25,2⟩,.surety,some "Т",50000⟩),
     ("В1",⟨⟨25,1⟩,.principal,none,50000⟩)]}

def runTwo := two.recoveryTrace mandateTwo seen false
def tr := runTwo.toOption.get (by rfl)
def cut : Moment := ⟨25,1⟩
def last : Moment := ⟨25,2⟩

theorem computed : runTwo = .ok tr := by rfl

theorem rows : tr.result.outlays =
    [⟨⟨24,6⟩,"Т",50000,50000⟩,⟨⟨24,7⟩,"Б",50000,50000⟩] := by rfl

theorem refunds : tr.credits =
    [⟨last,.surety,some "Т",50000⟩,⟨cut,.principal,none,50000⟩] := by rfl

theorem order : CapitalSweep.Newest tr.result.outlays.reverse := by
  rw [rows]
  simp [List.reverse_cons,CapitalSweep.Newest,Surety.Moment.before]

theorem common : ∃ posts f, Common tr posts seen f :=
  documents tr two mandateTwo seen false computed

open ReturnRegister ReturnCapacity

theorem forced (ps : List (Posting String)) (f : Allocation) (h : Common tr ps seen f) :
    due tr ps cut "Т" = 50000 ∧ due tr ps cut "Б" = 0 ∧ due tr ps last "Т" = 0 ∧
    interval tr ps cut last seen "Т" ∧ interval tr ps cut last seen "Б" := by
  have p := h.plan
  rw [rows,refunds] at p
  have l := p.2 last "Т"
  change 50000 + used ps last "Т" ≤ 50000 at l
  have m := used_mono ps cut last (by decide) "Т"
  have b := balanced _ ps cut (fun q mem => (p.1.2 q mem).1)
  rw [p.1.1] at b
  change used ps cut "Б" + (used ps cut "Т" + 0) = 50000 at b
  refine ⟨?_,?_,?_,h.change cut last (by decide) (by decide) _,h.change cut last (by decide) (by decide) _⟩
  · change 50000 - (0 + used ps cut "Т") = 50000
    omega
  · change 50000 - (0 + used ps cut "Б") = 0
    omega
  · change 50000 - (50000 + used ps last "Т") = 0
    omega

example : creditedCapital tr.result.outlays.reverse tr.credits = .ok tr.returned :=
  (iff_run tr seen order).mpr ⟨rfl,common⟩

example : let rows := CapitalTraceTests.extra
    creditedCapital rows.reverse CapitalTraceTests.competing = .error .repaymentAllocation := by
  intro ls
  have ord : CapitalSweep.Newest ls.reverse := by
    simp [ls,CapitalTraceTests.extra,ReturnTests.lines,ReturnTests.later,
      List.reverse_cons,CapitalSweep.Newest,Surety.Moment.before]
  rw [CapitalComplete.decision _ _ ord]
  rfl

end Obligations.Audit.CapitalLedgerTests
