import BlockExamples
import FixedFields

import Lean
open Lean Elab Command
set_option maxHeartbeats 1000000000
set_option maxRecDepth 120000

def closure272 (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut done : NameSet := {}
  let mut todo : NameSet := .ofList roots.toList
  for _ in [:1000] do
    if todo.isEmpty then break
    let mut more : NameSet := {}
    for n in todo do
      if done.contains n then continue
      done := done.insert n
      let some c := env.find? n | throwError "Missing {n}"
      let nm := n.toString
      let mut names : Array String := #[]
      for d in c.getUsedConstantsAsSet do
        unless done.contains d do more := more.insert d
        names := names.push d.toString
      let origin := match env.getModuleIdxFor? n with
        | some i => toString env.header.moduleNames[i.toNat]!
        | none => "local"
      let kind := match c with
        | .axiomInfo _ => "axiom"
        | .thmInfo _ => "proof"
        | .defnInfo _ => "definition"
        | _ => "kernel"
      IO.println ("graph\t" ++ nm ++ "\t" ++ origin ++ "\t" ++ kind ++ "\t" ++ (toJson (names.qsort (· < ·))).compress)
    todo := more
  unless todo.isEmpty do throwError "Unfinished"

run_cmd closure272 #[``Ledger.Detail.Alternatives,``Ledger.Detail.choices,``Ledger.Detail.versions,``Ledger.Detail.Block,``Ledger.Detail.Annex,``Ledger.Detail.permitted,``Ledger.Detail.conforms,``Ledger.Detail.verify,``Ledger.Detail.resultOf,``Ledger.Detail.readBlocks,``Ledger.Detail.issue,``Ledger.Detail.fromCase,``Ledger.Detail.includes,``Ledger.Detail.literal,``Ledger.Detail.fixed,``Ledger.Detail.Proper,``Ledger.Detail.inhabited,``Ledger.Detail.nonempty_versions,``Ledger.Detail.Scope,``Ledger.Detail.Legitimate,``Ledger.Detail.AllBranches,``Ledger.Detail.scope_iff,``Ledger.Detail.belongs,``Ledger.Detail.listed,``Ledger.Detail.all_iff,``Ledger.Detail.check_iff,``Ledger.Detail.input051,``Ledger.Detail.case051,``Ledger.Detail.lost_identity,``Ledger.Detail.input134,``Ledger.Detail.reason134,``Ledger.Detail.input141,``Ledger.Detail.action141,``Ledger.Detail.input219,``Ledger.Detail.status219,``Ledger.Detail.Bundle,``Ledger.Detail.decode,``Ledger.Detail.decideFile,``Ledger.Detail.assess,``Ledger.Detail.control_only,``Ledger.Detail.missing,``Ledger.Detail.extra_block,``Ledger.Detail.singleton,``Ledger.Detail.not_blank,``Ledger.Detail.demonstrate,``Ledger.Detail.domain,``Ledger.Detail.same_block,``Ledger.Detail.read_all,``Ledger.Detail.issued_iff,``Ledger.Detail.all_answers,``Ledger.Detail.Allowed,``Ledger.Detail.supported,``Ledger.Detail.all_rows,``Ledger.Detail.union_iff,``Ledger.Detail.flatten,``Ledger.Detail.mem_flatten,``Ledger.Detail.forget,``Ledger.Detail.fixedP016,``Ledger.Detail.fixedP018,``Ledger.Detail.fixedP039,``Ledger.Detail.fixedP041,``Ledger.Detail.fixedP042,``Ledger.Detail.fixedP043,``Ledger.Detail.fixedP047,``Ledger.Detail.fixedP061,``Ledger.Detail.fixedP089,``Ledger.Detail.fixedP103,``Ledger.Detail.fixedP107,``Ledger.Detail.fixedP125,``Ledger.Detail.fixedP168,``Ledger.Detail.fixedP179,``Ledger.Detail.fixedP260,``Ledger.Detail.replacement,``Ledger.Detail.vary,``Ledger.Detail.proper,``Ledger.Detail.vary,``Ledger.Detail.assess,``Ledger.Detail.decideFile,``Ledger.select]

#print axioms Ledger.Detail.Alternatives
#print axioms Ledger.Detail.choices
#print axioms Ledger.Detail.versions
#print axioms Ledger.Detail.Block
#print axioms Ledger.Detail.Annex
#print axioms Ledger.Detail.permitted
#print axioms Ledger.Detail.conforms
#print axioms Ledger.Detail.verify
#print axioms Ledger.Detail.resultOf
#print axioms Ledger.Detail.readBlocks
#print axioms Ledger.Detail.issue
#print axioms Ledger.Detail.fromCase
#print axioms Ledger.Detail.includes
#print axioms Ledger.Detail.literal
#print axioms Ledger.Detail.fixed
#print axioms Ledger.Detail.Proper
#print axioms Ledger.Detail.inhabited
#print axioms Ledger.Detail.nonempty_versions
#print axioms Ledger.Detail.Scope
#print axioms Ledger.Detail.Legitimate
#print axioms Ledger.Detail.AllBranches
#print axioms Ledger.Detail.scope_iff
#print axioms Ledger.Detail.belongs
#print axioms Ledger.Detail.listed
#print axioms Ledger.Detail.all_iff
#print axioms Ledger.Detail.check_iff
#print axioms Ledger.Detail.input051
#print axioms Ledger.Detail.case051
#print axioms Ledger.Detail.lost_identity
#print axioms Ledger.Detail.input134
#print axioms Ledger.Detail.reason134
#print axioms Ledger.Detail.input141
#print axioms Ledger.Detail.action141
#print axioms Ledger.Detail.input219
#print axioms Ledger.Detail.status219
#print axioms Ledger.Detail.Bundle
#print axioms Ledger.Detail.decode
#print axioms Ledger.Detail.decideFile
#print axioms Ledger.Detail.assess
#print axioms Ledger.Detail.control_only
#print axioms Ledger.Detail.missing
#print axioms Ledger.Detail.extra_block
#print axioms Ledger.Detail.singleton
#print axioms Ledger.Detail.not_blank
#print axioms Ledger.Detail.demonstrate
#print axioms Ledger.Detail.domain
#print axioms Ledger.Detail.same_block
#print axioms Ledger.Detail.read_all
#print axioms Ledger.Detail.issued_iff
#print axioms Ledger.Detail.all_answers
#print axioms Ledger.Detail.Allowed
#print axioms Ledger.Detail.supported
#print axioms Ledger.Detail.all_rows
#print axioms Ledger.Detail.union_iff
#print axioms Ledger.Detail.flatten
#print axioms Ledger.Detail.mem_flatten
#print axioms Ledger.Detail.forget
#print axioms Ledger.Detail.fixedP016
#print axioms Ledger.Detail.fixedP018
#print axioms Ledger.Detail.fixedP039
#print axioms Ledger.Detail.fixedP041
#print axioms Ledger.Detail.fixedP042
#print axioms Ledger.Detail.fixedP043
#print axioms Ledger.Detail.fixedP047
#print axioms Ledger.Detail.fixedP061
#print axioms Ledger.Detail.fixedP089
#print axioms Ledger.Detail.fixedP103
#print axioms Ledger.Detail.fixedP107
#print axioms Ledger.Detail.fixedP125
#print axioms Ledger.Detail.fixedP168
#print axioms Ledger.Detail.fixedP179
#print axioms Ledger.Detail.fixedP260
#print axioms Ledger.Detail.replacement
#print axioms Ledger.Detail.vary
#print axioms Ledger.Detail.proper
