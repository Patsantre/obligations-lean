"""Trace dependencies of the selected statements and the registered local models."""
from collections import Counter, deque
from pathlib import Path
import subprocess
import sys
import re

def index():
    table = subprocess.check_output([sys.executable, "Audit/verify-points.py", "--index"],text=True)
    points = dict(line.split("\t") for line in table.splitlines())
    chapters = "notion performance security succession liability termination".split()
    roots = {}
    source = Path("Audit/Paragraphs.lean").read_text()
    for ch, k, proof in re.findall(r"\| \.(\w+), ⟨(\d+),_⟩ => local_proof @([\w.]+)", source):
        key = f"{chapters.index(ch)+1}.{int(k)+1}"
        assert key not in roots
        roots[key] = "Obligations.Audit."+proof
    assert len(points)==272 and len(roots)==105 and len(set(roots.values()))==82
    assert {k.split("/")[0] for k in points}==set(roots)
    return points,roots

def read(file):
    nodes={}
    for line in open(file):
        kind,name,t,v = line.rstrip("\n").split("\t")
        assert name not in nodes or nodes[name]==(kind,t.split(),v.split()), name
        nodes[name] = (kind,t.split(),v.split())
    return nodes

def reach(nodes,start,proof=False):
    # Start at the theorem statement, or at the proof term for the proof audit.
    assert nodes[start][0]=="thm", start
    result={start:None}
    queue=deque([start])
    while queue:
        name=queue.popleft()
        if name not in nodes:
            continue
        kind,t,v=nodes[name]
        if proof:
            more=v
        elif name==start:
            more=t
        elif kind=="def":
            more=v
        else:
            continue
        for n in more:
            if n not in result and n!="Obligations.Audit.Paragraphs.certificate":
                result[n]=name
                queue.append(n)
    return result

def named(nodes,paths):
    return {n for n in paths if nodes.get(n,("",))[0]=="def"
            and n.startswith("Obligations.") and not n.startswith("Obligations.Consistency.")
            and not re.search(r"\.(_|match_\d|inst[A-Z]|recOn$|casesOn$|brecOn$|below$|noConfusion)",n)}

def collector():
    _,roots=index()
    imports=subprocess.check_output([sys.executable,"Audit/verify-points.py","--lean"],text=True)
    for line in imports.splitlines():
        if line.startswith("import "):
            print(line)
    print("import Lean")
    for line in imports.splitlines():
        if not line.startswith(("import ", "#print ")):
            print(line)
    print(r"""open Lean
def projectName (n : Name) : Bool :=
  n.getRoot == `Obligations || n.getRoot == `Audit || n.getRoot == `_private && (n.toString.startsWith "_private.Audit." || n.toString.startsWith "_private.Obligations.")
def names (ns : Array Name) := String.intercalate " " ((ns.filter projectName).toList.map toString)
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for n in [`Obligations.Audit.BookJointTheory.complete105,
            `Obligations.Audit.BookJointTheory.reviewedPoints, `Obligations.Audit.BookJointTheory.reviewed105,
            `Obligations.Audit.BookJointTheory.statementOf, `Obligations.Audit.BookJointTheory.theory] do
    let c ← getConstInfo n
    let kind := match c with | .thmInfo _ => "thm" | _ => "def"
    let t := names c.type.getUsedConstants
    let v := names ((c.value?.map Expr.getUsedConstants).getD #[])
    IO.println s!"{kind}\t{c.name}\t{t}\t{v}"
  for i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    unless name.getRoot == `Audit || name.getRoot == `Obligations do continue
    for c in env.header.moduleData[i]!.constants do
      if c.isUnsafe || !projectName c.name then continue
      let kind := match c with
        | .thmInfo _ => "thm"
        | .defnInfo _ => if env.isProjectionFn c.name then "proj" else "def"
        | .inductInfo _ => "type"
        | _ => "other"
      let t := names c.type.getUsedConstants
      let v := names ((c.value?.map Expr.getUsedConstants).getD #[])
      IO.println s!"{kind}\t{c.name}\t{t}\t{v}"
""")
    print("open Obligations.Audit.Paragraphs")
    for key,proof in roots.items():
        chapter,number=map(int,key.split("."))
        tag="notion performance security succession liability termination".split()[chapter-1]
        print(f"example : (entry ⟨.{tag},{number-1}⟩).statement := @{proof}")

def main(file):
    points,roots=index()
    nodes=read(file)
    paths={p:reach(nodes,p) for p in set(roots.values())|set(points.values())}
    defs={p:named(nodes,h) for p,h in paths.items()}
    freq=Counter(n for p in set(roots.values()) for n in defs[p])
    used=reach(nodes,"Obligations.Audit.BookClaimSeriesTests.witness105",True)
    used.update(reach(nodes,"Obligations.Audit.BookClaimPrecision.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimExposure.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimCausation.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimRevision.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimFrameJoint.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimFrameFamily.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimCessionTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimTwoTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimPartialTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimChannelsTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimMixedTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimMixedUnits.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimRationalTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimRationalFraction.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimSetoffTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimBookTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimReleaseModel.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimReplayTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimMutualTests.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimMutualBridge.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimLimit.witness105",True))
    used.update(reach(nodes,"Obligations.Audit.BookClaimOrderJoint.witness105",True))
    assert all(points[k] in used for k in ("6.4/§", "6.5/§", "6.6/§"))
    assert all(points[k] in used for k in ("4.3/2","4.3/3"))
    assert all(points[k] in used for k in ("4.1/1",))
    assert all(points[k] in used for k in ("4.3/1", "4.4/1", "4.4/2", "4.10/3"))
    assert points['1.1/1'] in used and points['1.1/3'] in used
    assert all(points[k] in used for k in ("1.1/2", "1.3/1", "1.3/2"))
    assert all(points[k] in used for k in ("2.15/1", "2.15/2", "2.15/3", "6.2/1"))
    assert all(points[k] in used for k in ("3.18/2", "3.20/§", "3.21/1", "3.21/2", "3.21/5", "3.22/1", "3.24/1", "3.24/2"))
    # Separate from the historical witness105 column. Check the proof of the
    # four outcomes with the buyer's actual notice, including both IV statements.
    sale="Obligations.Audit.BookEarlySale."
    mailed=reach(nodes,sale+"mailed105",True)
    for key in ("4.1/3","4.4/1"):
        assert points[key] in mailed, key
    for lemma in ("noticeWitness","letterSchedule","samePosting","noticeBalance",
                  "routeStable","paid101","absent91","fixed105","rerouted105"):
        assert sale+lemma in mailed, lemma
    assert points["4.1/3"] in reach(nodes,sale+"letterRow",True)
    # Vary the adjudication separately from the risk of payment in IV.11/4.
    for name in ("credit105","unknown105"):
        awards=reach(nodes,sale+name,True)
        for key in ("4.1/3","4.4/1","4.11/4"):
            assert points[key] in awards,(name,key)
        for lemma in ("everyCredit","everyReceipt","riskAgreement","routes500",
                      "fixedAward_iff","updatedAward_iff","closedAward_iff","absent91"):
            assert sale+lemma in awards,(name,lemma)
    seller="Obligations.Audit.BookSeller."
    for name in ("seller105","uniqueSeller"):
        reviewed=reach(nodes,seller+name,True)
        for key in ("4.1/3","4.4/1","4.10/1","4.11/3","4.11/4"):
            assert points[key] in reviewed,(name,key)
        for lemma in ("everySale","firstClean","paidEq","unpaidEq","evalOk","reconcile"):
            assert seller+lemma in reviewed,(name,lemma)
        assert "Obligations.Audit.WarrantyClaims.claims_exact" in reviewed
    lodged="Obligations.Audit.BookLodgeClaims."
    for name,keys in {
        "unique105": ("2.15/3","2.24/1","2.24/1/3"),
        "designated105": ("2.15/1","2.24/1"),
        "stable105": ("2.15/2",),
        "invariant105": (),
        "unknown105": ()
    }.items():
        joined=reach(nodes,lodged+name,True)
        for key in keys+("2.24/2","4.10/1","4.11/3","4.11/4"):
            assert points[key] in joined,(name,key)
        assert seller+"seller105" in joined
    fine="Obligations.Audit.BookLodgeScale."
    for name in ("receipt105","query105"):
        exact=reach(nodes,fine+name,True)
        for key in ("2.15/3","2.24/1","2.24/2","4.10/1","4.11/3","4.11/4"):
            assert points[key] in exact,(name,key)
        for lemma in ("reduced","criterion","representable","compare105","least105","refineFile"):
            assert fine+lemma in exact,(name,lemma)
        assert seller+"seller105" in exact
    records="Obligations.Audit.BookJointRecords."
    for name in ("triples105","five105"):
        together=reach(nodes,records+name,True)
        for key in ("2.15/3","2.24/1","2.24/2","4.10/1","4.11/3","4.11/4"):
            assert points[key] in together,(name,key)
        for lemma in ("joint105","core105","linked105","payment","Conflict.twoMoney",
                      "Conflict.twoIntervals","balance105","equivalent105"):
            assert records+lemma in together,(name,lemma)
        assert "Obligations.Audit.PaymentConsistency.distribution_realizable" in together
        assert seller+"seller105" in together
    rules="Obligations.Audit.BookRuleClosure."
    for name in ("closure105","diagnosis105"):
        together=reach(nodes,rules+name,True)
        for key in ("2.15/3","2.24/1","2.24/2","4.10/1","4.11/3","4.11/4"):
            assert points[key] in together,(name,key)
        for lemma in ("ready105","priceCriterion","snapshot","calculate","exactCheck","tariff",
                      "independent","sound105","category"):
            assert rules+lemma in together,(name,lemma)
        assert records+"linked105" in together
        assert "Obligations.Audit.PaymentConsistency.distribution_realizable" in together
        assert seller+"seller105" in together
    orders="Obligations.Audit.BookSourceOrders."
    for name in ("uniform105","stable105","moving105","shared105"):
        together=reach(nodes,orders+name,True)
        for key in ("1.2/1","2.1/§"):
            assert points[key] in together,(name,key)
        for lemma in ("proper","chosen"):
            assert orders+lemma in together,(name,lemma)
        if name=="uniform105":
            for lemma in ("certificate105","joint_iff"):
                assert "Obligations.Audit.BookDiagnosis.Filing."+lemma in together
        if name in ("moving105","shared105"):
            assert "Obligations.Audit.BookDiagnosis.Positive.batch_iff" in together
            assert orders+"branchSpec" in together
    shared="Obligations.Audit.BookSharedSources."
    for name in ("joint105","repeated105","restored105","conflict105"):
        together=reach(nodes,shared+name,True)
        for key in ("1.2/1","2.1/§"):
            assert points[key] in together,(name,key)
        for lemma in ("amountsExact","traceExact","jointExact","pairsExact","dataExact"):
            assert shared+lemma in together,(name,lemma)
        for lemma in ("certificate105","joint_iff"):
            assert "Obligations.Audit.BookDiagnosis.Filing."+lemma in together
        if name!="joint105":
            assert shared+"optimized" in together
        if name=="conflict105":
            assert shared+"twoRows" in together
    author="Obligations.Audit.BookAuthorSources."
    for name in ("exact105","once105","independent105","contrast105","repeated105","restored105"):
        together=reach(nodes,author+name,True)
        for key in ("1.2/1","2.1/§","1.4/2","1.6/1","1.6/2"):
            assert points[key] in together,(name,key)
        for lemma in ("certificate","archiveExact","workFields","finalExact","chosen","firstLate"):
            assert author+lemma in together,(name,lemma)
        assert "Obligations.Audit.BookAuthorArchive.fromWorld" in together
        if name=="independent105":
            for lemma in ("each105","authorityBranches"):
                assert author+lemma in together,(name,lemma)
    remedy="Obligations.Audit.BookRemedyRegister."
    for name in ("exact105","every105","different105","verdict105","unknown105","fixed105","absence105"):
        together=reach(nodes,remedy+name,True)
        for key in ("1.4/1","1.4/2","1.5/§","1.6/2"):
            assert points[key] in together,(name,key)
        for lemma in ("buyerList","contractor","selected","sameData","bounds105","fromArchive","reportExact"):
            assert remedy+lemma in together,(name,lemma)
        for lemma in ("BookGround.full105","BookAuthorArchive.fromWorld","BookFill.close_exact",
                      "BookRemedies.binding_sale","BookRemedies.conserved","BookFill.ChargeTests.checked_balances"):
            assert "Obligations.Audit."+lemma in together,(name,lemma)
        if name not in ("exact105","different105"):
            for lemma in ("sameSheets","allOrders","options"):
                assert remedy+lemma in together,(name,lemma)
    choice="Obligations.Audit.BookChoiceGroups."
    for name in ("some105","every105","strict105","conflict105","buyer105","accepted105"):
        together=reach(nodes,choice+name,True)
        for key in ("1.4/1","1.4/2","1.5/§","1.6/2"):
            assert points[key] in together,(name,key)
        for lemma in ("exact105","recover","readResult","bounds105","fromArchive","resultExact"):
            assert choice+lemma in together,(name,lemma)
        for lemma in ("BookGround.full105","BookRemedyRegister.reportExact"):
            assert "Obligations.Audit."+lemma in together,(name,lemma)
    for lemma in ("sameSource","sameSheets","shared105","every105","resolveExact"):
        assert choice+lemma in reach(nodes,choice+"accepted105",True),lemma
    scope="Obligations.Audit.BookPrioritySheet."
    for name in ("joint105","decision105","audit105","pair105","distinction105"):
        together=reach(nodes,scope+name,True)
        for key in ("1.2/2","1.2/3","1.4/1","1.4/2","1.5/§","1.6/2"):
            assert points[key] in together,(name,key)
        for lemma in ("transfer","original","fields","checkedRows","recordExact","bounds105","accordExact","paymentExact"):
            assert scope+lemma in together,(name,lemma)
        if name in ("audit105","pair105","distinction105"):
            assert points["1.2/1"] in together and scope+"reasonExact" in together,name
        for lemma in ("BookGround.full105","BookFill.seven_output","BookChoiceGroups.reportExact","BookChoiceGroups.shared105"):
            assert "Obligations.Audit."+lemma in together,(name,lemma)
    bond="Obligations.Audit.BookNamedBond."
    for name in ("common105","decision105","crossing105","pair105","forms105","mistaken105","examples105","boundary105"):
        together=reach(nodes,bond+name,True)
        for key in ("1.3/3","3.6/1","3.6/2","3.6/3"):
            assert points[key] in together,(name,key)
        for lemma in ("separate","matching","timing","columns","replayExact","consistentExact","replaceFit","lineExact"):
            assert bond+lemma in together,(name,lemma)
        if name!="common105":
            assert scope+"audit105" in together and "Obligations.Audit.BookGround.full105" in together,name
        if name=="forms105":
            assert points["3.7/§"] in together,name
        if name in ("crossing105","boundary105"):
            assert points["3.8/1"] in together,name
            for lemma in ("hidden","calculation","maskedExact","rerunExact","routeFit"):
                assert bond+lemma in together,(name,lemma)
    pact="Obligations.Audit.BookPactRegister."
    for name in ("decision105","post105","complete105","future105","test105","swapped105","parties105"):
        together=reach(nodes,pact+name,True)
        for key in ("2.2/1","2.2/2","2.2/3"):
            assert points[key] in together,(name,key)
        for lemma in ("source","actual","reportExact","lawExact","balances","action","outside","feasibility"):
            assert pact+lemma in together,(name,lemma)
        if name in ("post105","swapped105","parties105"):
            for lemma in ("issuedExact","posting","runExact","dominates","capacity","sameExact"):
                assert pact+lemma in together,(name,lemma)
        if name in ("decision105","post105","swapped105","parties105"):
            assert bond+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
    costs="Obligations.Audit.BookCostRegister."
    for name in ("decision105","pair105","future105","gaps105","examples105"):
        together=reach(nodes,costs+name,True)
        for key in ("2.3/§","2.14/§") + (("2.2/1","2.2/2","2.2/3") if name in ("decision105","examples105","pair105") else ()):
            assert points[key] in together,(name,key)
        for lemma in ("receipt","reportExact","resolution","cleanExact","canonical"):
            assert costs+lemma in together,(name,lemma)
        if name in ("decision105","examples105"):
            assert pact+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        if name=="gaps105":assert costs+"stableExact" in together
        if name=="future105":assert costs+"identify" in together
    act="Obligations.Audit.BookActRegister."
    for name in ("decision105","pair105","future105","boundary105","private105","readings105","examples105","open105"):
        together=reach(nodes,act+name,True)
        for key in ("2.4/1","2.4/2","2.4/3"):
            assert points[key] in together,(name,key)
        for lemma in ("actual","authorityExact","compliesExact","lawfulExact","reportExact","publishExact"):
            assert act+lemma in together,(name,lemma)
        if name in ("decision105","examples105","open105"):
            assert costs+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            assert points["2.3/§"] in together,name
        if name=="open105":
            for lemma in ("privateExact","privateSplit","readingsExact"):
                assert act+lemma in together,lemma
        if name=="boundary105":assert act+"boundary" in together
    installments="Obligations.Audit.BookPartRegister."
    for name in ("decision105","pair105","two105","refusal105","replaceSources105","examples105","sharp105"):
        together=reach(nodes,installments+name,True)
        assert points["2.5/§"] in together,name
        for lemma in ("partExact","traceExact","evaluateExact","reportExact","certain"):
            assert installments+lemma in together,(name,lemma)
        if name in ("decision105","refusal105","examples105","sharp105"):
            assert act+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.3/§","2.4/1","2.4/2","2.4/3"):
                assert points[key] in together,(name,key)
            for lemma in ("finiteExact","twoSteps","coversExact","matchesExact"):
                assert installments+lemma in together,(name,lemma)
        if name=="refusal105":
            for lemma in ("complaintExact","paidOff","appendTrace"):
                assert installments+lemma in together,lemma
    receiver="Obligations.Audit.BookReceiveRegister."
    for name in ("decision105","pair105","complete105","eventual105","actual105","daily105","histories105","examples105","later105"):
        together=reach(nodes,receiver+name,True)
        for key in ("2.6/1","2.6/2"):
            assert points[key] in together,(name,key)
        for lemma in ("linked","reportExact","explainsExact","full"):
            assert receiver+lemma in together,(name,lemma)
        if name in ("decision105","complete105","eventual105","histories105","examples105","later105"):
            assert installments+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            assert points["2.5/§"] in together,name
            for lemma in ("agreesExact","constant","staticSeen","staticDate"):
                assert receiver+lemma in together,(name,lemma)
        if name=="later105":
            for lemma in ("noGap","gap","eventual","fitsExact"):
                assert receiver+lemma in together,lemma
        if name=="histories105":
            for lemma in ("identify","amounts","dayExact","increment"):
                assert receiver+lemma in together,lemma
    third="Obligations.Audit.BookThirdRegister."
    for name in ("decision105","pair105","inputs105","priority105","part105","alternatives105","examples105","boundary105"):
        together=reach(nodes,third+name,True)
        for key in ("2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6"):
            assert points[key] in together,(name,key)
        for lemma in ("correct","responsibleExact","methodsExact","postedExact","matchedExact","accountExact","sameChain"):
            assert third+lemma in together,(name,lemma)
        if name in ("decision105","examples105","boundary105"):
            assert receiver+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.5/§","2.6/1","2.6/2"):
                assert points[key] in together,(name,key)
            for lemma in ("agreeExact","staticCode","unchangedReady","unchangedDeposit"):
                assert third+lemma in together,(name,lemma)
        if name=="boundary105":assert third+"fundExact" in together
        if name=="part105":assert third+"requiredExact" in together
        if name=="alternatives105":assert third+"differsExact" in together
    terms="Obligations.Audit.BookTermRegister."
    for name in ("decision105","pair105","crossing105","periods105","examples105","persistence105"):
        together=reach(nodes,terms+name,True)
        for key in ("2.8/1","2.8/2"):
            assert points[key] in together,(name,key)
        for lemma in ("reportExact","compliesExact","scheduleExact","demandExact","posted","suppliedExact","refusalExact"):
            assert terms+lemma in together,(name,lemma)
        if name in ("decision105","examples105","persistence105"):
            assert third+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.5/§","2.6/1","2.6/2","2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6"):
                assert points[key] in together,(name,key)
            for lemma in ("agreeExact","staticEntry","staticStart"):
                assert terms+lemma in together,(name,lemma)
        if name=="persistence105":assert terms+"crossing" in together
        if name=="periods105":assert terms+"sevenThirty" in together
    earlyreg="Obligations.Audit.BookEarlyRegister."
    for name in ("decision105","pair105","contrast105","regime105","examples105","boundary105"):
        together=reach(nodes,earlyreg+name,True)
        assert points["2.9/§"] in together,name
        for lemma in ("reportExact","testExact","event","resolvesExact","validExact"):
            assert earlyreg+lemma in together,(name,lemma)
        assert "Obligations.Audit.BookEarly.open_question" in together,name
        if name in ("decision105","examples105","boundary105"):
            assert terms+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.5/§","2.6/1","2.6/2","2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6","2.8/1","2.8/2"):
                assert points[key] in together,(name,key)
            for lemma in ("agreeExact","stepEntry","stepRead","stepRow"):
                assert earlyreg+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("regime","contrast105","cannotRepeat","onset","flaggedExact","firstReached"):
                assert earlyreg+lemma in together,(name,lemma)
    sitereg="Obligations.Audit.BookSiteRegister."
    for name in ("decision105","pair105","site105","wire105","refusal105","examples105","boundary105"):
        together=reach(nodes,sitereg+name,True)
        for key in ("2.10/1","2.10/2",*(f"2.10/1/{i}" for i in range(1,7))):
            assert points[key] in together,(name,key)
        for lemma in ("noCollision","originExact","recordsExact","accountsExact","bearers","traceExact",
                      "recover","strip","replay","explainsExact","reviewExact"):
            assert sitereg+lemma in together,(name,lemma)
        assert "Obligations.Audit.BookSite.scope" in together,name
        if name in ("decision105","examples105","boundary105"):
            assert earlyreg+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.5/§","2.6/1","2.6/2","2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6","2.8/1","2.8/2","2.9/§"):
                assert points[key] in together,(name,key)
        if name=="boundary105":
            for lemma in ("wire105","refusal105","project","readingGap","splitBill","atSite"):
                assert sitereg+lemma in together,(name,lemma)
            assert earlyreg+"onset" in together
    fxreg="Obligations.Audit.BookFXRegister."
    for name in ("decision105","pair105","profiles105","amount105","variation105","bridge105","examples105","boundary105"):
        together=reach(nodes,fxreg+name,True)
        for key in ("2.11/1","2.11/2","2.11/3"):
            assert points[key] in together,(name,key)
        for lemma in ("reportExact","tiedExact","lineExact","describesExact","rowsExact","constantExact",
                      "datesExact","answerExact","equivalentExact","selectedExact","injective"):
            assert fxreg+lemma in together,(name,lemma)
        assert sitereg+"project" in together,name
        if name in ("decision105","examples105","boundary105"):
            assert sitereg+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.5/§","2.6/1","2.6/2","2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6","2.8/1","2.8/2","2.9/§",
                        "2.10/1","2.10/2",*(f"2.10/1/{i}" for i in range(1,7))):
                assert points[key] in together,(name,key)
        if name=="boundary105":
            for lemma in ("diverge","variation","bridge","pricedAt","constantRate","conditionalExact"):
                assert fxreg+lemma in together,(name,lemma)
    yieldreg="Obligations.Audit.BookYieldRegister."
    for name in ("decision105","pair105","atPrice105","missing105","persists105","payment105","stable105","interval105","examples105","boundary105"):
        together=reach(nodes,yieldreg+name,True)
        for key in ("2.12/1","2.12/2"):
            assert points[key] in together,(name,key)
        for lemma in ("supportsExact","referenceExact","writesExact","obeysExact","raisedExact","postExact",
                      "calculatedExact","faithful","linked","lookupExact"):
            assert yieldreg+lemma in together,(name,lemma)
        assert "Obligations.Audit.UseInterestConsistency.period_realizable" in together,name
        if name in ("decision105","examples105","interval105","boundary105"):
            assert fxreg+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.5/§","2.6/1","2.6/2","2.7/1","2.7/2","2.7/3","2.7/4","2.7/5","2.7/6","2.8/1","2.8/2","2.9/§",
                        "2.10/1","2.10/2",*(f"2.10/1/{i}" for i in range(1,7)),"2.11/1","2.11/2","2.11/3"):
                assert points[key] in together,(name,key)
            assert yieldreg+"agreesExact" in together
        if name=="boundary105":
            for lemma in ("missingExact","daysMissing","sumMissing","rateExact","sameEligibility","conservation"):
                assert yieldreg+lemma in together,(name,lemma)
        if name=="interval105":
            assert yieldreg+"conditionalPrice" in together and yieldreg+"inactive" in together
    livingreg="Obligations.Audit.BookLivingRegister."
    for name in ("together105","decision105","pair105","onSheet105","separated105","merged105","claim105","examples105","boundary105"):
        together=reach(nodes,livingreg+name,True)
        assert points["2.13/§"] in together,name
        for lemma in ("accountsExact","writesExact","pricedExact"):
            assert livingreg+lemma in together,(name,lemma)
        assert "Obligations.Audit.MaintenanceConsistency.maintenance_realizable" in together,name
        if name in ("decision105","examples105","boundary105"):
            assert yieldreg+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.12/1","2.12/2","2.11/1","2.11/2","2.11/3"):
                assert points[key] in together,(name,key)
            for lemma in ("agreeExact","compareExact","fixedCut"):
                assert livingreg+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("claim105","separated","fromWindow"):
                assert livingreg+lemma in together,(name,lemma)
        if name=="merged105":
            assert livingreg+"balances" in together
    periods="Obligations.Audit.BookQueuePeriods."
    for name in ("together105","decision105","pair105","residual105","security105","examples105","boundary105"):
        together=reach(nodes,periods+name,True)
        for key in ("2.14/§","2.15/1"):
            assert points[key] in together,(name,key)
        for lemma in ("matchesExact","properExact","realized","journal","step","partsExact","orderExact"):
            assert periods+lemma in together,(name,lemma)
        if name in ("decision105","examples105","boundary105"):
            assert livingreg+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.12/1","2.12/2","2.13/§"):
                assert points[key] in together,(name,key)
            for lemma in ("testExact","compareLinesExact","stable"):
                assert periods+lemma in together,(name,lemma)
        if name in ("security105","boundary105"):
            assert points["2.15/2"] in together and periods+"between" in together
        if name=="boundary105":
            assert periods+"residual105" in together and periods+"security105" in together
    course="Obligations.Audit.BookElectionCourse."
    for name in ("together105","decision105","pair105","late105","agreement105","examples105","boundary105"):
        together=reach(nodes,course+name,True)
        for key in ("2.16/1","2.16/2","2.17/1","2.17/2"):
            assert points[key] in together,(name,key)
        for lemma in ("supportsExact","representsExact","explainsExact","followsExact","authorized","idle","noActs"):
            assert course+lemma in together,(name,lemma)
        if name in ("decision105","agreement105","examples105","boundary105"):
            assert periods+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for key in ("2.13/§","2.14/§","2.15/1"):
                assert points[key] in together,(name,key)
            for lemma in ("testExact","sameExact","stay","equalExact"):
                assert course+lemma in together,(name,lemma)
        if name in ("agreement105","examples105","boundary105"):
            for lemma in ("jointExact","oneDay","compatibleExact"):
                assert course+lemma in together,(name,lemma)
        if name=="boundary105":
            assert course+"late105" in together and course+"excludes" in together
    sharedmatrix="Obligations.Audit.BookSharedMatrix."
    for name in ("qualify105","decision105","small105","balance105","witness105","ordinary105","exception105","examples105","boundary105"):
        together=reach(nodes,sharedmatrix+name,True)
        if name in ("qualify105","decision105","exception105","examples105","boundary105"):
            for key in ("2.16/1","2.16/2","2.17/1","2.17/2","2.19/1"):
                assert points[key] in together,(name,key)
            assert course+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
            for lemma in ("moneyExact","canExact","combineExact"):
                assert sharedmatrix+lemma in together,(name,lemma)
        if name in ("decision105","small105","balance105","witness105","examples105","boundary105"):
            assert points["2.18/§"] in together,name
            for lemma in ("commonExact","peakExact","singleExact"):
                assert sharedmatrix+lemma in together,(name,lemma)
        if name=="small105":
            assert sharedmatrix+"sampled" in together
        if name in ("exception105","boundary105"):
            assert points["2.19/2"] in together,name
        if name=="boundary105":
            for lemma in ("balance105","leftAt","determinedExact","sound","unique","exception105"):
                assert sharedmatrix+lemma in together,(name,lemma)
    cuts="Obligations.Audit.BookSolidaryCuts."
    for name in ("decision105","total105","gap105","forced105","examples105","boundary105"):
        together=reach(nodes,cuts+name,True)
        for key in ("2.16/1","2.17/1","2.19/1","2.20/1","2.20/2","2.21/§"):
            assert points[key] in together,(name,key)
        assert sharedmatrix+"qualify105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("PC.unique","PC.personal","isolated","certifiedExact","groupExact",
                      "decideExact","screenExact","largestExact","claimExact","baseExact","filedExact"):
            assert cuts+lemma in together,(name,lemma)
        assert "Obligations.Audit.PluralConsistency.solidary_realizable" in together
        if name=="boundary105":
            for lemma in ("gap105","individual105","assess105","total105","byDebtor"):
                assert cuts+lemma in together,(name,lemma)
    regression="Obligations.Audit.BookRecourseCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,regression+name,True)
        for key in ("2.20/1","2.20/2","2.21/§","2.22/1","2.22/3"):
            assert points[key] in together,(name,key)
        assert cuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("readyExact","consequencesExact","completeExact","payments","acceptsExact","enoughExact"):
            assert regression+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["2.22/2"] in together
            for lemma in ("payer105","amount105","fixed105","balance105","balanceAt","allowsExact","fixedExact"):
                assert regression+lemma in together,(name,lemma)
    creditors="Obligations.Audit.BookCreditorCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,creditors+name,True)
        for key in ("2.16/1","2.17/1","2.19/1","2.23/1","2.23/3","2.23/4"):
            assert points[key] in together,(name,key)
        assert sharedmatrix+"qualify105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("solutionExact","paid","distribution","possibleExact","probeExact","testExact",
                      "atExact","translate","lowerExact","truncate","candidate"):
            assert creditors+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["2.23/2"] in together
            for lemma in ("gap105","separate105","balance105","gap","personal"):
                assert creditors+lemma in together,(name,lemma)
    depositcuts="Obligations.Audit.BookDepositCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,depositcuts+name,True)
        for key in ("2.23/1","2.24/1","2.24/1/1","2.24/1/2","2.24/1/3","2.24/1/4","2.24/1.1","2.24/2","2.24/3"):
            assert points[key] in together,(name,key)
        assert sharedmatrix+"qualify105" in together and "Obligations.Audit.BookGround.full105" in together,name
        assert creditors+"probeExact" in together
        for lemma in ("soundExact","back","receipt","credit","proceeds","visible","exactLog","stamps","update"):
            assert depositcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["2.23/4"] in together
            for lemma in ("blocked105","conflict105","balance105","return105","distribute105",
                          "findReturn","findCollection","restored","exclusive"):
                assert depositcuts+lemma in together,(name,lemma)
    triggercuts="Obligations.Audit.BookTriggerCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,triggercuts+name,True)
        for key in ("2.23/1","2.24/2","2.24/3","2.25/§"):
            assert points[key] in together,(name,key)
        assert depositcuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("testExact","agreesExact","encodeExact","missing","keyExact","elapsed","enabledExact"):
            assert triggercuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("pairs105","forced105","split105","gap105","recover105","identified",
                          "strictGap","pairExact","splitExact","forced","counted","failed"):
                assert triggercuts+lemma in together,(name,lemma)
            assert depositcuts+"findReturn" in together
    exchanges="Obligations.Audit.BookExchangeCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,exchanges+name,True)
        for key in ("2.24/3","2.25/§","2.26/2","2.26/3"):
            assert points[key] in together,(name,key)
        assert triggercuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("analyze","wholeExact","compatibleExact","rightsAt","lawfulExact","initial","cap",
                      "exactBound","missed","dominates","limitExact","goods","money"):
            assert exchanges+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("2.26/1","2.26/4"):
                assert points[key] in together,(name,key)
            for lemma in ("contrast105","risk105","refusal105"):
                assert exchanges+lemma in together,(name,lemma)
    accessorycuts="Obligations.Audit.BookAccessoryCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,accessorycuts+name,True)
        for key in ("2.24/3","2.25/§","2.26/2","2.26/3","3.1/1","3.1/2","3.1/3","3.1/4"):
            assert points[key] in together,(name,key)
        assert exchanges+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("reviewExact","certify","compareExact","sameLimitAt","sameCapacity","invalidLoan",
                      "next","possible","bound","difference","zeroExact","policyLimit","gain"):
            assert accessorycuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("loan105","extension105","difference105","recovery105"):
                assert accessorycuts+lemma in together,(name,lemma)
    penaltycuts="Obligations.Audit.BookPenaltyCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,penaltycuts+name,True)
        for key in ("2.26/3","3.1/1","3.2/1","3.3/§","3.4/1","3.5/1","3.5/2","3.5/3"):
            assert points[key] in together,(name,key)
        assert accessorycuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("exactTest","assessed","sourceExact","historyExact","explainsExact","bounds"):
            assert penaltycuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("3.2/2","3.4/2"):
                assert points[key] in together,(name,key)
            for lemma in ("base105","range105","forecast105","contrast105"):
                assert penaltycuts+lemma in together,(name,lemma)
    suretycuts="Obligations.Audit.BookSuretyCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,suretycuts+name,True)
        for key in ("2.26/3","3.1/1","3.2/1","3.3/§","3.4/1","3.5/3","3.6/1","3.6/3","3.8/4"):
            assert points[key] in together,(name,key)
        assert penaltycuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("amount","single","dispute","support","ledgerExact","image","cross","shape","step","decision"):
            assert suretycuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("waiver105","release105"):
                assert suretycuts+lemma in together,(name,lemma)
    subrogcuts="Obligations.Audit.BookSubrogCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,subrogcuts+name,True)
        for key in ("2.26/3","3.5/3","3.6/3","3.8/4","3.9/1","3.9/2","3.9/5","3.10/3"):
            assert points[key] in together,(name,key)
        assert suretycuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("recordExact","splitPayment","paidMore","principal","transferExact","windowExact","scanExact",
                      "defenceExact","proceedsExact","estateExact","exactPayment","covered"):
            assert subrogcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("3.9/3","3.9/4","3.10/1","3.10/2"):
                assert points[key] in together,(name,key)
            for lemma in ("interval105","mixedTransfer","risk","orders"):
                assert subrogcuts+lemma in together,(name,lemma)
    warningcuts="Obligations.Audit.BookWarningCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,warningcuts+name,True)
        for key in ("2.26/3","3.5/3","3.6/3","3.8/4","3.9/1","3.9/2","3.10/3","3.11/1"):
            assert points[key] in together,(name,key)
        assert subrogcuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("erase","direction","impact","invariant","credited","choiceExact","refundExact",
                      "orderExact","fitsExact","inspectExact","auditExact","checkExact","valueExact"):
            assert warningcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.11/2"] in together,name
            for lemma in ("payment105","fullRefund","priceExact","sale105","grounded105"):
                assert warningcuts+lemma in together,(name,lemma)
    dischargecuts="Obligations.Audit.BookDischargeCuts."
    for name in ("decision105","examples105","boundary105","mismatch105","corrected105"):
        together=reach(nodes,dischargecuts+name,True)
        for key in ("2.26/3","3.8/4","3.9/1","3.11/1","3.12/1","3.12/2","3.12/3","3.12/5"):
            assert points[key] in together,(name,key)
        assert warningcuts+"grounded105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("verifyExact","identify","checkExact","continuityOf","coveredAmount","unchanged"):
            assert dischargecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("3.12/4","3.12/6"):
                assert points[key] in together,(name,key)
            for lemma in ("priority105","principal105","transferred105","exactAfter","uniqueAfter","amountExact","inspectExact"):
                assert dischargecuts+lemma in together,(name,lemma)
        if name=="corrected105":
            for lemma in ("mismatch105","postingExact","correctedExact"):
                assert dischargecuts+lemma in together,(name,lemma)
    promisecuts="Obligations.Audit.BookPromiseCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,promisecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.13/2","3.13/3","3.13/4"):
            assert points[key] in together,(name,key)
        assert dischargecuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("routeExact","exactResult","rawExact"):
            assert promisecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.13/5"] in together
            for lemma in ("trial105","unique105","compare105","threshold","alternatives"):
                assert promisecuts+lemma in together,(name,lemma)
    autonomycuts="Obligations.Audit.BookAutonomyCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,autonomycuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.13/2","3.13/3","3.13/4","3.14/1","3.14/2","3.14/3"):
            assert points[key] in together,(name,key)
        assert promisecuts+"trial105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("unaffected","stableExact","directions","payment","reviewed"):
            assert autonomycuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("inverse105","unique105","recover105","switch"):
                assert autonomycuts+lemma in together,(name,lemma)
    revokecuts="Obligations.Audit.BookRevokeCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,revokecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4"):
            assert points[key] in together,(name,key)
        assert autonomycuts+"boundary105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("firstExact","claimExact","gapOf","timeline","missingConsent","raw","distinguish"):
            assert revokecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("timing105","unique105"):
                assert revokecuts+lemma in together,(name,lemma)
    paircuts="Obligations.Audit.BookPairCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,paircuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2"):
            assert points[key] in together,(name,key)
        assert revokecuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("moveExact","answer","distinguish"):
            assert paircuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("transfer105","earlier105","unique105","moveNecessary","noSlack","exactHistory"):
                assert paircuts+lemma in together,(name,lemma)
    dispatchcuts="Obligations.Audit.BookDispatchCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,dispatchcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§"):
            assert points[key] in together,(name,key)
        assert paircuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("compare","scanExact","timelyExact","test","distinctRows"):
            assert dispatchcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("timing105","unique105","hidden"):
                assert dispatchcuts+lemma in together,(name,lemma)
    reviewcuts="Obligations.Audit.BookReviewCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,reviewcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3"):
            assert points[key] in together,(name,key)
        assert dispatchcuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("submission","exactDates","clockExact","alignedReport","accepted","replay","rawAgreement","prompt"):
            assert reviewcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.18/1"] in together
            for lemma in ("calendar105","unique105","objection","mismatch","samples","sequence","choices"):
                assert reviewcuts+lemma in together,(name,lemma)
    pausecuts="Obligations.Audit.BookPauseCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,pausecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5"):
            assert points[key] in together,(name,key)
        assert reviewcuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("verified","rules","byDeadline","range","endpoint","balances","checkedExact"):
            assert pausecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.21/4"] in together
            for lemma in ("unique105","losses105","conserved105","identified","oldAndNew","counted","costs","early","delivery"):
                assert pausecuts+lemma in together,(name,lemma)
    closecuts="Obligations.Audit.BookCloseCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,closecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2"):
            assert points[key] in together,(name,key)
        assert pausecuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("established","document","comparison","amount","firstAfterPayment","screenedPayments","balance","consentOnly"):
            assert closecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.24/1"] in together
            for lemma in ("unique105","retained","splitPayment","mismatch","payments"):
                assert closecuts+lemma in together,(name,lemma)
    earnestcuts="Obligations.Audit.BookEarnestCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,earnestcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4"):
            assert points[key] in together,(name,key)
        assert closecuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("checked","audit","assessed","proved","posting","postedTrace","totals","reconciled","agree"):
            assert earnestcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.25/4"] in together and points["3.27/2"] in together
            for lemma in ("ambiguous105","bothReadings","conserved","uniqueBasis","records","finalReturn","purpose"):
                assert earnestcuts+lemma in together,(name,lemma)
    assetcuts="Obligations.Audit.BookAssetCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,assetcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§"):
            assert points[key] in together,(name,key)
        assert earnestcuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("valid","opened","crossed","reconciled","kept","personal","guarded","oldCut","feeBalance"):
            assert assetcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert points["3.28/§"] in together and points["4.1/4"] in together
            for lemma in ("alternative105","overlap105","mask","incompatible","ledger","qualifies","custody","fees","noShift"):
                assert assetcuts+lemma in together,(name,lemma)
    papercuts="Obligations.Audit.BookPaperCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,papercuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§"):
            assert points[key] in together,(name,key)
        assert assetcuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("continued","timeline","outcome","exactDates","one","stages"):
            assert papercuts+lemma in together,(name,lemma)
        if name=="boundary105":
            assert papercuts+"unique105" in together
            for lemma in ("letters","cleared","finished105","limits105","half105","divided","retained","copies","controls"):
                assert papercuts+lemma in together,(name,lemma)
    assentcuts="Obligations.Audit.BookAssentCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,assentcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1"):
            assert points[key] in together,(name,key)
        assert papercuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("eligible","payment","overflow","byNature","instrument","downstream","compliance","statutoryCriterion","saleCriterion","material"):
            assert assentcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("4.7/2","4.7/4","4.7/5"):
                assert points[key] in together,(name,key)
            for lemma in ("unique105","inverse105","sameReport","duplicate","compare","adverse","identities","approvals"):
                assert assentcuts+lemma in together,(name,lemma)
    datecuts="Obligations.Audit.BookDateCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,datecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2"):
            assert points[key] in together,(name,key)
        assert assentcuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("timing","acquiredFirst","scheduled","exactMarks","partialInfo","visible","exactWindow","entry","source","observations","reduce"):
            assert datecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("4.8/1","4.9/1"):
                assert points[key] in together,(name,key)
            for lemma in ("publicity","form","delayed","translate"):
                assert datecuts+lemma in together,(name,lemma)
    pricecuts="Obligations.Audit.BookPriceCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,pricecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3"):
            assert points[key] in together,(name,key)
        assert datecuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("compute","rangeOf","formation","ledger","booked","quoted","restore","accounting","distinct","paid"):
            assert pricecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for lemma in ("twice","inverse105"):
                assert pricecuts+lemma in together,(name,lemma)
    riskcuts="Obligations.Audit.BookRiskCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,riskcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3"):
            assert points[key] in together,(name,key)
        assert pricecuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("settlement","guarantee","amounts","costRule"):
            assert riskcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("4.11/1","4.11/2","4.11/4"):
                assert points[key] in together,(name,key)
            for lemma in ("bounds105","reconcile","one","compare","reject","risks"):
                assert riskcuts+lemma in together,(name,lemma)
    incomingcuts="Obligations.Audit.BookIncomingCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,incomingcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3","4.12/1","4.13/§"):
            assert points[key] in together,(name,key)
        assert riskcuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("handoff","paired","cuts","witness","forms","payments","defence","recovered","previous"):
            assert incomingcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("4.12/2","4.12/3","4.12/4"):
                assert points[key] in together,(name,key)
            for lemma in ("modes","distinguish105"):
                assert incomingcuts+lemma in together,(name,lemma)
    packagecuts="Obligations.Audit.BookPackageCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,packagecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3","4.12/1","4.13/§","4.14/1","4.15/1"):
            assert points[key] in together,(name,key)
        assert incomingcuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("inventory","applyRule","cash","additional","priority","security","limit","previous"):
            assert packagecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("4.14/2","4.14/3","4.15/2","4.16/§"):
                assert points[key] in together,(name,key)
            for lemma in ("contrast","single","noVote","examples","comparison","withheld","inverse105"):
                assert packagecuts+lemma in together,(name,lemma)
    losscuts="Obligations.Audit.BookLossCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,losscuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3","4.12/1","4.13/§","4.14/1","4.15/1","5.1/3","5.1/4","5.2/2"):
            assert points[key] in together,(name,key)
        assert packagecuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("selected","splitAward","pricing","saved","inversePrices","compatible","amount","workAt","offsets"):
            assert losscuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("5.1/1","5.1/5","5.1/6","5.2/3","5.3/1"):
                assert points[key] in together,(name,key)
            for lemma in ("initial","identify","ambiguity","balance","positive","threatWindow","repeatHead","inverse105"):
                assert losscuts+lemma in together,(name,lemma)
    balancecuts="Obligations.Audit.BookBalanceCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,balancecuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3","4.12/1","4.13/§","4.14/1","4.15/1","5.1/3","5.1/4","5.2/2","5.4/2","5.4/3","5.4/4","5.4/6","5.8/2","5.9/2"):
            assert points[key] in together,(name,key)
        assert losscuts+"examples105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("episode","threshold","sumDue","cleared","bound","protection","balanceRange"):
            assert balancecuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("5.4/5","5.5/3","5.6/§","5.7/§","5.8/3","5.8/4"):
                assert points[key] in together,(name,key)
            for lemma in ("extra","priority","overlap","regress","released","compounded","inverse105","overlapValue"):
                assert balancecuts+lemma in together,(name,lemma)
    faultcuts="Obligations.Audit.BookFaultCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,faultcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3","4.12/1","4.13/§","4.14/1","4.15/1","5.1/3","5.1/4","5.2/2","5.4/2","5.4/3","5.4/4","5.4/6","5.8/2","5.9/2","5.10/1","5.10/3","5.11/§","5.12/§","5.13/2","5.14/1","5.15/1"):
            assert points[key] in together,(name,key)
        assert balancecuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("rangeOf","route","business","reduction","matchesAmount","barrier","without","resumption"):
            assert faultcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("5.10/2","5.10/4","5.14/2","5.15/2","5.16/1","5.16/2","5.16/4","5.16/5"):
                assert points[key] in together,(name,key)
            for lemma in ("closure","eligible","separate","noThird","distinction","inverse105"):
                assert faultcuts+lemma in together,(name,lemma)
    endcuts="Obligations.Audit.BookEndCuts."
    for name in ("decision105","examples105","boundary105"):
        together=reach(nodes,endcuts+name,True)
        for key in ("2.26/3","3.8/4","3.11/1","3.12/3","3.13/1","3.14/1","3.14/2","3.14/3","3.15/1","3.15/2","3.15/3","3.15/4","3.16/1","3.16/2","3.17/§","3.18/2","3.19/1","3.19/2","3.19/3","3.20/§","3.21/1","3.21/2","3.21/3","3.21/5","3.22/1","3.22/2","3.23/1","3.23/2","3.23/3","3.24/2","3.25/1","3.25/2","3.25/3","3.26/1","3.26/2","3.27/1","3.27/3","3.27/4","4.2/§","4.3/2","4.4/3","4.5/§","4.6/1","4.6/2","4.7/1","4.8/2","4.9/2","4.10/1","4.10/2","4.10/3","4.11/3","4.12/1","4.13/§","4.14/1","4.15/1","5.1/3","5.1/4","5.2/2","5.4/2","5.4/3","5.4/4","5.4/6","5.8/2","5.9/2","5.10/1","5.10/3","5.11/§","5.12/§","5.13/2","5.14/1","5.15/1","6.1/1","6.2/2","6.3/§"):
            assert points[key] in together,(name,key)
        assert faultcuts+"decision105" in together and "Obligations.Audit.BookGround.full105" in together,name
        for lemma in ("previousRange","interval","timing"):
            assert endcuts+lemma in together,(name,lemma)
        if name=="boundary105":
            for key in ("6.1/2","6.1/3","6.7/§","6.10/1","6.10/2","6.11/2","6.11/3","6.12/1","6.12/2","6.13/§"):
                assert points[key] in together,(name,key)
            for lemma in ("records","sides","branches","risks","inverse105"):
                assert endcuts+lemma in together,(name,lemma)
    joint="Obligations.Audit.BookJointTheory."
    combined=reach(nodes,joint+"complete105",True)
    for proof in ("reviewed105","readings105","histories105","preserving","gaps","range","controls105"):
        assert joint+proof in combined,proof
    for proof in ("realization","nonempty","unresolved","resolved"):
        assert "Obligations.Audit.BookSemantic."+proof in combined,proof
    for key,proof in points.items():
        assert proof in nodes[joint+"reviewedPoints"][2] and proof in combined,key
    for proof in ("reviewedPoints","author105","checked","close","exactCriterion"):
        assert joint+proof in combined,proof
    assert "Obligations.Audit.BookGround.full105" in combined
    # Every reported intersection is backed by two paths to the very same name.
    def distance(p,n):
        d=0
        while n!=p:
            n=paths[p][n]
            d+=1
        return d
    print("point\tselected\tregistered\tshared\tmodels\tpointDistance\tmodelDistance\tinProof")
    for key,p in points.items():
        root=roots[key.split("/")[0]]
        common=defs[p]&defs[root]
        n=min(common,key=lambda x:(freq[x],distance(p,x)+distance(root,x),x)) if common else "-"
        print(key,p,root,n,freq[n],distance(p,n) if common else "-",distance(root,n) if common else "-",
              int(p in used),sep="\t")

if __name__=="__main__":
    if sys.argv[1:]==["--lean"]:
        collector()
    else:
        main(sys.argv[1])
