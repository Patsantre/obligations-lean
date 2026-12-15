import Audit.BookThirdRegisterShared
namespace Obligations.Audit.BookThirdRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

def check := BookReceiveRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => fits w.2 && agree x.2 w.2

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookReceiveRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,agreeExact]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookReceiveRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩

open ThirdPartyPayment BookReceipt SubstitutePerformance
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit
local notation "OK" => check delta f g a m mail gs x xs detail prices limit

theorem inputs105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) :
    BookReceiveRegister.fits w.1.2 = true ∧ w.2.basis = .independentUncompensatedInterest := by
  obtain ⟨u,v⟩ := (together105 ..).mp h
  have r := ((BookReceiveRegister.together105 ..).mp u).2
  exact ⟨(r w.1 (List.mem_map.mpr ⟨w,mem,rfl⟩)).1,(basisExact _).mp (v w mem).1⟩

def recover (b : Balance) (fund : Nat) : Recovery :=
  (PrincipalShares.mk b.seller b.payer).recover fund

theorem fundExact (n m fund : Nat) (a : n ≤ 1500) (b : m ≤ 1500) :
    recover (balance .independentUncompensatedInterest n) fund ≠
      recover (balance .independentUncompensatedInterest m) fund ↔
    n ≠ m ∧ 3000 - max n m < fund := by
  obtain ⟨x1,_,_⟩ := numerical .independentUncompensatedInterest n
  obtain ⟨x2,_,_⟩ := numerical .independentUncompensatedInterest m
  constructor
  · intro diff
    have ne : n ≠ m := fun e => by subst m; exact diff rfl
    refine ⟨ne,?_⟩
    by_cases yes : 3000 - max n m < fund
    · exact yes
    have left : fund ≤ 3000 - n := by omega
    have right : fund ≤ 3000 - m := by omega
    apply False.elim
    apply diff
    simp [recover,PrincipalShares.recover,x1,x2,Nat.min_eq_right left,Nat.min_eq_right right]
  rintro ⟨ne,gt⟩ eq
  have e := congrArg Recovery.toOriginal eq
  simp only [recover,PrincipalShares.recover,x1,x2] at e
  omega

theorem priority105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) (d fund : Nat) :
    let r := chain w.1.2 w.2.basis d
    recover r.1 fund ≠ recover r.2 fund ↔
      (BookReceiveRegister.entry w.1.2 d).common = none ∧ 1500 < fund := by
  obtain ⟨ok,b⟩ := inputs105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit h w mem
  let u := w.1.2
  have cash := ((BookReceiveRegister.fitsExact u).mp ok).1
  have lo := (flow_bounds u.route (BookReceiveRegister.tender u) (Nat.le_refl d)).2
  have hi := (flow_bounds (broad u.route) (BookReceiveRegister.tender u) (Nat.le_refl d)).2
  change credit (broad u.route) d (BookReceiveRegister.tender u) ≤ u.route.cash.amount at hi
  rw [cash] at lo hi
  have s : (BookReceiveRegister.entry u d).shown ≤ 1500 := lo
  have l : (BookReceiveRegister.entry u d).liberal ≤ 1500 := hi
  rw [b]
  simp only [chain,fundExact _ _ _ s l]
  have tie := ((BookReceiveRegister.explainsExact u d _).mpr rfl).2.2.1
  have high (e : (BookReceiveRegister.entry u d).common = none) :
      (BookReceiveRegister.entry u d).liberal = 1500 := by
    obtain ⟨p,t,_⟩ := (BookReceiveRegister.gap u d).mp e
    rw [cash] at t
    rw [(BookReceiveRegister.amounts u ok d).2,if_pos p,if_pos t]
  by_cases gap : (BookReceiveRegister.entry u d).common = none
  · have ne : (BookReceiveRegister.entry u d).shown ≠ (BookReceiveRegister.entry u d).liberal := by
      intro e
      rw [if_pos e.symm] at tie
      cases gap.symm.trans tie
    rw [and_iff_right ne,and_iff_right gap,high gap,Nat.max_eq_right s]
  have eq : (BookReceiveRegister.entry u d).liberal = (BookReceiveRegister.entry u d).shown := by
    by_cases q : (BookReceiveRegister.entry u d).liberal = (BookReceiveRegister.entry u d).shown
    · exact q
    exact False.elim (gap (tie.trans (if_neg q)))
  exact iff_of_false (fun k => k.1 eq.symm) (fun k => gap k.1)

end Obligations.Audit.BookThirdRegister
