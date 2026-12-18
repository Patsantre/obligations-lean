import BranchSupport
namespace Ledger.Branch
open Interest Allocation
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- Вторая статья учитывается ровно при подтверждении её
самостоятельного существования. Проверка суммы по исчерпанию предела. -/
def Compensation (cap claim marker : Nat) (r : Row) :=
  ∃ n, r = [marker,n] ∧ n ≤ cap ∧ n ≤ claim ∧ (n = cap ∨ n = claim)
theorem limit (c x k : Nat) (r : Row) :
    r = solution [mark k,least c x] ↔ Compensation c x k r := by
  change r = [k,min c x] ↔ _
  constructor
  · rintro rfl; exact ⟨_,rfl,by omega,by omega,by omega⟩
  · rintro ⟨n,rfl,h1,h2,h3⟩
    rw [show n = min c x by omega]

theorem file246 (t : Time) (fixed n cap second : Nat) (h : second ≤ 2) (r : Row) :
    let flag := off fixed && second == 2 && before (min n cap) (min (n+n) cap)
    Entries (factsP246 t fixed n cap second askP246) r ↔
      ∃ b, Possible second b ∧ Compensation cap
        (if on fixed then cap else n+put b n) (1+bit flag) r := by
  simp only [Entries,factsP246,openCase,all_versions _ h,singleton_iff,limit]

theorem veto_line (tag base amount : Nat) (b : Bool) :
    solution [mark tag,due b amount,mark (base+put b amount),balance amount 1] =
      if b then [tag,amount,base+amount,0] else [tag,0,base,amount] := by
  change [tag,min amount (put b amount),base+put b amount,amount-min amount (put b amount)] = _
  cases b <;> simp [put]

theorem release_line (tag : Bool) (a b : Nat) (closed : Bool) :
    solution [holds tag,holds closed,tie 1 (fun x => .rest a (x*a)),tie 1 (fun x => .rest b (x*b)),mark 25000] =
    if closed then [bit tag,1,0,0,25000] else [bit tag,0,a,b,25000] := by
  change [bit tag,bit closed,a-bit closed*a,b-bit closed*b,25000] = _
  cases closed <;> simp [bit]

/-- Запрет любого происхождения исключает уменьшение на 70000.
Неизвестен каждый из двух источников независимо. -/
theorem file258 (t : Time) (statute contract : Nat)
    (hs : statute ≤ 2) (hc : contract ≤ 2) (r : Row) :
    let flag := if on statute || on contract then 0 else if off statute && off contract then 1 else 2
    Entries (factsP258 t statute contract askP258) r ↔
    ∃ a, Possible statute a ∧ ∃ b, Possible contract b ∧
      (if a || b then r = [flag,70000,90000,0] else r = [flag,0,20000,70000]) := by
  simp only [Entries,factsP258,openCase,all_versions _ hs,all_versions _ hc,singleton_iff,veto_line]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  cases a <;> cases b <;> rfl

theorem file263 (t : Time) (rights correct : Nat) (h : rights ≤ 2) (r : Row) :
    let flag := bit (rights == 2 && on correct)
    Entries (factsP263 t rights correct askP263) r ↔
    ∃ a, Possible rights a ∧
      (if a && on correct then r = [flag,1,0,0,25000]
      else r = [flag,0,100000,12000,25000]) := by
  simp only [Entries,factsP263,openCase,all_versions _ h,singleton_iff,release_line]
  apply exists_congr
  intro a
  generalize (a && on correct) = closed
  cases closed <;> rfl

theorem file265 (t : Time) (personal delivery permanent : Nat)
    (ha : personal ≤ 2) (hb : delivery ≤ 2) (hc : permanent ≤ 2) (r : Row) :
    let maybeGone := personal != 1 && delivery != 1 && permanent != 0
    let gone := off personal && off delivery && on permanent
    let flag := bit (maybeGone && !gone)
    Entries (factsP265 t personal delivery permanent askP265) r ↔
      ∃ a, Possible personal a ∧ ∃ b, Possible delivery b ∧ ∃ c, Possible permanent c ∧
        (if !a && !b && c then r = [flag,0,0] else r = [flag,1,1]) := by
  simp only [Entries,factsP265,openCase,all_versions _ ha,all_versions _ hb,
    all_versions _ hc,singleton_iff]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply exists_congr
  intro c
  cases a <;> cases b <;> cases c <;> rfl

theorem file268 (t : Time) (fault : Nat) (h : fault ≤ 1) (r : Row) :
    Entries (factsP268 t fault askP268) r ↔
    ∃ b : Bool, (14 ≤ t.seen → b = (fault == 1)) ∧
      r = [bit (!visible t 14),bit b,if b then 5 else 1,1] := by
  have hb : bit (fault == 1) = fault := by
    have e : fault = 0 ∨ fault = 1 := by omega
    rcases e with e|e <;> subst fault <;> rfl
  simp only [Entries,factsP268,openCase]
  rw [← hb, before_known]
  simp only [singleton_iff,hb]
  apply exists_congr
  intro b
  cases b <;> simp [visible,atMost] <;> intro _ <;> rfl

theorem file269 (t : Time) (wrong except lifted : Nat) (h : except ≤ 2) (r : Row) :
    let now := live t 15 && on lifted
    let stays := on wrong
    Entries (factsP269 t wrong except lifted askP269) r ↔
    ∃ b, Possible except b ∧
      let raised := if now then (if stays then 1 else 2+bit b) else 5-bit stays
      let preserved := stays || (now && !b)
      r = [raised,if preserved then 5 else 1,if now && preserved then 5 else 1] := by
  simp only [Entries,factsP269,openCase,all_versions _ h,singleton_iff]
  apply exists_congr
  intro b
  generalize (live t 15 && on lifted) = now
  generalize on wrong = stays
  cases now <;> cases stays <;> cases b <;> rfl

end Ledger.Branch
