import Audit.EvidenceCopies
import Audit.NoticeJudgment

deriving instance DecidableEq for Obligations.ClaimTransfer.Notice

namespace Obligations.Audit.NoticeCopies
open ClaimTransfer ClaimTransfer.Defences Consistency NoticeDefences NoticeScenarios
open IndependentGuarantee.Presentation (Delivery)
open Surety (Moment)
open EvidenceCopies

variable {D K P I : Type}

abbrev Copy (D K P : Type) := D × Notice K P
abbrev Item (D K P : Type) := Entry D (Notice K P) Delivery

def encode (x : Copy D K P) : Item D K P :=
  ⟨x.1,{x.2 with delivery := .unproved},
    if x.2.delivery = .unproved then none else some x.2.delivery⟩

def letter (x : Item D K P) : Notice K P :=
  {x.body with delivery := x.value.getD .unproved}

theorem roundtrip (x : Copy D K P) : letter (encode x) = x.2 := by
  rcases x with ⟨id,n⟩
  have eq : (encode (id,n)).value.getD .unproved = n.delivery := by
    cases h : n.delivery <;> simp [encode,h,Option.getD]
  rw [letter,eq]; rfl

variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (copies : List (Copy D K P))

def inventory := compact (copies.map encode)

def letters := (inventory copies).map letter

def prepare : Option (List (Notice K P)) :=
  if check (copies.map encode) then some (letters copies) else none

theorem rejected : prepare copies = none ↔ ¬ ∃ f, Fits (copies.map encode) f := by
  rw [← EvidenceCopies.rejected]
  unfold prepare
  cases check (copies.map encode) <;> simp

theorem replay (x : Copy D K P) (h : x ∈ copies) : prepare (x::copies) = prepare copies := by
  have mem := List.mem_map.mpr (show ∃ a ∈ copies, encode a = encode x from ⟨x,h,rfl⟩)
  simp only [prepare,letters,inventory,List.map_cons,repeated_check _ _ mem,duplicate _ _ mem]

theorem record (ok : prepare copies = some ns) (x : Copy D K P) (h : x ∈ copies) :
    ∃ y ∈ inventory copies, y.key = x.1 ∧ letter y ∈ ns ∧
      y.body = {x.2 with delivery := .unproved} ∧
      (x.2.delivery ≠ .unproved → letter y = x.2) := by
  unfold prepare at ok
  split at ok
  · rename_i valid
    cases ok
    obtain ⟨y,hy,k,b,v⟩ := covers _ ((check_exact _).mp valid) (encode x)
      (List.mem_map.mpr ⟨x,h,rfl⟩)
    refine ⟨y,hy,k,List.mem_map.mpr ⟨y,hy,rfl⟩,b,?_⟩
    intro known
    have e : y.value = some x.2.delivery := by simpa [encode,known] using v
    rw [letter,b,e]
    rfl
  · contradiction

variable [DecidableEq I]
variable (c : Series K P I) (t : Moment) (file : Record K P) (days : List Moment)

/-- Копии задают всю подборку писем к делу. Сверяем её с выпиской до объединения. -/
def run :=
  if c.base.notices = copies.map Prod.snd then
    (prepare copies).map fun ns => scan (replaceLetters c ns) t file days
  else none

theorem run_exact (out) :
    run copies c t file days = some out ↔
      c.base.notices = copies.map Prod.snd ∧ Coherent (copies.map encode) ∧
      scan (replaceLetters c (letters copies)) t file days = out := by
  unfold run prepare
  split
  · split <;> simp_all [check_exact]
  · simp_all

theorem again (x : Copy D K P) (h : x ∈ copies) :
    run (x::copies) (replaceLetters c (x.2 :: c.base.notices)) t file days =
      run copies c t file days := by
  simp [run,replay copies x h,replaceLetters]

theorem verified (out) (ok : run copies c t file days = some out)
    (ns : List (Notice K P)) (o : Result K P) (hit : (ns,.ok o) ∈ out) :
    let a : Assessment (NoticeJudgment.History K P I) Unit :=
      ⟨⟨replaceLetters c ns,file⟩,t,t,()⟩
    Separate (inventory copies) ∧ Resolves t days (letters copies) ns ∧
      NoticeJudgment.model.admissible a ∧ Composition.Witness NoticeJudgment.model a o := by
  obtain ⟨_,_,rfl⟩ := (run_exact ..).mp ok
  exact ⟨separate _,((scan_exact (replaceLetters c (letters copies)) t file days ns _).mp hit).1,NoticeJudgment.scenario (replaceLetters c (letters copies)) t file days ns o hit⟩

def assigned (key : D) : List (Item D K P) → List (Notice K P) → Option (Notice K P)
  | y::ys,n::ns => if y.key = key then some n else assigned key ys ns
  | _,_ => none

theorem assigned_at (ys : List (Item D K P)) (ns : List (Notice K P))
    (distinct : Separate ys) (resolved : Resolves t days (ys.map letter) ns)
    (y : Item D K P) (hy : y ∈ ys) :
    ∃ n ∈ ns, assigned y.key ys ns = some n ∧ Resolution t days (letter y) n := by
  induction ys generalizing ns with
  | nil => cases hy
  | cons z zs ih =>
    cases resolved with
    | cons h tail =>
      cases hy with
      | head => exact ⟨_,.head _,by simp [assigned],h⟩
      | tail _ mem =>
        obtain ⟨n,hn,eq,r⟩ := ih _ distinct.2 tail mem
        exact ⟨n,.tail _ hn,by simp [assigned,Ne.symm (distinct.1 y mem),eq],r⟩

theorem shared (out) (ok : run copies c t file days = some out)
    (ns : List (Notice K P)) (v : Except Problem (Result K P)) (hit : (ns,v) ∈ out)
    (x : Copy D K P) (hx : x ∈ copies) :
    ∃ n ∈ ns, assigned x.1 (inventory copies) ns = some n ∧
      {n with delivery := .unproved} = {x.2 with delivery := .unproved} ∧
      n.delivery ≠ .unproved ∧ (x.2.delivery ≠ .unproved → n = x.2) := by
  obtain ⟨_,coherent,rfl⟩ := (run_exact ..).mp ok
  have ready : prepare copies = some (letters copies) := by
    simp [prepare,(check_exact _).mpr coherent]
  obtain ⟨y,hy,k,_,body,known⟩ := record copies ready x hx
  have resolved := ((scan_exact (replaceLetters c (letters copies)) t file days ns v).mp hit).1
  obtain ⟨n,hn,eq,r⟩ := assigned_at t days (inventory copies) ns (separate _) resolved y hy
  rw [k] at eq
  refine ⟨n,hn,eq,?_⟩
  have header : {(letter y) with delivery := .unproved} = {x.2 with delivery := .unproved} := by
    simp [letter,body]
  unfold Resolution at r
  split at r
  · rename_i uncertain
    have unknown : x.2.delivery = .unproved := by
      by_cases h : x.2.delivery = .unproved
      · exact h
      rw [known h] at uncertain
      exact uncertain
    rcases r with rfl|⟨_,_,_,_,rfl⟩ <;> exact ⟨header,by simp,fun no => False.elim (no unknown)⟩
  · subst n
    exact ⟨header,by assumption,known⟩

end Obligations.Audit.NoticeCopies
