import Audit.CreditMoneyOrigin

namespace Obligations.Audit.CreditMoneyPosting
open BatchCounterSeries BatchCounterBands BatchCounterArchive BatchCounterClosed
open BatchCounterTotals BatchCounterOrder BatchSetoffTrace CreditMoneyOrigin
open BatchSetoffSeries (File Case)
open Setoff Surety Discharge
variable {P Q R : Type} [DecidableEq P]

theorem visible (cash : Nat → Nat) (n i j d : Nat) (vs : List (Posting P))
    (ok : checked cash n n i j (blocks j vs)) (v : Posting P) :
    v ∈ through d vs ↔ v ∈ vs ∧ v.row.day ≤ d := by
  induction vs generalizing i j with
  | nil => simp [through]
  | cons w ws ih =>
    rw [blocks,checked] at ok
    have tail := ok.2.2.2
    simp only [Block.amount,counted] at tail
    rw [through]
    split
    · rename_i le
      rw [List.mem_cons,List.mem_cons,ih _ _ tail]
      constructor
      · rintro (rfl|⟨m,h⟩)
        · exact ⟨.inl rfl,le⟩
        exact ⟨.inr m,h⟩
      rintro ⟨rfl|m,h⟩
      · exact .inl rfl
      exact .inr ⟨m,h⟩
    rename_i late
    constructor
    · intro h; contradiction
    rintro ⟨m,h⟩
    rcases List.mem_cons.mp m with rfl|e
    · contradiction
    have le := BatchCounterPrefix.later _ _ _ _ _ tail v e
    omega

theorem member (k : BatchPayments.Debt P) (vs : List (Posting P)) (p : Subsidiary.Portion) :
    p ∈ slices k vs ↔ ∃ v ∈ vs, v.target = k ∧ ∃ m ∈ v.row.entries, m.activePart = p := by
  induction vs with
  | nil => simp [slices]
  | cons v vs ih =>
    rw [slices]
    by_cases h : v.target = k
    · rw [if_pos h,ChoiceLossBook.mem_append,ih]
      simp [List.mem_map,h]
    rw [if_neg h,ih]
    simp [h]

variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P))

def certified (b : Book String P) (day : Nat) :=
  ∀ v ∈ through day vs, ∀ m ∈ v.row.entries, origin f dir a hs b.records v m

theorem full (b : Book String P) (trace : follows f dir a [] 0 hs vs)
    (last : finalBook f dir hs = some b) (day : Nat) : certified f dir a hs vs b day := by
  rw [finalBook] at last
  cases h : collect f dir [] 0 hs with
  | none => simp [h] at last
  | some rs =>
    rw [h] at last
    cases last
    intro v mv m mm
    obtain ⟨tail,e,_⟩ := BatchCounterPrefix.front vs day
    have mem : v ∈ vs := by rw [e]; exact (ChoiceLossBook.mem_append ..).mpr (.inl mv)
    obtain ⟨j,mj,p,u,z,ok,eq,w,mz,tag,date,time,pos,exc,key,mr⟩ :=
      locate f dir a [] 0 hs vs rs trace h v mem m mm
    exact ⟨j,mj,p,u,z,ok,eq,w,mz,tag,date,time,pos,exc,key,
      (ChoiceLossBook.mem_append ..).mpr (.inl mr)⟩

theorem earlier (b : Book String P) (trace : follows f dir a [] 0 hs vs)
    (day : Nat) (snap : BatchCounterAsOf.snapshot f dir hs day = some b) :
    certified f dir a hs vs b day := by
  let front := BatchCounterAsOf.notices day hs
  have t := BatchCounterAsOf.restrict f dir a hs vs day [] 0 trace
  have all : ∀ j ∈ front, j ∈ hs := by
    dsimp only [front]
    clear snap t trace
    induction hs with
    | nil => simp [BatchCounterAsOf.notices]
    | cons h hs ih =>
      rw [BatchCounterAsOf.notices]
      split
      · intro j m
        rcases List.mem_cons.mp m with rfl|e
        · exact .head _
        exact .tail _ (ih _ e)
      simp
  intro v mv m mm
  rw [BatchCounterAsOf.snapshot,finalBook] at snap
  change (collect f dir [] 0 front).map _ = some b at snap
  cases h : collect f dir [] 0 front with
  | none => simp [h] at snap
  | some rs =>
    rw [h] at snap
    cases snap
    obtain ⟨j,mj,p,u,z,ok,eq,w,mz,tag,date,time,pos,exc,key,mr⟩ :=
      locate f dir a [] 0 front _ rs t h v mv m mm
    exact ⟨j,all _ mj,p,u,z,ok,eq,w,mz,tag,date,time,pos,exc,key,
      (ChoiceLossBook.mem_append ..).mpr (.inl mr)⟩

end Obligations.Audit.CreditMoneyPosting
