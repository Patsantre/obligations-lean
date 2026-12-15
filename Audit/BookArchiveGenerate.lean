import Audit.BookArchiveParse
import Audit.BookArchivePrune
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
namespace Family
variable (forms : I → Desk.Form P B) (tables : ∀ i, Tables (forms i))
variable (ids : List I) (cover : ∀ i, i ∈ ids) (h : allParsed forms ids = true)
local notation "ps" => readPacket forms ids cover h
local notation "vs" => recompute forms ids cover h
local notation "req" => replayRequest forms ids cover h
variable [DecidableEq I] (locked : I → Bool)

structure Stored (I : Type) (X : Type _) where
  get : I → X

@[noinline] def cache {X : Type _} (f : I → X) : List I → Stored I X
  | [] => ⟨f⟩
  | i::xs =>
    let v := f i
    let tail := cache f xs
    ⟨fun j => if j = i then v else tail.get j⟩

theorem cache_eq {X : Type _} (f : I → X) (xs : List I) : (cache f xs).get = f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    funext j
    by_cases e : j = i <;> simp [cache,ih,e]

def generate :=
  if checkKeys ps (calendars forms ids cover h tables) ids then
    let packets := (cache ps ids).get
    let results := (cache vs ids).get
    (viable packets results ids ids).head?.map (build packets results ids)
  else none

theorem generate_sound (a : Archive P) (ok : generate forms tables ids cover h = some a) :
    loads ps sarbash a req := by
  simp only [generate,cache_eq] at ok
  split at ok
  · rename_i key
    have same := (checkKeys_exact _ _ _ cover).mp key
    cases e : viable ps vs ids ids with
    | nil => rw [e] at ok; contradiction
    | cons c cs =>
      rw [e] at ok
      cases ok
      have m : c ∈ viable ps vs ids ids := by rw [e]; exact .head _
      have s := viable_sound _ _ _ cover c m
      have full : covered ps vs ids c := fun i => ⟨i,cover i,rfl,rfl,rfl,rfl,rfl⟩
      intro i
      exact encode _ _ _ (data_ok forms ids cover h i).2 (recompute_ok forms ids cover h i)
        (Family.sufficient _ _ _ _ full same s i) _ (data_ok forms ids cover h i).1.2.1
  contradiction

theorem generate_complete (ok : reconstructible ps sarbash) :
    ∃ a, generate forms tables ids cover h = some a := by
  obtain ⟨a,u⟩ := ok
  obtain ⟨_,ws,run,k⟩ := (records _ _ _).mp u
  have e : ws = vs := funext (fun i =>
    Option.some.inj ((run i).symm.trans (recompute_ok forms ids cover h i)))
  subst ws
  obtain ⟨key,c,_,time,_⟩ := (archiveCriterion _ _).mp ⟨a,k⟩
  obtain ⟨g₀,m⟩ := (viable_exact _ _ _ cover).mpr ⟨c,time⟩
  rw [generate,if_pos ((checkKeys_exact _ _ _ cover).mpr key)]
  simp only [cache_eq]
  cases g : viable ps vs ids ids with
  | nil => rw [g] at m; cases m
  | cons x xs => exact ⟨_,rfl⟩

def Output (I P B : Type) [DecidableEq P] [DecidableEq B] :=
  Archive P × (I → Request P B) × Policy P

def reconstruct : Option (Output I P B) :=
  if h : allParsed forms ids = true then
    let requests := replayRequest forms ids cover h
    (generate forms tables ids cover h).bind fun a =>
      if validate a requests sarbash locked ids then
        some (a,requests,select a requests sarbash locked ids)
      else none
  else none

end Family
end Obligations.Audit.BookFill.ArchiveIntake
