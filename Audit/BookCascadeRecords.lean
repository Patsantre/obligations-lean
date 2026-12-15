import Audit.BookCascadeComplete
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def lookup (f : Case → Nat) : List Case → Amounts
  | [] => fun _ => 0
  | c::cs => fun i => if c.t.id = i then f c else lookup f cs i

def opening := lookup (fun c => c.p.portion)
def distributed (cut : Moment) (cs : List Case) (s : Step) :=
  lookup (fun c => usage (actual cut c) s.wire.id) cs

theorem get (f : Case → Nat) (cs : List Case) (h : distinct (ids cs)) (c : Case) (m : c ∈ cs) :
    lookup f cs c.t.id = f c := by
  induction cs with
  | nil => cases m
  | cons d ds ih =>
    cases m with
    | head => simp [lookup]
    | tail _ mem =>
      have diff : d.t.id ≠ c.t.id := fun e => h.1 (List.mem_map.mpr ⟨c,mem,e.symm⟩)
      simp [lookup,diff,ih h.2 mem]

theorem off (f : Case → Nat) (cs : List Case) (i : String) (h : i ∉ ids cs) :
    lookup f cs i = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ne : c.t.id ≠ i := fun e => h (List.mem_map.mpr ⟨c,.head _,e⟩)
    simp [lookup,ne,ih (fun m => h (.tail _ m))]

variable (cut seen : Moment) (os : Sources) (cs : List Case) (ss : List Step)

theorem totals (ok : backed cut seen os cs (wires ss)) (c : Case) (m : c ∈ cs) :
    c.remaining + total (ss.map (fun s => distributed cut cs s c.t.id)) = c.p.portion := by
  obtain ⟨a,h⟩ := ok.2.2.1 c m
  have eq := (actual_exact cut seen os c a).2.2
  have each : ∀ r ∈ actual cut c, r.id ∈ numbers (wires ss) := by
    intro r hit
    obtain ⟨w,wmem,p⟩ := h r hit
    exact List.mem_map.mpr ⟨w,wmem,p.1.symm⟩
  have count := itemized _ _ ok.2.1 each
  have same : total (ss.map (fun s => distributed cut cs s c.t.id)) =
      BookApportion.sum (usage (actual cut c)) (numbers (wires ss)) := by
    have unique := ok.1
    clear ok each count h
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.map,total,ih]
      exact congrArg (· + _) (get _ _ unique _ m)
  omega

theorem observed (ok : backed cut seen os cs (wires ss))
    (h : follows (distributed cut cs) ss (opening cs)) (c : Case) (m : c ∈ cs) :
    endAt (distributed cut cs) ss (opening cs) c.t.id = c.remaining := by
  have eq := account _ _ _ h c.t.id
  have original : opening cs c.t.id = c.p.portion := get _ _ ok.1 c m
  have a := totals _ _ _ _ _ ok c m
  omega

end Obligations.Audit.BookCascade
