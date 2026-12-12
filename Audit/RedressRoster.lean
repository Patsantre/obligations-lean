import Audit.RedressRecords
import Audit.ReturnCapacity

namespace Obligations.Audit.RedressRoster
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open ReturnCapacity (distinct)
variable {K P I : Type} [DecidableEq K]
variable (c : Case K P) (g : K) (t : Moment)

def Sent (k : K) := ∃ v, c.filing g k (some (.atMoment t)) = .ok v ∧ byTime v.main.sent t = true

def keys (xs : List (Presentation.Filing K P)) :=
  (xs.filter fun x => decide (x.main.guarantee = g)).map fun x => x.main.demand

def resolved (k : K) :=
  (c.filing g k (some (.atMoment t))).toOption.isSome

def Valid (xs : List (Presentation.Filing K P)) :=
  c.filings = some xs ∧
  (∀ k ∈ keys g xs, resolved c g t k = true) ∧
  (∀ h ∈ c.corrections, h.guarantee = g → resolved c g t h.demand = true)

/-- Неизвестный журнал и ошибка выбора редакции отличаются от пустого списка. -/
def read : Option (List K) := do
  let xs ← c.filings
  if (keys g xs).all (resolved c g t) &&
      c.corrections.all (fun h => h.guarantee != g || resolved c g t h.demand) then
    some ((xs.filter fun x => x.main.guarantee = g && sentBy c t x).map fun x => x.main.demand)
  else none

theorem read_ok (ks : List K) :
    read c g t = some ks ↔ ∃ xs, Valid c g t xs ∧
      ks = ((xs.filter fun x => x.main.guarantee = g && sentBy c t x).map fun x => x.main.demand) := by
  cases h : c.filings with
  | none => simp [read,Valid,h]
  | some xs =>
    simp [read,Valid,h,List.all_eq_true]
    constructor
    · rintro ⟨⟨a,b⟩,eq⟩
      exact ⟨xs,⟨rfl,a,fun x m e => (b x m).resolve_left (fun n => n e)⟩,eq.symm⟩
    · rintro ⟨_,⟨rfl,a,b⟩,eq⟩
      refine ⟨⟨a,?_⟩,eq.symm⟩
      intro x m
      by_cases e : x.guarantee = g
      · exact .inr (b x m e)
      · exact .inl e

theorem has_key (xs : List (Presentation.Filing K P)) (h : c.filings = some xs)
    (k : K) (sent : Sent c g t k) : k ∈ keys g xs := by
  obtain ⟨v,ok,_⟩ := sent
  by_cases m : k ∈ keys g xs
  · exact m
  have empty : xs.filter (fun x => x.main.guarantee = g && x.main.demand = k) = [] := by
    cases eq : xs.filter (fun x => x.main.guarantee = g && x.main.demand = k) with
    | nil => rfl
    | cons x ys =>
      have mem : x ∈ xs.filter (fun x => x.main.guarantee = g && x.main.demand = k) :=
        eq.symm ▸ List.Mem.head _
      simp [List.mem_filter] at mem
      exact False.elim (m (List.mem_map.mpr ⟨x,by simp [List.mem_filter,mem.1,mem.2.1],mem.2.2⟩))
  simp only [Case.filing,h,empty] at ok

theorem sent_iff {ks : List K} (ok : read c g t = some ks) (k : K) :
    k ∈ ks ↔ Sent c g t k := by
  obtain ⟨xs,⟨file,valid,_⟩,rfl⟩ := (read_ok c g t ks).mp ok
  simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨m,eq,seen⟩,rfl⟩
    have v := valid x.main.demand (List.mem_map.mpr ⟨x,by simp [List.mem_filter,m,eq],rfl⟩)
    unfold sentBy at seen
    rw [eq] at seen
    cases e : c.filing g x.main.demand (some (.atMoment t)) with
    | error err => simp [resolved,e,Except.toOption] at v
    | ok row =>
      refine ⟨row,e,?_⟩
      simpa only [e,Except.toOption,Option.getD] using seen
  · intro h
    have m := has_key c g t xs file k h
    obtain ⟨row,run,seen⟩ := h
    simp only [keys,List.mem_map,List.mem_filter,decide_eq_true_eq] at m
    obtain ⟨x,⟨mem,eq⟩,id⟩ := m
    refine ⟨x,⟨mem,eq,?_⟩,id⟩
    simp only [sentBy,eq,id,run,Except.toOption,Option.getD,seen]

def once : List K → Bool
  | [] => true
  | k :: ks => decide (k ∉ ks) && once ks

theorem once_ok (ks : List K) : once ks = true ↔ distinct ks := by
  induction ks with
  | nil => simp [once,distinct]
  | cons k ks ih => simp [once,distinct,ih]

variable (ids : List I) (proc : I → Proceedings K P)
def check : Bool :=
  match read c g t with
  | none => false
  | some ks =>
    let names := ids.map fun i => (proc i).demand
    once names && ids.all (fun i => decide ((proc i).guarantee = g)) &&
      names.all (fun k => decide (k ∈ ks)) && ks.all (fun k => decide (k ∈ names))

structure Complete : Prop where
  valid : ∃ xs, Valid c g t xs
  unique : distinct (ids.map fun i => (proc i).demand)
  guarantee : ∀ i ∈ ids, (proc i).guarantee = g
  coverage : ∀ k, k ∈ (ids.map fun i => (proc i).demand) ↔ Sent c g t k

theorem check_ok : check c g t ids proc = true ↔ Complete c g t ids proc := by
  cases e : read c g t with
  | none =>
    simp only [check,e,Bool.false_eq_true,false_iff]
    intro h
    obtain ⟨xs,v⟩ := h.valid
    have eq := (read_ok c g t _).mpr ⟨xs,v,rfl⟩
    rw [e] at eq
    contradiction
  | some ks =>
    simp only [check,e,Bool.and_eq_true,once_ok,List.all_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨u,gu⟩,left⟩,right⟩
      obtain ⟨xs,v,_⟩ := (read_ok c g t ks).mp e
      refine ⟨⟨xs,v⟩,u,gu,?_⟩
      intro k
      rw [← sent_iff c g t e]
      exact ⟨left k,right k⟩
    · intro h
      exact ⟨⟨⟨h.unique,h.guarantee⟩,fun k => ((h.coverage k).trans
        (sent_iff c g t e k).symm).mp⟩,fun k => ((h.coverage k).trans
        (sent_iff c g t e k).symm).mpr⟩

theorem distinct_ids (h : distinct (ids.map fun i => (proc i).demand)) : distinct ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    exact ⟨fun m => h.1 (List.mem_map.mpr ⟨i,m,rfl⟩),ih h.2⟩

/-- Именно этот признак конкуренции применяется в settle. -/
def others (k : K) := (c.filings.getD []).any (fun x => x.main.guarantee = g &&
  x.main.demand != k && sentBy c t x)

theorem others_iff (h : Complete c g t ids proc) (k : K) :
    others c g t k = true ↔ ∃ i ∈ ids, (proc i).demand ≠ k := by
  obtain ⟨xs,v⟩ := h.valid
  have eq := (read_ok c g t _).mpr ⟨xs,v,rfl⟩
  have mem (j : K) := (h.coverage j).trans (sent_iff c g t eq j).symm
  simp only [others,v.1,Option.getD,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    bne_iff_ne]
  constructor
  · rintro ⟨x,m,⟨gu,ne⟩,seen⟩
    have name := (mem x.main.demand).mpr (List.mem_map.mpr
      ⟨x,by simp [List.mem_filter,m,gu,seen],rfl⟩)
    obtain ⟨i,inList,id⟩ := List.mem_map.mp name
    exact ⟨i,inList,by rw [id]; exact ne⟩
  · rintro ⟨i,m,ne⟩
    have name := (mem (proc i).demand).mp (List.mem_map.mpr ⟨i,m,rfl⟩)
    simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at name
    obtain ⟨x,⟨inList,gu,seen⟩,id⟩ := name
    exact ⟨x,inList,⟨gu,by rw [id]; exact ne⟩,seen⟩

theorem reserve_needed [DecidableEq P] (f : File K P) (s : State K P) (p : Proceedings K P)
    (e : Evidence K P) (perf : Option (Obligation P (Transfer K))) (i n d above loss cap : Nat)
    (lim : LiabilityLimit) (a : Award K P)
    (roster : check f.caseData s.initial.id t ids proc = true)
    (other : ∃ j ∈ ids, (proc j).demand ≠ p.demand)
    (bounded : lim = .additional cap ∨ lim = .includingPrincipal cap)
    (ok : settle f p e t s perf i n d above loss lim = .ok a) :
    ∃ r, e.reservedForOthers = some r := by
  have yes := (others_iff _ _ _ _ _ ((check_ok ..).mp roster) _).mpr other
  unfold others at yes
  cases eq : e.reservedForOthers with
  | some r => exact ⟨r,rfl⟩
  | none =>
    unfold settle at ok
    obtain ⟨xs,_,h⟩ := RedressRecords.passed ok
    obtain ⟨⟨spent,got⟩,_,run⟩ := RedressRecords.passed h
    rcases bounded with rfl | rfl <;> dsimp only at run <;>
      simp only [yes,eq,Option.isNone,Bool.and_self,if_true] at run <;> contradiction

end Obligations.Audit.RedressRoster
