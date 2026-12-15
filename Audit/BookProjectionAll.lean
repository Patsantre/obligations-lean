import Audit.BookProjectionForced
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r
variable (rows : Paragraph → List (Report K V))

variable [∀ k, DecidableEq (V k)]
  (keys : List K)
local notation "A" => matrix refs t u rows
local notation "ps" => patterns keys A

theorem outputs (ok : selected refs t u r rows) (cover : detects ((A).bind id) keys)
    (o : Outcome K V) : common refs F S o ↔ describes ps o :=
  (active_exact refs t u r rows ok o).trans (patterns_exact keys A cover o).symm

theorem finite105 (valid : validAt refs T u r) :
    ∃ data : Paragraph → List (Report K V), selected refs t u r data ∧
      ∃ ks : List K, ks.length ≤ ((matrix refs t u data).bind id).length *
          ((matrix refs t u data).bind id).length ∧
        ∀ o, common refs F S o ↔ describes (patterns ks (matrix refs t u data)) o := by
  obtain ⟨data,ok⟩ := finite refs t u r valid
  obtain ⟨ks,le,cover⟩ := finiteKeys ((matrix refs t u data).bind id)
  exact ⟨data,ok,ks,le,outputs refs t u r data ks ok cover⟩

theorem values105 (ok : selected refs t u r rows) (cover : detects ((A).bind id) keys)
    (full : Nonempty (Outcome K V)) (k : K) (v : V k) :
    (∃ o, common refs F S o ∧ o k = v) ↔ none ∈ values ps k ∨ some v ∈ values ps k := by
  rw [← value_exact ps full k v]
  exact exists_congr fun o => and_congr_left' (outputs refs t u r rows keys ok cover o)

def single (pool : List (Report K V)) (ks : List K) (trivial : K → Bool) :=
  !pool.isEmpty && ks.all (fun k => trivial k || fixedAt pool k)

theorem single105 (ok : selected refs t u r rows) (cover : detects ((A).bind id) keys)
    (full : Nonempty (Outcome K V)) (ks : List K) (all : ∀ k, k ∈ ks)
    (trivial : K → Bool) (correct : ∀ k, trivial k = true ↔ Subsingleton (V k)) :
    single ps ks trivial = true ↔ ∃ o, common refs F S o ∧ ∀ y, common refs F S y → y = o := by
  have ex := outputs refs t u r rows keys ok cover
  have ne : (!(ps).isEmpty) = true ↔ ∃ o, describes ps o := by
    rw [nonempty_exact ps full]
    cases (ps) <;> simp [List.isEmpty]
  simp only [single,Bool.and_eq_true,ne,List.all_eq_true,Bool.or_eq_true,correct,← uniqueness _ full]
  constructor
  · rintro ⟨⟨o,h⟩,fixed⟩
    exact ⟨o,(ex o).mpr h,fun y g => funext fun k => fixed k (all k) y o ((ex y).mp g) h⟩
  rintro ⟨o,h,e⟩
  exact ⟨⟨o,(ex o).mp h⟩,fun k _ x y l g =>
    congrFun ((e x ((ex x).mpr l)).trans (e y ((ex y).mpr g)).symm) k⟩

end Obligations.Audit.BookProjection
