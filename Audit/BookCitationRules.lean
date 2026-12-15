import Audit.BookCitationLinks
namespace Obligations.Audit.BookCitation
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion BookCell

def compile (ds : List Direction) : Rules := fun p k j n =>
  ds.all fun d => decide (d.pool = p → d.receipt = k → d.loss = j → accepts d.term n = true)

def obey (ds : List Direction) (v : Tables) :=
  ∀ d ∈ ds, accepts d.term (v d.pool d.receipt d.loss) = true

def evidence (ls : Schedule) (xs : Book) (ds : List Direction) (v : Tables) :=
  ∀ d ∈ ds, ∃ r ∈ xs, refers d r ∧ d.loss ∈ (ls r.body.pool).keys ∧
    accepts d.term (v r.body.pool r.key d.loss) = true

theorem evidence_exact (ls : Schedule) (xs : Book) (ds : List Direction) (v : Tables) :
    evidence ls xs ds v ↔ (∀ d ∈ ds, located ls xs d) ∧ obey ds v := by
  constructor
  · intro h
    constructor
    · intro d m
      obtain ⟨r,t,w,j,_⟩ := h d m
      exact ⟨⟨r,t,w⟩,by rwa [w.2] at j⟩
    intro d m
    obtain ⟨r,_,⟨k,p⟩,_,s⟩ := h d m
    rwa [p,k] at s
  rintro ⟨loc,ok⟩ d m
  obtain ⟨⟨r,t,k,p⟩,j⟩ := loc d m
  exact ⟨r,t,⟨k,p⟩,by rw [p]; exact j,by rw [p,k]; exact ok d m⟩

theorem compile_exact (ls : Schedule) (xs scope : Book) (ds : List Direction) (v : Tables)
    (coh : Coherent xs) (incl : ∀ r ∈ xs, r ∈ scope) (links : ∀ d ∈ ds, located ls xs d) :
    (∀ p, live scope p → guarded p (compile ds p) (ls p).keys (compact xs) (v p)) ↔ obey ds v := by
  simp only [guarded,compile,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h d m
    obtain ⟨⟨r,t,k,p⟩,j⟩ := (compact_link ls xs coh d).mp (links d m)
    have e := h _ ⟨r,incl _ (EvidenceCopies.source _ _ t),p⟩ _ t p _ j d m rfl k.symm rfl
    rwa [k] at e
  intro h p _ r _ _ j _ d m ep ek ej
  rw [← ep,← ek,← ej]
  exact h d m

theorem irrelevant (ls : Schedule) (xs : Book) (d : Direction)
    (gone : ¬ located ls xs d) (p : String) (m : Matrix) :
    guarded p (compile [d] p) (ls p).keys (compact xs) m := by
  intro r mem e j hj
  simp only [compile,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq]
  intro ep ek ej
  exact False.elim (gone ⟨⟨r,EvidenceCopies.source _ _ mem,ek.symm,e.trans ep.symm⟩,
    by rw [ep,ej]; exact hj⟩)

end Obligations.Audit.BookCitation
