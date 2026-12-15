import Audit.BookPins
namespace Obligations.Audit.BookPins
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants IdentityCompact
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V) (a : Assessment H R)
variable (valid : ∀ i, validUse (row refs d i) a)

def respects (i : I) (x : Answer refs d (index refs i)) :=
  ∀ k v w, d.write i x k = some v → pinned refs d a k w → v = w

def choices :=
  ∃ (o : Outcome K V) (xs : ∀ s, Option (Answer refs d s)),
    ∀ i, variableRow refs i → d.active i a = true →
      ∃ x, xs (index refs i) = some x ∧ localOK refs d a i x ∧
        extendsReport o (d.write i x) ∧ respects refs d a i x

noncomputable def overlay (o : Outcome K V) : Outcome K V := by
  letI := Classical.propDecidable
  exact fun k => if h : ∃ v, pinned refs d a k v then h.choose else o k

theorem assigned (ok : agrees refs d a) (o : Outcome K V) (k : K) (v : V k)
    (m : pinned refs d a k v) : overlay refs d a o k = v := by
  have yes : ∃ w, pinned refs d a k w := ⟨v,m⟩
  rw [overlay,dif_pos yes]
  exact ok k _ _ yes.choose_spec m

variable (domain : Assessment H R → Prop)

theorem reduced (okInputs : ∀ i, validUse (row refs d i) a) :
    (∃ out, Witness (model refs d domain) a out) ↔ agrees refs d a ∧ choices refs d a := by
  rw [whole]
  constructor
  · rintro ⟨o,xs,all⟩
    have pin (k) (v : V k) (p : pinned refs d a k v) : o k = v := by
      obtain ⟨i,on,h⟩ := p
      obtain ⟨x,_,w,e⟩ := all i trivial on
      exact e k v (h x w)
    refine ⟨fun k x y hx hy => (pin k x hx).symm.trans (pin k y hy),o,xs,?_⟩
    intro i _ on
    obtain ⟨x,s,w,e⟩ := all i trivial on
    exact ⟨x,s,w,e,fun k v u h p => (e k v h).symm.trans (pin k u p)⟩
  · rintro ⟨ok,o,xs,choose⟩
    apply (realizes_iff refs d a okInputs _).mpr
    refine ⟨combine refs d (overlay refs d a o) xs,?_⟩
    intro i _ on
    by_cases free : variableRow refs i
    · obtain ⟨x,s,w,e,r⟩ := choose i free on
      refine ⟨x,w,(IdentityCompact.split ..).mpr ⟨?_,fun _ => s⟩⟩
      intro k v h
      change overlay refs d a o k = v
      by_cases existsPin : ∃ u, pinned refs d a k u
      · obtain ⟨u,p⟩ := existsPin
        exact (assigned refs d a ok o k u p).trans (r k v u h p).symm
      · rw [overlay,dif_neg existsPin]
        exact e k v h
    · obtain ⟨x,w⟩ := exists_local refs d a i on (okInputs i)
      refine ⟨x,w,(IdentityCompact.split ..).mpr ⟨?_,fun h => (free h).elim⟩⟩
      intro k v h
      exact assigned refs d a ok o k v ⟨i,forced_of_fixed refs d a i on (okInputs i) free x w k v h⟩

theorem collision (bad : ¬ agrees refs d a) :
    ∃ i j k, ¬ window refs d a [i,j] [k] := by
  unfold agrees at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨k,x,y,⟨⟨i,hi,px⟩,⟨j,hj,py⟩,ne⟩⟩ := bad
  refine ⟨i,j,k,?_⟩
  rintro ⟨o,all⟩
  obtain ⟨u,w,ex⟩ := all i (.head _) hi
  obtain ⟨v,z,ey⟩ := all j (.tail _ (.head _)) hj
  have ox := ex (.inl k) x (by simp [thin,recordAt,px u w])
  have oy := ey (.inl k) y (by simp [thin,recordAt,py v z])
  exact ne (ox.symm.trans oy)

end Obligations.Audit.BookPins
