import Correct

/-! Внешний документ — альтернативы. Внутри альтернативы каждая
проводка имеет своё место и совместное основание с заголовком.
Разным комплектам проводок разрешён одинаковый заголовок. -/
namespace Ledger.Journal
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure Packet where
  heading : Row
  lines : Sheet
  deriving Repr

structure Format where
  main : Pattern
  entries : Row → List Pattern

structure Family where
  first : Format
  rest : List Format := []
def Family.all (f : Family) := f.first::f.rest
def Family.project (f : Family) : Menu := ⟨f.first.main,f.rest.map Format.main⟩

def ordered : List Pattern → Sheet → Bool
  | [],[] => true
  | p::ps,r::rs => fits p r && ordered ps rs
  | _,_ => false

def supports (f : Format) (s : Packet) : Bool :=
  fits f.main s.heading && ordered (f.entries s.heading) s.lines

def packetOK (f : Family) (doc : List Packet) : Bool :=
  doc.all (fun s => f.all.any (fun v => supports v s)) &&
  f.all.all (fun v => doc.any (supports v))

/-- Покрываются все поля, порядок, совпадающие строки, число и
идентификаторы хозяйственных событий. -/
def Justified (f : Family) (s : Packet) := ∃ v ∈ f.all, supports v s = true
def Intact (f : Family) (doc : List Packet) := ∀ s, s ∈ doc ↔ Justified f s

theorem ordered_iff (ps : List Pattern) (rs : Sheet) :
    ordered ps rs = true ↔ rs = ps.map solution := by
  induction ps generalizing rs with
  | nil => cases rs <;> simp [ordered]
  | cons p ps ih => cases rs <;> simp [ordered,fits_iff,ih]

theorem no_skipping (ps : List Pattern) (rs : Sheet) (ok : ordered ps rs = true) :
    rs.length = ps.length ∧ ∀ i, rs.get? i = (ps.get? i).map solution := by
  rw [(ordered_iff ..).mp ok]
  simp

def realize (v : Format) : Packet :=
  ⟨solution v.main,(v.entries (solution v.main)).map solution⟩

theorem supports_iff (v : Format) (s : Packet) :
    supports v s = true ↔ s = realize v := by
  cases s with
  | mk h ls =>
    simp only [supports,Bool.and_eq_true,fits_iff,ordered_iff,realize,Packet.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem exact_packets (f : Family) (doc : List Packet) :
    packetOK f doc = true ↔ Intact f doc := by
  simp only [packetOK,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨a,b⟩ s
    refine ⟨a s,?_⟩
    rintro ⟨p,hp,fit⟩
    obtain ⟨t,ht,et⟩ := b p hp
    rw [(supports_iff ..).mp fit,← (supports_iff ..).mp et]
    exact ht
  · intro h
    refine ⟨fun s => (h s).mp,fun p hp => ?_⟩
    have e : supports p (realize p) = true := (supports_iff ..).mpr rfl
    exact ⟨_,(h _).mpr ⟨p,hp,e⟩,e⟩

theorem packets_exist (f : Family) : ∃ doc, packetOK f doc = true ∧ doc ≠ [] := by
  refine ⟨f.all.map realize,(exact_packets ..).mpr ?_,by simp [Family.all]⟩
  intro s
  simp only [List.mem_map,Justified,supports_iff]
  exact ⟨fun ⟨p,h,e⟩ => ⟨p,h,e.symm⟩,fun ⟨p,h,e⟩ => ⟨p,h,e.symm⟩⟩

theorem header_law (f : Family) (doc : List Packet) (ok : packetOK f doc = true) :
    valid f.project (doc.map Packet.heading) = true := by
  have h := (exact_packets ..).mp ok
  have e : f.project.all = f.all.map Format.main := rfl
  apply (criterion ..).mpr
  intro r
  simp only [List.mem_map,Licensed,e]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨v,hv,hc⟩ := (h _).mp hs
    exact ⟨v.main,⟨v,hv,rfl⟩,(Bool.and_eq_true ..).mp hc |>.1⟩
  · rintro ⟨p,⟨v,hv,rfl⟩,hc⟩
    exact ⟨realize v,(h _).mpr ⟨v,hv,(supports_iff ..).mpr rfl⟩,((fits_iff ..).mp hc).symm⟩

theorem consistent (f : Family) (s t : List Packet) (q : Ask)
    (hs : packetOK f s = true) (ht : packetOK f t = true) :
    common q (s.map Packet.heading) = common q (t.map Packet.heading) :=
  same_reading (header_law _ _ hs) (header_law _ _ ht) q

theorem projection_inadequate (f : Family) (s t : List Packet)
    (eq : s.map Packet.heading = t.map Packet.heading)
    (different : packetOK f s ≠ packetOK f t) :
    ¬∃ k : Sheet → Bool, ∀ x, k (x.map Packet.heading) = packetOK f x := by
  rintro ⟨k,h⟩
  exact different (by rw [← h,← h,eq])

end Ledger.Journal
