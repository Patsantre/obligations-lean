import Audit.CessionReplay
namespace Obligations.Audit.Cession
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000

/-! Конечная часть доказательства на старом интерфейсе. Дни 9, 10 и 11,
все отправители, три трактовки, три состояния доказательства. Дополнительные
профили меняют ограничения перехода, платёж или действующий предел зачёта.
Моменты появления доказательства и доступности сведений произвольны. -/
inductive Order where | earlier | same | later
inductive Clause where | prohibition | allowed | law | special | assented | blockedEdge
inductive Amounts where | byShare | byCounter | tied | zero | otherCash

inductive Pattern where
  | timing (d : Order) (s : Sender)
  | clause (k : Clause)
  | volume (m : Amounts)

def Pattern.entry : Pattern → Journal
  | .timing d s => {arisen := match d with | .earlier => 9 | .same => 10 | .later => 11,
                     sender := s}
  | .clause .prohibition => {covenant := true}
  | .clause .allowed => {covenant := true,consent := true}
  | .clause .law => {lawBan := true}
  | .clause .special => {specialConsent := true}
  | .clause .assented => {specialConsent := true,consent := true}
  | .clause .blockedEdge => {specialConsent := true,arisen := 10}
  | .volume .byShare => {share := 25}
  | .volume .byCounter => {cap := 80}
  | .volume .tied => {cap := 60,counter := 60}
  | .volume .zero => {cap := 0,arisen := 10}
  | .volume .otherCash => {paid := 15}

def Concrete (a : Input) : Prop :=
  Admissible a ∧ ∃ p : Pattern,
    a.history = {p.entry with receipt := a.history.receipt, learned := a.history.learned}

def sample (p : Pattern) (r : Reading) (b : Option Bool) :=
  atCut {p.entry with receipt := b, learned := day 10} r

def Verified (p : Pattern) (r : Reading) (b : Option Bool) :=
  replay (sample p r b) = expected (sample p r b)

theorem timing_verified (d : Order) (s : Sender) (r : Reading) (b : Option Bool) :
    Verified (.timing d s) r b := by
  cases b with
  | none => cases r <;> cases s <;> cases d <;> rfl
  | some t => cases t <;> cases r <;> cases s <;> cases d <;> rfl

theorem clause_verified (k : Clause) (r : Reading) (b : Option Bool) :
    Verified (.clause k) r b := by
  cases b with
  | none => cases r <;> cases k <;> rfl
  | some t => cases t <;> cases r <;> cases k <;> rfl

theorem amount_verified (m : Amounts) (r : Reading) (b : Option Bool) :
    Verified (.volume m) r b := by
  cases b with
  | none => cases r <;> cases m <;> rfl
  | some t => cases t <;> cases r <;> cases m <;> rfl

theorem verified (p : Pattern) (r : Reading) (b : Option Bool) : Verified p r b := by
  cases p with
  | timing d s => exact timing_verified d s r b
  | clause k => exact clause_verified k r b
  | volume m => exact amount_verified m r b

theorem replay_exact (a : Input) (h : Concrete a) : replay a = expected a := by
  obtain ⟨h,p,e⟩ := h
  obtain ⟨⟨_,_,_,_,_,_,_,rc,lt,_,_,_,_⟩,cut,seen,r⟩ := a
  have cut20 : cut = day 20 := h.cut
  subst cut
  clear h
  simp only [Journal.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_,rfl,rfl,rfl,rfl⟩ := e
  exact verified p r (if seen.before lt then none else rc)

theorem complete_concrete (a : Input) (h : Concrete a) (w : Bool) : Concrete (complete a w) := by
  obtain ⟨h,p,e⟩ := h
  refine ⟨⟨h.cut,h.seen,rfl,h.paid,h.positive,h.part,h.active,h.opens,h.schedule⟩,p,?_⟩
  unfold complete
  rw [e]

end Obligations.Audit.Cession
