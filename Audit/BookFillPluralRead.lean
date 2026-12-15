import Audit.BookFillPlural
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookCoDebtors BookLodging PluralObligation
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}
variable (w : GroupFile price) (t : BookReadings.Terms) (r : Profile)
local notation "XG" => w.group
local notation "O" => BookDeposit.totals price
local notation "J" => groupBlock w
local notation "I" => groupSource w

theorem group_valid : Block.valid t r J I := by
  have clock (d : Moment) : d.before d = false := by simp [Moment.before]
  intro i
  cases i
  · exact clock _
  · refine ⟨clock _,?_⟩
    change ¬ PluralConsistency.applicable {}
    simp [PluralConsistency.applicable]
  · exact ⟨clock _,(PluralConsistency.solidary_iff _).mp w.pool.solid⟩
  · exact ⟨clock _,clock _⟩
  · exact clock _
  exact clock _

theorem Block.cell_unique {K : Type} (b : Block K) (src : b.Source)
    (legal : b.valid t r src) (i : K) {x y : b.answer i}
    (hx : Witness (b.cell i).model (b.request t r src i) x)
    (hy : Witness (b.cell i).model (b.request t r src i) y) : x = y := by
  have e := LocalVariants.fixed_same _ (afterBank_fixed _ (b.need i)) (b.args i) _ _ _ (legal i) hx hy
  simpa [LocalVariants.same,b.unrestricted] using e

theorem Block.exists_solution {K : Type} (b : Block K) (src : b.Source)
    (legal : b.valid t r src) : ∃ answers, b.solved t r src answers := by
  have solution (i : K) := (b.cell i).registered.realizable (entry _).proved
    (b.request t r src i) (legal i)
  exact ⟨fun i => Classical.choose (solution i),fun i => Classical.choose_spec (solution i)⟩

variable (y : (groupBlock w).values)

theorem group_read (h : Block.solved t r J I y) :
    (y .joint).balance = BookCoDebtors.remaining w.group ∧
    sumMembers w.n (y .shares) = BookCoDebtors.remaining (sharesOnly w) ∧
    (y .competing).route = .competing ∧ (y .competing).balance = .error .competingDemands ∧
    (y .deposit).credited = BookCoDebtors.remaining w.group := by
  have same := Block.cell_unique t r J I (group_valid w t r)
  have joint := realize w.group
  unfold law at joint
  rw [if_pos w.pool.solid] at joint
  obtain ⟨_,post,ok,balance,_⟩ := joint
  have divided : severalLaw (sharesOnly w) (BookCoDebtors.remaining (sharesOnly w)) :=
    realize (sharesOnly w)
  obtain ⟨b,hb,sum,_⟩ := divided
  have direct := direct_read w.pool
  have jointEq := same .joint (h .joint) ok
  have shareEq := same .shares (h .shares) hb
  have route := same .competing (h .competing) direct.1
  rw [jointEq,shareEq,route]
  exact ⟨balance,sum,w.lodged.1,direct.2.2 w.lodged.1,
    (h .deposit).1.2.1.trans ((DepositConsistency.credit_matches _ _).symm.trans w.paid)⟩

end Obligations.Audit.BookFill
