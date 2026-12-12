import Audit.ParagraphFieldSearch
import Audit.ChoiceLossBook

namespace Obligations.Audit.ParagraphJoinTree
open Consistency Paragraphs ParagraphFields ParagraphFieldSearch

variable {K : Type} {V : K → Type}

/-- Поле встречается хотя бы в одной альтернативе параграфа. -/
def mentions (rows : Rows K V) (p : Paragraph) (k : K) :=
  ∃ r ∈ rows p, ∃ v, r k = some v

/-- Параграф присоединяется отдельно, если его поля новые. При пересечении
он присоединяется через один уже проверенный параграф. Каждую строку
родителя можно продолжить строкой ребёнка, согласованной на пересечении
со всей ранее проверенной частью. -/
inductive JoinOrder (rows : Rows K V) : List Paragraph → Prop where
  | empty : JoinOrder rows []
  | independent {p ps} : JoinOrder rows ps → (∃ r, r ∈ rows p) →
      (∀ q ∈ ps, ∀ k, mentions rows p k → ¬ mentions rows q k) →
      JoinOrder rows (p :: ps)
  | attach {p ps parent} : JoinOrder rows ps → parent ∈ ps →
      (∀ old ∈ rows parent, ∃ newRow ∈ rows p,
        ∀ q ∈ ps, ∀ k v, newRow k = some v → mentions rows q k → old k = some v) →
      JoinOrder rows (p :: ps)

private def overlay (r : Report K V) (o : Outcome K V) : Outcome K V :=
  fun k => (r k).getD (o k)

private theorem add_row (rows : Rows K V) (ps : List Paragraph) (o : Outcome K V)
    (tail : ∀ q ∈ ps, ∃ r ∈ rows q, extendsReport o r)
    (r : Report K V) (agrees : ∀ q ∈ ps, ∀ k v, r k = some v → mentions rows q k → o k = v) :
    extendsReport (overlay r o) r ∧
      ∀ q ∈ ps, ∃ s ∈ rows q, extendsReport (overlay r o) s := by
  constructor
  · intro k v h
    simp [overlay,h]
  · intro q hq
    obtain ⟨s,hs,old⟩ := tail q hq
    refine ⟨s,hs,fun k v value => ?_⟩
    cases h : r k with
    | none => simpa [overlay,h] using old k v value
    | some x =>
      have same := agrees q hq k x h ⟨s,hs,v,value⟩
      simpa [overlay,h] using same.symm.trans (old k v value)

theorem realize (rows : Rows K V) (order : JoinOrder rows ps) (fallback : Outcome K V) :
    ∃ o, ∀ p ∈ ps, ∃ r ∈ rows p, extendsReport o r := by
  induction order with
  | empty => exact ⟨fallback,by simp⟩
  | @independent p ps _ inhabited separate ih =>
    obtain ⟨o,tail⟩ := ih
    obtain ⟨r,hr⟩ := inhabited
    obtain ⟨one,rest⟩ := add_row rows ps o tail r (fun q hq k v h seen =>
      False.elim (separate q hq k ⟨r,hr,v,h⟩ seen))
    exact ⟨_,fun q h => (List.mem_cons.mp h).elim (fun eq => eq ▸ ⟨r,hr,one⟩) (rest q)⟩
  | @attach p ps parent _ member supports ih =>
    obtain ⟨o,tail⟩ := ih
    obtain ⟨old,ho,valid⟩ := tail parent member
    obtain ⟨r,hr,compatible⟩ := supports old ho
    obtain ⟨one,rest⟩ := add_row rows ps o tail r (fun q hq k v h seen =>
      valid k v (compatible q hq k v h seen))
    exact ⟨_,fun q h => (List.mem_cons.mp h).elim (fun eq => eq ▸ ⟨r,hr,one⟩) (rest q)⟩

/-- Общий исход двух групп параграфов существует ровно тогда, когда для
каждой можно выбрать согласованные внутри группы строки и их значения
совпадают на всех полях, заполненных обеими выбранными группами. -/
theorem merge_groups_exact (rows : Rows K V) (left right : List Paragraph) :
    (∃ o, ∀ p ∈ left ++ right, ∃ r ∈ rows p, extendsReport o r) ↔
      ∃ (a b : Outcome K V) (u v : Paragraph → Report K V),
        (∀ p ∈ left, u p ∈ rows p ∧ extendsReport a (u p)) ∧
        (∀ q ∈ right, v q ∈ rows q ∧ extendsReport b (v q)) ∧
        ∀ p ∈ left, ∀ q ∈ right, ∀ k x y, u p k = some x → v q k = some y → x = y := by
  letI := Classical.propDecidable
  constructor
  · rintro ⟨o,all⟩
    let row := fun p => if h : p ∈ left ++ right then (all p h).choose else fun _ => none
    have chosen (p) (hp : p ∈ left ++ right) : row p ∈ rows p ∧ extendsReport o (row p) := by
      simpa only [row,dif_pos hp] using (all p hp).choose_spec
    refine ⟨o,o,row,row,fun p hp => chosen p (List.mem_append_of_mem_left _ hp),
      fun q hq => chosen q (List.mem_append_of_mem_right _ hq),?_⟩
    intro p hp q hq k x y hx hy
    exact ((chosen p (List.mem_append_of_mem_left _ hp)).2 k x hx).symm.trans
      ((chosen q (List.mem_append_of_mem_right _ hq)).2 k y hy)
  · rintro ⟨a,b,u,v,first,second,agree⟩
    let used := fun k => ∃ p ∈ left, ∃ x, u p k = some x
    let o : Outcome K V := fun k => if used k then a k else b k
    refine ⟨o,?_⟩
    intro p hp
    rcases (ChoiceLossBook.mem_append ..).mp hp with hl | hr
    · refine ⟨u p,(first p hl).1,?_⟩
      intro k x hx
      have present : used k := ⟨p,hl,x,hx⟩
      simpa [o,present] using (first p hl).2 k x hx
    · refine ⟨v p,(second p hr).1,?_⟩
      intro k y hy
      by_cases present : used k
      · obtain ⟨q,hq,x,hx⟩ := present
        have useKey : used k := ⟨q,hq,x,hx⟩
        simpa [o,useKey] using ((first q hq).2 k x hx).trans (agree q hq p hr k x y hx hy)
      · simpa [o,present] using (second p hr).2 k y hy

theorem family_realizable (rows : Assessment H R → Rows K V)
    (parts : Paragraph → Family.Part H R (Outcome K V)) (domain : Assessment H R → Prop)
    (build : ∀ a, domain a → ∃ ps, (∀ p, p ∈ ps) ∧ JoinOrder (rows a) ps)
    (fallback : Outcome K V) (possible : Assessment H R → Outcome K V → Prop)
    (legal : ∀ a, domain a → ∃ anchor, ∀ r ∈ rows a anchor, ∀ o,
      extendsReport o r → possible a o)
    (sound : ∀ a, domain a → ∀ p, (parts p).applies a → ∀ r ∈ rows a p,
      ∀ o, extendsReport o r → Composition.Witness (parts p).localModel
        ((parts p).inputs a) ((parts p).outcome o)) :
    JointlyRealizable (Family.model parts domain possible) := by
  intro a ha
  obtain ⟨ps,full,tree⟩ := build a ha
  obtain ⟨o,all⟩ := realize _ tree fallback
  obtain ⟨anchor,allowed⟩ := legal a ha
  obtain ⟨base,hbase,extendsBase⟩ := all anchor (full anchor)
  refine ⟨o,(Family.witness_iff ..).mpr ⟨allowed base hbase o extendsBase,fun p active => ?_⟩⟩
  obtain ⟨r,mem,h⟩ := all p (full p)
  exact sound a ha p active r mem o h

namespace Court
open ParagraphSharedFields.Court CourtAwardParagraphs CourtCappedHistory CourtOffsetConsistency CourtAwardRange

variable {Id P : Type} [DecidableEq Id] [DecidableEq P] {h : Hearing Id P} {c : Cut Id P}

def damagesParagraph (b : Basis h c) : Paragraph :=
  match b with
  | .full .. => ⟨.liability,2⟩
  | .clause .. => ⟨.liability,8⟩

/-- По проверенному основанию дела денежная ведомость относится либо к
зачётным убыткам, либо к договорному ограничению ответственности. -/
def caseRows (b : Basis h c) : Rows Field Value :=
  let a := (c.view h).assessment
  let ns := CourtAwardCandidates.amounts (awards a.history.accrued.amount a.history.floor a.reading)
  fun p => match p with
    | ⟨.security,⟨4,_⟩⟩ => ns.map proposal
    | ⟨.liability,⟨2,_⟩⟩ => match b with
      | .full .. => monetaryRows h c ns
      | .clause .. => [fun _ => none]
    | ⟨.liability,⟨8,_⟩⟩ => match b with
      | .clause .. => monetaryRows h c ns
      | .full .. => [fun _ => none]
    | _ => [fun _ => none]

theorem case_rows_exact (b : Basis h c) (valid : PenaltyConsistency.court.admissible (c.view h).assessment)
    (o : Outcome Field Value) :
    (∀ p, ∃ row ∈ caseRows b p, extendsReport o row) ↔
      Composition.Witness PenaltyConsistency.court (c.view h).assessment (some (o .award)) ∧
      supports b (o .award) (o .balances) ∧ (o .balances).1 + (o .balances).2 = c.total := by
  let a := (c.view h).assessment
  let ns := CourtAwardCandidates.amounts (awards a.history.accrued.amount a.history.floor a.reading)
  have admiss (n : Nat) : n ∈ ns ↔ Composition.Witness PenaltyConsistency.court a (some n) :=
    (CourtAwardCandidates.amounts_exact ..).trans (awards_exact a valid _)
  have money : caseRows b (damagesParagraph b) = monetaryRows h c ns := by cases b <;> rfl
  constructor
  · intro rows
    obtain ⟨row,mem,fit⟩ := rows (damagesParagraph b)
    rw [money] at mem
    obtain ⟨n,inside,pair,computed,total,rfl⟩ := (monetary_mem ..).mp mem
    rw [fit .award n rfl,fit .balances pair rfl]
    exact ⟨(admiss n).mp inside,(supports_exact ..).mpr computed,total⟩
  · rintro ⟨court,balances,total⟩ p
    have allowed := (admiss _).mpr court
    have awardRow : ∃ row ∈ ns.map proposal, extendsReport o row :=
      ⟨_,List.mem_map.mpr ⟨_,allowed,rfl⟩,by
        intro k v set; cases k <;> simp_all [proposal]⟩
    have moneyRow : ∃ row ∈ monetaryRows h c ns, extendsReport o row :=
      ⟨_,(monetary_mem ..).mpr ⟨_,allowed,_,(supports_exact ..).mp balances,total,rfl⟩,by
        intro k v set; cases k <;> simpa [account] using set⟩
    have blank : ∃ row ∈ [fun _ => none], extendsReport o row := ⟨_,.head _,by simp [extendsReport]⟩
    unfold caseRows
    split <;> first | exact awardRow | exact blank | (cases b <;> first | exact moneyRow | exact blank)

/-- Поиск по двум полям допускает произвольную частичную запись наблюдателя,
включая запись только остатков без указания присуждения. -/
theorem search_case_exact (b : Basis h c) (valid : PenaltyConsistency.court.admissible (c.view h).assessment)
    (base : Row) :
    (∃ row, row ∈ survivors [.award,.balances] (caseRows b) base) ↔
      ∃ o, extendsReport o base ∧
        Composition.Witness PenaltyConsistency.court (c.view h).assessment (some (o .award)) ∧
        supports b (o .award) (o .balances) ∧ (o .balances).1 + (o .balances).2 = c.total := by
  let fallback : Outcome Field Value := fun | .award => (0 : Nat) | .balances => ((0,0) : Nat × Nat)
  rw [existence_exact _ (fun k => by cases k <;> simp) _ _ fallback]
  simp only [case_rows_exact b valid]

/-- Во всех срезах одного дела значение поля присуждения общее.
Остатки меняются по датам, и основание их расчёта проверяется на каждой. -/
theorem confirmed_registry_exact (h : Hearing Id P) (terms : TariffFile Id P)
    (cuts : List (Cut Id P)) (basis : ∀ c ∈ cuts, Basis h c)
    (checked : CourtAwardCandidates.candidates h terms cuts = .ok result) (n : Nat) :
    (n,CourtAwardCandidates.Verdict.confirmed) ∈ result.outcomes ↔
      (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading).admits (some n) ∧
      ∃ observations : Cut Id P → Outcome Field Value, ∀ c, ∀ hc : c ∈ cuts,
        observations c .award = n ∧
        Composition.Witness PenaltyConsistency.model ((c.view h).tariffAssessment terms) (some h.assessment.history.accrued) ∧
        (c.file.penalty.isSome → (c.view h).readFiled c.file = .ok n) ∧
        ∀ p, ∃ row ∈ caseRows (basis c hc) p, extendsReport (observations c) row := by
  rw [confirmed_exact h terms cuts basis checked]
  apply and_congr_right
  intro _
  have valid (c) (hc : c ∈ cuts) := ((CourtAwardEvidence.facts_exact _ _).mp
    (CourtAwardCandidates.candidates_facts h terms cuts checked c hc)).2
  constructor
  · rintro ⟨balances,all⟩
    let obs (c : Cut Id P) : Outcome Field Value := fun | .award => n | .balances => balances c
    refine ⟨obs,?_⟩
    intro c hc
    obtain ⟨tariff,court,filed,money,total⟩ := all c hc
    exact ⟨rfl,tariff,filed,(case_rows_exact _ (valid c hc) (obs c)).mpr ⟨court,money,total⟩⟩
  · rintro ⟨obs,all⟩
    refine ⟨fun c => obs c .balances,?_⟩
    intro c hc
    obtain ⟨amount,tariff,filed,rows⟩ := all c hc
    obtain ⟨court,money,total⟩ := (case_rows_exact _ (valid c hc) _).mp rows
    rw [amount] at court money
    exact ⟨tariff,court,filed,money,total⟩

section
open CourtAwardHistory.Examples
private def pendingCut : Cut String String :=
  ⟨beforeDecision.cut,beforeDecision.knownThrough,beforeDecision.ledger.file,20⟩
private def pendingBasis : Basis hearing pendingCut :=
  .full ⟨[],[],[],beforeDecision.ledger.loss,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl
private def observedBalances (pair : Nat × Nat) : Row
  | .balances => some pair
  | .award => none

#guard (survivors [.award,.balances] (caseRows pendingBasis) (observedBalances (16,4))).map
  (fun r => r .award) == [some (16 : Nat)]
#guard (survivors [.award,.balances] (caseRows pendingBasis) (account 12 (16,4))).isEmpty
end

end Court

section
open ParagraphSharedFields.Court

/-- Отрицательная проверка метода сверки. Оба списка по отдельности допускают
те же суммы и те же пары остатков, но сочетания у них противоположны. -/
private def crossed : Paragraph → List Row
  | ⟨.security,⟨4,_⟩⟩ => [account 12 (12,8),account 16 (16,4)]
  | ⟨.liability,⟨2,_⟩⟩ => [account 12 (16,4),account 16 (12,8)]
  | _ => [fun _ => none]

example :
    let l : Paragraph := ⟨.security,4⟩
    let r : Paragraph := ⟨.liability,2⟩
    (∀ k : Field, (crossed l).map (fun row => row k) =
        (crossed r).map (fun row => row k) ∨
      (crossed l).map (fun row => row k) = ((crossed r).map (fun row => row k)).reverse) ∧
    ¬ ∃ o, ∀ p ∈ [l] ++ [r], ∃ row ∈ crossed p, extendsReport o row := by
  dsimp only
  constructor
  · intro k
    cases k with
    | award => exact Or.inl rfl
    | balances => exact Or.inr rfl
  · rintro ⟨o,all⟩
    obtain ⟨u,hu,fitU⟩ := all ⟨.security,4⟩ (.head _)
    obtain ⟨v,hv,fitV⟩ := all ⟨.liability,2⟩ (.tail _ (.head _))
    change u ∈ [account 12 (12,8),account 16 (16,4)] at hu
    change v ∈ [account 12 (16,4),account 16 (12,8)] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · cases (fitU .balances _ rfl).symm.trans (fitV .balances _ rfl)
    · cases (fitU .award _ rfl).symm.trans (fitV .award _ rfl)
    · cases (fitU .award _ rfl).symm.trans (fitV .award _ rfl)
    · cases (fitU .balances _ rfl).symm.trans (fitV .balances _ rfl)
end

end Obligations.Audit.ParagraphJoinTree
