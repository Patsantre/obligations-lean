import Audit.ParagraphJoinTree
import Audit.PaymentDischargeConsistency

namespace Obligations.Audit.PaymentParagraphSearch
open PaymentAllocation Consistency ParagraphFields ParagraphFieldSearch Paragraphs
open PaymentDischargeConsistency

abbrev OrderReport := Report Unit (fun _ => Order)

private def records (orders : List Order) : List OrderReport :=
  orders.map fun k _ => some k

/-- Обе ведомости называют очередность. Остальные параграфы в этом
предметном случае не сообщают о ней сведений. -/
def rows (allocation settlement : List Order) : Rows Unit (fun _ => Order)
  | ⟨.performance,⟨14,_⟩⟩ => records allocation
  | ⟨.termination,⟨1,_⟩⟩ => records settlement
  | _ => [fun _ => none]

private theorem records_exact (ks : List Order) (o : Unit → Order) :
    (∃ r ∈ records ks, extendsReport o r) ↔ o () ∈ ks := by
  constructor
  · rintro ⟨r,mem,h⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    rwa [h () k rfl]
  · intro hk
    exact ⟨_,List.mem_map.mpr ⟨_,hk,rfl⟩,by rintro ⟨⟩ v eq; exact Option.some.inj eq⟩

theorem search_exact (xs ys : List Order) (base : OrderReport) :
    (∃ b, b ∈ survivors [()] (rows xs ys) base) ↔
      ∃ k ∈ xs, k ∈ ys ∧ extendsReport (fun _ => k) base := by
  rw [existence_exact [()] (by simp) _ _ (fun _ => Order.only .first)]
  constructor
  · rintro ⟨o,hb,h⟩
    exact ⟨o (), (records_exact xs o).mp (h ⟨.performance,14⟩),
      (records_exact ys o).mp (h ⟨.termination,1⟩),hb⟩
  · rintro ⟨k,hx,hy,hb⟩
    refine ⟨fun _ => k,hb,fun p => ?_⟩
    unfold rows
    split
    · exact (records_exact xs _).mpr hx
    · exact (records_exact ys _).mpr hy
    · exact ⟨_,.head _,by simp [extendsReport]⟩

/-- Распределение и исполнение можно наблюдать независимо. Совместное
прохождение поиска означает, что одна проводка удовлетворяет обоим наблюдениям. -/
theorem observed_payment_exact (a : Assessment PaymentConsistency.History Unit)
    (orders : List Order) (base : OrderReport)
    (left right : Amounts → (Account → Nat) → Bool)
    (valid : ∀ k ∈ orders, settlement.admissible {a with history := {a.history with order := k}}) :
    (∃ b, b ∈ survivors [()] (rows (supportedOrders a.history orders left)
      (supportedOrders a.history orders right)) base) ↔
      ∃ k ∈ orders, extendsReport (fun _ => k) base ∧ ∃ shares out,
        Composition.Witness combined {a with history := {a.history with order := k}} (shares,out) ∧
        left shares out = true ∧ right shares out = true := by
  rw [search_exact]
  constructor
  · rintro ⟨k,hl,hr,hb⟩
    obtain ⟨hk,s,out,w,l⟩ := (supportedOrders_exact a orders left valid k).mp hl
    obtain ⟨_,t,rest,v,r⟩ := (supportedOrders_exact a orders right valid k).mp hr
    cases combined_outcome_unique _ w.1 v.1
    exact ⟨k,hk,hb,s,out,w,l,r⟩
  · rintro ⟨k,hk,hb,s,out,w,l,r⟩
    exact ⟨k,(supportedOrders_exact a orders left valid k).mpr ⟨hk,s,out,w,l⟩,
      (supportedOrders_exact a orders right valid k).mpr ⟨hk,s,out,w,r⟩,hb⟩

private abbrev allocationParagraph : Paragraph := ⟨.performance,14⟩
private abbrev settlementParagraph : Paragraph := ⟨.termination,1⟩

/-- Для спора о распределении платежа строится порядок присоединения всех
105 параграфов. Первой ведомостью служат очередности, уже согласованные
с обеими записями. Остальные поля дела здесь не рассматриваются. -/
theorem payment_join_order (xs ys : List Order) (chosen : ∃ k ∈ xs, k ∈ ys) :
    let common := xs.filter (fun k => k ∈ ys)
    ∃ ps, (∀ p : Paragraph, p ∈ ps) ∧ ParagraphJoinTree.JoinOrder (rows common ys) ps := by
  intro common
  let root := allocationParagraph
  let child := settlementParagraph
  letI := Classical.propDecidable
  let others := ParagraphReview.paragraphs.filter fun p => p ≠ root ∧ p ≠ child
  let book := rows common ys
  obtain ⟨k,hx,hy⟩ := chosen
  have hc : k ∈ common := List.mem_filter.mpr ⟨hx,by simpa using hy⟩
  have first : ParagraphJoinTree.JoinOrder book [root] :=
    .independent .empty ⟨_,List.mem_map.mpr ⟨k,hc,rfl⟩⟩ (by simp)
  have pair : ParagraphJoinTree.JoinOrder book [child,root] := by
    apply ParagraphJoinTree.JoinOrder.attach first (List.Mem.head [])
    intro old hold
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hold
    have allowed : j ∈ ys := by simpa using (List.mem_filter.mp hj).2
    exact ⟨_,List.mem_map.mpr ⟨j,allowed,rfl⟩,fun _ _ _ _ h _ => h⟩
  have blank (p : Paragraph) (h : p ∈ others) : book p = [fun _ => none] := by
    have diff : p ≠ root ∧ p ≠ child := by simpa using (List.mem_filter.mp h).2
    change rows common ys p = _
    unfold rows
    split <;> first | rfl | exact False.elim (diff.1 rfl) | exact False.elim (diff.2 rfl)
  have addOthers (ps : List Paragraph) (subset : ∀ p ∈ ps, p ∈ others) :
      ParagraphJoinTree.JoinOrder book (ps ++ [child,root]) := by
    induction ps with
    | nil => exact pair
    | cons p tail ih =>
      have emptyRow := blank p (subset p (.head _))
      apply ParagraphJoinTree.JoinOrder.independent (ih (fun q h => subset q (.tail _ h)))
      · rw [emptyRow]; exact ⟨_,.head _⟩
      · intro _ _ key seen
        obtain ⟨r,hr,v,value⟩ := seen
        simp [emptyRow,List.mem_cons] at hr
        subst r
        contradiction
  refine ⟨others ++ [child,root],?_,addOthers others (fun _ h => h)⟩
  intro p
  by_cases hr : p = root
  · exact hr ▸ List.mem_append_of_mem_right others (.tail _ (.head _))
  by_cases hc : p = child
  · exact hc ▸ List.mem_append_of_mem_right others (.head _)
  exact List.mem_append_of_mem_left _ (List.mem_filter.mpr
    ⟨ParagraphReview.covers p,by simp [hr,hc]⟩)

end Obligations.Audit.PaymentParagraphSearch
