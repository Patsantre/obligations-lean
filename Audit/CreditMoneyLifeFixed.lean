import Audit.CreditMoneyLifeBridge

namespace Obligations.Audit.CreditMoneyLifeFixed
open CreditMoneyCatalog CreditMoneyScan CreditMoneyComplete CreditMoneyVersions
open CreditMoneyLife CreditMoneyLifeBridge CreditMoneyLifeSeries
open CreditMoneyRegistry (Reading)
open Discharge
variable {P I : Type} [DecidableEq P] {ks : I → Key P}

theorem referenced (s : Reading) {k : Key P} (t : Option Surety.Moment) (p : State k)
    (xs : List (Slice P)) (qs : List (State k)) (h : path s t p xs qs)
    (x : Slice P) (m : x ∈ xs) (ref : k ∈ references x.book x.posts) :
    Nonempty (Entry x k) := by
  induction xs generalizing t p qs with
  | nil => contradiction
  | cons y ys ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [path] at h
      rcases List.mem_cons.mp m with rfl|e
      · rcases h.1 with ⟨no,_⟩|⟨entry,_⟩
        · exact False.elim (no ref)
        exact ⟨entry⟩
      exact ih _ _ _ h.2 e

def fixed (xs : List (Slice P)) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.book.duties = y.book.duties

theorem sufficient (s : Reading) (xs : List (Slice P)) (same : fixed xs)
    (ok : check s xs = true) : scan xs = none := by
  obtain ⟨o,_,w⟩ := (CreditMoneyLifeSeries.exact ..).mp ok
  apply (complete ..).mpr
  intro x mx k mk
  obtain ⟨y,my,ref⟩ := (covered ..).mp mk
  have row := referenced s _ _ _ _ (w ⟨k,mk⟩)
  obtain ⟨e⟩ := row y my ref
  obtain ⟨d,h⟩ := duty y k e
  rw [same y my x mx] at h
  have member : d ∈ x.book.duties.filter (·.target == k) := by rw [h]; exact .head _
  obtain ⟨md,eq⟩ := List.mem_filter.mp member
  exact row x mx ((CreditMoneyCatalog.member ..).mpr (.inl ⟨d,md,by simpa using eq⟩))

theorem opening (x : Version ks) (i : I) :
    ∃ d, x.book.findDuty (ks i) = .ok d ∧ opens (focus x i) = d.case.schedule.opens := by
  let r := x.frame.rows i
  have h := r.checked
  rw [CreditOperationReview.review] at h
  obtain ⟨d,found,_⟩ := (LedgerInsert.seq ..).mp h
  refine ⟨d,?_,?_⟩
  · rw [← x.frame.same i]
    exact found
  change r.history.schedule.opens = _
  rw [(x.book.history_preserves_facts _ _ _ _ _ found r.hist).2]

theorem consistent (x : Version ks) (ys : List (Version ks))
    (h : fixed (raw x :: ys.map raw)) : stable x ys := by
  induction ys generalizing x with
  | nil => trivial
  | cons y ys ih =>
    rw [List.map_cons] at h
    refine ⟨fun i => ?_,ih y (fun u m v n => h u (.tail _ m) v (.tail _ n))⟩
    have same : x.book.duties = y.book.duties := h _ (.head _) _ (.tail _ (.head _))
    obtain ⟨d,f,dx⟩ := opening x i
    obtain ⟨e,g,ey⟩ := opening y i
    unfold Book.findDuty at f g
    rw [same] at f
    cases Except.ok.inj (f.symm.trans g)
    exact dx.trans ey.symm

theorem equivalent (s : Reading) (x : Slice P) (ys : List (Slice P))
    (h : fixed (x::ys)) :
    check s (x::ys) = true ↔ CreditMoneyVerdict.validate s x ys = none := by
  rw [CreditMoneyVerdict.exact]
  have eq (a : Version (key (keys (x::ys)))) (bs : List (Version (key (keys (x::ys)))))
      (front : raw a = x) (rest : bs.map raw = ys) :
      check s (x::ys) = true ↔ ∃ v, CreditMoneyTransitions.joint s a
        (CreditMoneyReplay.due a.frame) bs v := by
    have hh : fixed (raw a :: bs.map raw) := by rw [front,rest]; exact h
    have all : ∀ k ∈ keys (raw a :: bs.map raw), ∃ i, key (keys (x::ys)) i = k := by
      intro k m
      rw [front,rest] at m
      exact ⟨⟨k,m⟩,rfl⟩
    exact (show check s (x::ys) = true ↔ check s (raw a :: bs.map raw) = true by
      rw [front,rest]).trans (CreditMoneyLifeBridge.same s a bs (consistent a bs hh) all)
  constructor
  · intro pass
    obtain ⟨us,e⟩ := (CreditMoneyComplete.exact ..).mp (sufficient s _ h pass)
    cases us with
    | nil => contradiction
    | cons a bs =>
      obtain ⟨front,rest⟩ := List.cons.inj e
      obtain ⟨v,w⟩ := (eq a bs front rest).mp pass
      exact ⟨a,bs,v,front,rest,w⟩
  rintro ⟨a,bs,v,front,rest,w⟩
  exact (eq a bs front rest).mpr ⟨v,w⟩

open BatchCounterSeries BatchCounterBands BatchCounterClosed
open BatchSetoffSeries (File Case)

variable {Q R : Type} (f : File P Q R) (dir : Directory P) (hs : List (Instruction P))
  (vs : List (Posting P)) (b : Book String P)

theorem duties (last : finalBook f dir hs = some b) :
    b.duties = f.template.other.duties := by
  rw [finalBook] at last
  cases h : BatchCounterArchive.collect f dir [] 0 hs with
  | none => simp [h] at last
  | some rs =>
    rw [h] at last
    cases last
    rfl

theorem linked (a : Case P) (last : finalBook f dir hs = some b)
    (link : CreditMoneyLinked.linked f dir a hs vs b)
    (s : Reading) (x : Slice P) (ys : List (Slice P))
    (books : ∀ z ∈ x::ys, CreditMoneyAllKeys.source f dir hs vs b z) :
    (∃ o, joint s (x::ys) o) ↔ CreditMoneyAllKeys.common f dir a hs vs s x ys := by
  have ds (z) (m : z ∈ x::ys) : z.book.duties = f.template.other.duties := by
    rcases (books z m).2.2 with eq|e
    · rw [eq]
      exact duties _ _ _ _ last
    exact duties f dir (BatchCounterAsOf.notices z.time.day hs) _ e
  have h : fixed (x::ys) := fun z mz w mw => (ds z mz).trans (ds w mw).symm
  exact (CreditMoneyLifeSeries.exact ..).symm.trans ((equivalent s x ys h).trans
    (CreditMoneyAllKeys.exact f dir a hs vs b link s x ys books))

end Obligations.Audit.CreditMoneyLifeFixed
