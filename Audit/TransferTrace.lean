import Audit.TransferTickets

namespace Obligations.Audit.TransferDelta
open CreditMoneyCatalog CreditOperations FormationCheck
open CreditMoneyRegistry (Reading)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

def active (b : Bundle P) (xs : List (Slice P)) :=
  xs.filter (fun x => decide (b.link.origin.target ∈ references x.book x.posts))

def incoming (b : Bundle P) (xs : List (Slice P)) :=
  b.link.terms.entries.payments.filter (fun w => decide (w.right = b.link.origin.target.duty) &&
    xs.any (fun x => !x.time.before w.time))

def verify (xs : List (Slice P)) (b : Bundle P) : Bool :=
  separate b.tickets &&
  (active b xs).all (inspect b) &&
  (incoming b xs).all (fun w => b.tickets.any (fun a => decide (a.wire = w))) &&
  b.tickets.all (fun a => decide (a.wire ∈ incoming b xs) &&
    (active b xs).any (fun x => decide (a ∈ visible b x.time)))

def traced (xs : List (Slice P)) (b : Bundle P) :=
  separate b.tickets = true ∧
  (∀ x ∈ active b xs, aligned b x) ∧
  (∀ w ∈ incoming b xs, ∃ a ∈ b.tickets, a.wire = w) ∧
  ∀ a ∈ b.tickets, a.wire ∈ incoming b xs ∧ ∃ x ∈ active b xs, a ∈ visible b x.time

theorem verify_iff (xs : List (Slice P)) (b : Bundle P) :
    verify xs b = true ↔ traced xs b := by
  simp only [verify,traced,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,inspect_iff,and_assoc]

def check (os : Sources P) (s : Reading) (xs : List (Slice P)) (bs : List (Bundle P)) :=
  FormationTransfer.check os s xs (bs.map Bundle.link) && bs.all (verify xs)

theorem joint (os : Sources P) (s : Reading) (xs : List (Slice P)) (bs : List (Bundle P)) :
    check os s xs bs = true ↔
      FormationTransfer.distinctSources (bs.map Bundle.link) = true ∧
      ∃ out, (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
        ∀ b ∈ bs, FormationTransfer.linked os xs out b.link ∧ traced xs b := by
  rw [check,Bool.and_eq_true,FormationTransfer.joint,List.all_eq_true]
  constructor
  · rintro ⟨⟨keys,out,h,f⟩,v⟩
    exact ⟨keys,out,h,fun b m => ⟨f _ (List.mem_map.mpr ⟨b,m,rfl⟩),(verify_iff ..).mp (v b m)⟩⟩
  rintro ⟨keys,out,h,f⟩
  refine ⟨⟨keys,out,h,?_⟩,fun b m => (verify_iff ..).mpr (f b m).2⟩
  intro l m
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
  exact (f b mb).1

theorem stable (xs : List (Slice P)) (b : Bundle P) (h : traced xs b)
    (x y : Slice P) (mx : x ∈ active b xs) (my : y ∈ active b xs)
    (r s : Row P) (mr : r ∈ rows b x) (ms : s ∈ rows b y) (id : r.id = s.id) :
    r.when = s.when ∧ r.extent = s.extent := by
  obtain ⟨_,_,_,_,_,left,_⟩ := h.2.1 x mx
  obtain ⟨_,_,_,_,_,right,_⟩ := h.2.1 y my
  obtain ⟨a,ma,ia,ta,pa,_⟩ := left r mr
  obtain ⟨c,mc,ic,tc,pc,_⟩ := right s ms
  have eq := unique _ h.1 a c (List.mem_filter.mp ma).1 (List.mem_filter.mp mc).1
    (.inl (ia.trans (id.trans ic.symm)))
  subst c
  exact ⟨ta.symm.trans tc,Option.some.inj (pa.symm.trans pc)⟩

theorem noSwap (xs : List (Slice P)) (b : Bundle P) (h : traced xs b)
    (u v : Wire P) (mu : u ∈ incoming b xs) (mv : v ∈ incoming b xs)
    (same : u.id = v.id ∨ u.time = v.time) : u = v := by
  obtain ⟨a,ma,rfl⟩ := h.2.2.1 u mu
  obtain ⟨c,mc,rfl⟩ := h.2.2.1 v mv
  exact congrArg Ticket.wire (unique _ h.1 _ _ ma mc same)

theorem accounted (xs : List (Slice P)) (b : Bundle P) (h : traced xs b)
    (w : Wire P) (m : w ∈ incoming b xs) :
    ∃ x ∈ active b xs, ∃ f n, book b.link x.time = some f ∧ change f w.time n ∧
      (n = 0 ∨ ∃ r ∈ rows b x, r.id = w.id ∧ r.when = w.time ∧
        n = units b.link.origin.principal (some r.extent)) := by
  obtain ⟨a,ma,rfl⟩ := h.2.2.1 w m
  obtain ⟨_,x,mx,v⟩ := h.2.2.2 a ma
  obtain ⟨f,ws,get,_,_,_,all⟩ := h.2.1 x mx
  obtain ⟨_,fit,e,z⟩ := all a v
  refine ⟨x,mx,f,_,get,e,?_⟩
  rcases z with none|⟨r,mr,i,t,p,_⟩
  · exact .inl ((positive _ _ fit).mpr none)
  exact .inr ⟨r,mr,i.symm,t.symm,congrArg _ p⟩

end Obligations.Audit.TransferDelta
