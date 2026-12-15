import Audit.TransferTotals

namespace Obligations.Audit.TransferDelta
open CreditMoneyCatalog CreditMoneyLife FormationCheck FormationTransfer
open CreditMoneyRegistry (Reading)
open CreditMoneyLifeSeries (Results)
open CreditMoneyComplete (raw found)
variable {P : Type} [DecidableEq P]

def complete (xs : List (Slice P)) (b : Bundle P) :=
  exclusive b.tickets = true ∧ ∀ x ∈ active b xs, balanced b x.time

def certify (os : Sources P) (s : Reading) (xs : List (Slice P)) (bs : List (Bundle P)) :=
  TransferDelta.check os s xs bs &&
  bs.all (fun b => exclusive b.tickets && (active b xs).all (fun x => balance b x.time))

def perDate (xs : List (Slice P)) (out : Results xs) (b : Bundle P) :=
  ∃ mem : b.link.origin.target ∈ keys xs,
    ∀ v r, State.live v r ∈ out ⟨b.link.origin.target,mem⟩ →
      let t := v.frame.time
      let n := (r ()).due
      aligned b (raw v) ∧
      ∃ z, agrees b.link.origin b.link.terms t n z ∧
        (∀ y m, agrees b.link.origin b.link.terms t m y → y = z ∧ m = n) ∧
        ∃ (f : Ledger P), ∃ a, book b.link t = some f ∧ f.atTime t = .ok a ∧
          n = a.remaining ∧ n + credited b t + a.byIdentity = b.link.origin.principal ∧
          z.share + z.retained + credited b t + a.byIdentity = b.link.origin.principal

theorem joinRows (os : Sources P) (s : Reading) (xs : List (Slice P)) (out : Results xs)
    (b : Bundle P) (good : FormationHistory.joint os s xs out)
    (link : linked os xs out b.link) (audit : traced xs b) (all : complete xs b) :
    perDate xs out b := by
  obtain ⟨m,each⟩ := eachDate os xs out b.link link
  refine ⟨m,?_⟩
  intro v r live t n
  have inside := FormationTimeline.occurs _ _ _ _ _ (good.1.2 ⟨_,m⟩) v r live
  have ref := found (raw v) (v.frame.rows ())
  rw [v.frame.same] at ref
  have mx : raw v ∈ active b xs := List.mem_filter.mpr ⟨inside,decide_eq_true ref⟩
  obtain ⟨z,ok,one,_⟩ := each v r live
  exact ⟨audit.2.1 _ mx,z,ok,one,conservation _ _ _ _ (all.2 _ mx) ok⟩

theorem exact (os : Sources P) (s : Reading) (xs : List (Slice P)) (bs : List (Bundle P)) :
    certify os s xs bs = true ↔
      distinctSources (bs.map Bundle.link) = true ∧
      ∃ out, (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
        (∀ d other reply, FormationCase.consistent os s xs d other reply → other = out) ∧
        ∀ b ∈ bs, linked os xs out b.link ∧ traced xs b ∧ complete xs b ∧ perDate xs out b := by
  simp only [certify,Bool.and_eq_true,TransferDelta.joint,List.all_eq_true,balance_iff]
  constructor
  · rintro ⟨⟨keys,out,h,f⟩,all⟩
    have good := (h (fun _ _ => ⟨⟨False,False,False⟩,none⟩)).1
    refine ⟨keys,out,h,fun d _ _ w => (FormationCase.unique _ _ _ d w (h d)).1,?_⟩
    intro b m
    obtain ⟨link,trace⟩ := f b m
    exact ⟨link,trace,all b m,joinRows _ _ _ _ _ good link trace (all b m)⟩
  rintro ⟨keys,out,h,_,f⟩
  exact ⟨⟨keys,out,h,fun b m => ⟨(f b m).1,(f b m).2.1⟩⟩,fun b m => (f b m).2.2.1⟩

end Obligations.Audit.TransferDelta
