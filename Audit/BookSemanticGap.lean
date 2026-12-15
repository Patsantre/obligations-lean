import Audit.BookSemanticExact
namespace Obligations.Audit.BookSemantic
open BookUnified BookBeneficiary Consistency
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def openShare (xs : List Point) :=
  (solutions xs).any fun d => d != answer xs

theorem gap_iff (a : Input) (ha : model.admissible a) :
    model.gap a (.principal contribution) ↔ openShare a.history.rows = true := by
  simp only [openShare,List.any_eq_true,bne_iff_ne]
  have v := realization a (valid _ ha.2.2)
  constructor
  · rintro ⟨x,y,hx,hy,both,ne⟩
    have X : realizes a x := ⟨hx,fun n k z h => (both n k z h).1⟩
    have Y : realizes a y := ⟨hy,fun n k z h => (both n k z h).2⟩
    have px : x.delta + (x.share contribution : Int) = 50 :=
      X.2 .split _ _ ⟨rfl,rfl⟩
    have py : y.delta + (y.share contribution : Int) = 50 :=
      Y.2 .split _ _ ⟨rfl,rfl⟩
    change (x.share contribution : Int) ≠ y.share contribution at ne
    by_cases h : x.delta = answer a.history.rows
    · exact ⟨y.delta,(exhaustive a ha _).mpr ⟨y,Y,rfl⟩,by omega⟩
    exact ⟨x.delta,(exhaustive a ha _).mpr ⟨x,X,rfl⟩,h⟩
  · rintro ⟨d,m,e⟩
    obtain ⟨x,hx,rfl⟩ := (exhaustive a ha d).mp m
    let y := witness a.history.rows
    refine ⟨x,y,hx.1,v.1,fun n k z h => ⟨hx.2 n k z h,v.2 n k z h⟩,?_⟩
    have px : x.delta + (x.share contribution : Int) = 50 := hx.2 .split _ _ ⟨rfl,rfl⟩
    have py : answer a.history.rows + (y.share contribution : Int) = 50 := v.2 .split _ _ ⟨rfl,rfl⟩
    change (x.share contribution : Int) ≠ y.share contribution
    omega

theorem balance_closed (a : Input) : ¬ model.gap a .combined := by
  rintro ⟨_,_,_,_,both,ne⟩
  have h := both .split _ _ ⟨rfl,rfl⟩
  exact ne (h.1.trans h.2.symm)
end Obligations.Audit.BookSemantic
