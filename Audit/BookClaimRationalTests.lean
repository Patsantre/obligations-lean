import Audit.BookClaimRationalJoint
namespace Obligations.Audit.BookClaimRationalTests
open BookClaimRational BookClaimRationalOrder BookClaimRationalDecision
open BookClaimRationalCheck BookClaimRationalJoint
open BookClaimMixedTests (b r u first pre v w)
open BookClaimCessionTests (buyer msg)
open BookClaimExposure (paid paid105)
open BookSameData (bill)
open BookEditionsTests (points)
open BookClaimTwoTests (pay)
open BookClaimDivision (Row)
open BookClaimSeriesTests (equal designated)
open BookPointLinks (sample)
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

def data : Data :=
  ⟨b,280,buyer,msg,[r],[u],first,by decide,v,w,pre,by
    intro t h
    have := (List.mem_cons.mp h).resolve_right (by simp)
    subst t
    exact ⟨.proportional,rfl⟩⟩

def link : Link data :=
  ⟨paid,1,pay,28,29,bill,[],points,true,[],
    ⟨(BookClaimFrameFamily.family105 ..).mpr ⟨paid105,by simp⟩,by decide,by decide,
      by decide,(BookClaimPartialJoint.share ..).mpr (by decide)⟩,rfl,rfl⟩

def later : List Row :=
  [⟨{sample 2 260 12 12 with recipient := buyer},equal⟩,⟨sample 3 1 13 13,designated⟩]

def interior : Data :=
  ⟨b,280,buyer,msg,[r],later,first,by decide,v,by
    intro t h
    simp only [later,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨rfl,.inr rfl⟩
    exact ⟨rfl,.inl rfl⟩,pre,by
    intro t h
    simp only [later,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨.proportional,rfl⟩
    exact ⟨.only .first,rfl⟩⟩

theorem middle :
    interior.low = 19 ∧ interior.high = 29 ∧ test interior = 20 ∧
    probe interior 19 = some false ∧ probe interior 29 = some false ∧
    probe interior 20 = some true ∧ decideDebt interior = some (true,false) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem witness105 :
    (∀ i j, data.possible i j ↔ 0 < j ∧ j*19 ≤ i ∧ i ≤ j*29) ∧
    data.possible 39 2 ∧ answer link true ∧ answer link false ∧
    (∃ t : Trial interior, t.closed) ∧ ¬ (∀ t : Trial interior, t.closed) := by
  obtain ⟨x,y,h,u,z⟩ := classify link
  have eq : decideDebt data = some (true,false) := rfl
  rw [eq] at h
  cases Option.some.inj h
  obtain ⟨i,j,k,g,q⟩ := sound interior
  rw [middle.2.2.2.2.2.2] at k
  cases Option.some.inj k
  exact ⟨data.interval,(data.interval ..).mpr (by decide),u.mp rfl,z.mp rfl,g.mp rfl,
    fun all => Bool.false_ne_true (q.mpr all)⟩

end Obligations.Audit.BookClaimRationalTests
