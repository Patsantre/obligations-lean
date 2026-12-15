import Audit.BookLodgeClaimsJoint
namespace Obligations.Audit.BookLodgeClaims
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)

variable (f : File) (p : Pair) (b : Amounts) (r : Result)

def changeOrder (y : Amounts) : Result :=
  {r with posted := y, due := rest b y r.phase}

theorem repost (h : consistent f p b r) (q : Pair) (y : Amounts)
    (a : post q b f.principal = some y) :
    consistent f q b (changeOrder b r y) := by
  obtain ⟨date,pos,_,⟨d,run,last,eq,edition,notice,pay,_⟩,_⟩ := h
  obtain ⟨o,choice,ok⟩ := (post_iff ..).mp a
  refine ⟨date,pos,⟨o,choice,ok⟩,⟨d,run,last,eq,edition,notice,pay,?_⟩,rfl,rightsOf _⟩
  rw [(effects f d run last).1,eq]
  exact conserve b o _ _ _ ok

theorem bounds (h : consistent f p b r) :
    f.principal ≤ b.total ∧ r.posted.first ≤ b.first ∧ r.posted.second ≤ b.second ∧
    r.posted.total = f.principal ∧ r.due = rest b r.posted r.phase := by
  obtain ⟨_,_,⟨_,_,a,c,t,_⟩,_,d,_⟩ := h
  exact ⟨t ▸ Nat.add_le_add a c,a,c,t,d⟩

theorem sameTotal (h : consistent f p b r) (q : Pair) (u : Result) (g : consistent f q b u) :
    r.phase = u.phase ∧ r.incomeTo = u.incomeTo ∧ r.due.total = u.due.total := by
  obtain ⟨d,run,_,eq,_,_,pay,bal⟩ := h.2.2.2.1
  obtain ⟨z,read,_,phase,_,_,income,acc⟩ := g.2.2.2.1
  have same := Option.some.inj (run.symm.trans read)
  subst z
  exact ⟨eq.symm.trans phase,pay.symm.trans income,Nat.add_right_cancel (bal.trans acc.symm)⟩

def firstFree := binary 7 7 false true
def secondFree := binary 7 7 true false

theorem extremes (h : consistent f p b r) :
    consistent f firstFree b (changeOrder b r ⟨min f.principal b.first,f.principal-b.first⟩) ∧
    consistent f secondFree b (changeOrder b r ⟨f.principal-b.second,min f.principal b.second⟩) := by
  have cap := (bounds _ _ _ _ h).1
  constructor
  · exact repost _ _ _ _ h _ _
      ((unsecuredPrice firstFree b f.principal rfl rfl rfl rfl _).mpr ⟨cap,rfl⟩)
  apply repost _ _ _ _ h
  apply (post_iff ..).mpr
  refine ⟨.firstThen .second,rfl,?_⟩
  simp only [Order.Allows,Amounts.total,and_true] at *
  omega

def determined := r.phase = .returned ∨ b.first = 0 ∨ b.second = 0 ∨ f.principal = b.total

theorem stable (h : consistent f p b r) :
    (∀ q u, consistent f q b u → u.due = r.due) ↔ determined f b r := by
  constructor
  · intro all
    obtain ⟨left,right⟩ := extremes f p b r h
    have eq := congrArg Amounts.first ((all _ _ left).trans (all _ _ right).symm)
    have pos := h.2.1
    have cap := (bounds _ _ _ _ h).1
    by_cases returned : r.phase = .returned
    · exact Or.inl returned
    simp only [changeOrder,rest,credited,if_neg returned,determined,Amounts.total] at eq cap ⊢
    omega
  intro condition q u other
  have eq := (sameTotal _ _ _ _ h q u other).1
  obtain ⟨_,a,c,t,d⟩ := bounds _ _ _ _ h
  obtain ⟨_,a',c',t',d'⟩ := bounds _ _ _ _ other
  rw [d,d',← eq]
  by_cases returned : r.phase = .returned
  · simp [rest,credited,returned]
  simp only [determined,Amounts.total] at condition t t'
  have one : u.posted.first = r.posted.first := by
    rcases condition with z|z|z|z
    · contradiction
    · omega
    · omega
    · omega
  have two : u.posted.second = r.posted.second := by omega
  simp [rest,one,two]

theorem actualReturn (h : consistent f p b r) :
    (r.due = b ↔ r.phase = .returned) ∧
    (r.due.total = 0 ↔ f.principal = b.total ∧ r.phase ≠ .returned) := by
  have pos := h.2.1
  obtain ⟨cap,a,c,t,d⟩ := bounds _ _ _ _ h
  rw [d]
  cases b
  by_cases returned : r.phase = .returned <;>
    simp [rest,credited,returned,Amounts.total] at cap a c t ⊢ <;> omega

end Obligations.Audit.BookLodgeClaims
