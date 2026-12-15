import Audit.BookClaimMixedScale
namespace Obligations.Audit.BookClaimMixedPrecision
open BookClaimMixed BookClaimMixedRun BookClaimMixedScale BookClaimScale
open BookClaimMixedLedger BookClaimDivision BookClaimJournal
open BookClaimCession (Letter)
open BookClaimChannelsAccount (informed)
open BookClaimChannels (State legal)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 6000000

theorem knownLater (k : Nat) (s : State) (rs : List Row) (xs : List Line)
    (h : legal s (rs.map (magnify k)) xs) : known rs := by
  induction rs generalizing s xs with
  | nil => simp [known]
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨o,c,_⟩,t⟩ := h
      intro q m
      rcases List.mem_cons.mp m with eq|hit
      · subst q; exact ⟨o,c⟩
      exact ih _ _ t q hit

variable (b : Amounts) (a z : Nat) (buyer : String) (n : Letter) (rs us : List Row)

def admits (k : Nat) :=
  0 < k ∧ ∃ m, audit buyer n (scale k b) (k*a) ((rs ++ us).map (magnify k)) (k*z) m

def ready :=
  let k := unitFor rs.length b rs
  known rs ∧ known us ∧
  ∀ xs, follows (scale k b) (rs.map (magnify k)) xs →
    valid (scale k b) (k*a) (k*z) xs

theorem normalize (k l : Nat) (pk : 0 < k) (pl : 0 < l) (xs ys : List Line)
    (p : follows (scale k b) (rs.map (magnify k)) xs)
    (q : follows (scale l b) (rs.map (magnify l)) ys) :
    valid (scale k b) (k*a) (k*z) xs ↔ valid (scale l b) (l*a) (l*z) ys := by
  rw [←bounds _ _ _ _ _ pl,←bounds k (scale l b) (l*a) (l*z) ys pk,
      (independent _ _ _ _ _ _ p q).1,compose,compose,←Nat.mul_assoc l k,←Nat.mul_assoc l k,
      ←Nat.mul_assoc k l,←Nat.mul_assoc k l,Nat.mul_comm l k]

theorem exact (le : a ≤ b.first) (v : prior buyer n rs) (w : informed buyer n us) :
    (∃ k, admits b a z buyer n rs us k) ↔ ready b a z rs us := by
  constructor
  · rintro ⟨k,pos,m,eq,i,j,p,q,t,_⟩
    have cut1 := BookClaimMixedDate.unique buyer n _ _ i j
    have cut2 := BookClaimMixedDate.unique buyer n _ _ (priorAt k _ _ _ v) (afterAt k _ _ _ w)
    rw [←eq,List.map_append,cut2] at cut1
    obtain ⟨e,f⟩ := Prod.mk.inj cut1
    have u := (BookClaimChannelsSplit.split_iff ..).mpr q
    have ok := (ledger _ _ _ _ _ _ _ _ _ (show k*a ≤ (scale k b).first from Nat.mul_le_mul_left k le) p i j u).mp t
    rw [←e] at p
    rw [←f] at u
    have known1 := necessary _ _ _ _ p
    refine ⟨known1,knownLater _ _ _ _ u,?_⟩
    intro ys y
    exact (normalize _ _ _ _ _ _ pos ((BookClaimScale.complete ..).mp known1).1 _ _ p y).mp ok
  rintro ⟨i,j,ok⟩
  let k := unitFor rs.length b rs
  obtain ⟨pk,xs,p⟩ := (BookClaimScale.complete b rs).mp i
  have h := ok xs p
  let s := cut (scale k b) (k*a) (k*z) xs
  have known2 : known (us.map (magnify k)) := by
    intro q m
    obtain ⟨r,e,rfl⟩ := List.mem_map.mp m
    exact j r e
  obtain ⟨l,pl,ys,q⟩ := BookClaimChannelScale.enough _ s _ rfl known2
  refine ⟨l*k,Nat.mul_pos pl pk,?_⟩
  rw [←compose,←twice,List.map_append,List.map_append,Nat.mul_assoc,Nat.mul_assoc]
  have le' : l*(k*a) ≤ (scale l (scale k b)).first := Nat.mul_le_mul_left l (Nat.mul_le_mul_left k le)
  refine ⟨_,build _ _ _ _ _ _ _ _ le' (priorAt l _ _ _ (priorAt k _ _ _ v))
    (afterAt l _ _ _ (afterAt k _ _ _ w)) (scaled l _ _ _ p)
    ((bounds _ _ _ _ _ pl).mpr h) ys ?_⟩
  rw [cutAt]
  exact q

end Obligations.Audit.BookClaimMixedPrecision
