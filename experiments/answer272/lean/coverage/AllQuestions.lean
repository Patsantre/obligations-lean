import LayoutGrounds
import LayoutRanks
import LayoutTender
import LayoutPlace
import LayoutShares
import LayoutPerformance
import LayoutSecurity
import LayoutSureties
import LayoutEndSurety
import LayoutPromise
import LayoutReview
import LayoutReimbursement
import LayoutDeposit
import LayoutAssignment
import LayoutConveyance
import LayoutSuccessionCases
import LayoutRemedies
import LayoutInterestCases
import LayoutFaultCases
import LayoutIntervals
import LayoutClosing
import LayoutRelease
namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

/-- Номер определяет только форму вопроса и область. Все расчёты остаются в select. -/
noncomputable def cardsGrounds : List (Sigma Card) := [
  ⟨14, cardP014⟩,
  ⟨13, cardP013⟩,
  ⟨12, cardP012⟩,
  ⟨11, cardP011⟩,
  ⟨10, cardP010⟩,
  ⟨9, cardP009⟩,
  ⟨8, cardP008⟩,
  ⟨7, cardP007⟩,
  ⟨6, cardP006⟩,
  ⟨5, cardP005⟩,
  ⟨4, cardP004⟩,
  ⟨3, cardP003⟩,
  ⟨2, cardP002⟩,
  ⟨1, cardP001⟩]

noncomputable def cardsRanks : List (Sigma Card) := [
  ⟨24, cardP024⟩,
  ⟨23, cardP023⟩,
  ⟨22, cardP022⟩,
  ⟨21, cardP021⟩,
  ⟨20, cardP020⟩,
  ⟨19, cardP019⟩,
  ⟨18, cardP018⟩,
  ⟨17, cardP017⟩,
  ⟨16, cardP016⟩,
  ⟨15, cardP015⟩]

noncomputable def cardsTender : List (Sigma Card) := [
  ⟨34, cardP034⟩,
  ⟨33, cardP033⟩,
  ⟨32, cardP032⟩,
  ⟨31, cardP031⟩,
  ⟨30, cardP030⟩,
  ⟨29, cardP029⟩,
  ⟨28, cardP028⟩,
  ⟨27, cardP027⟩,
  ⟨26, cardP026⟩,
  ⟨25, cardP025⟩]

noncomputable def cardsPlace : List (Sigma Card) := [
  ⟨48, cardP048⟩,
  ⟨47, cardP047⟩,
  ⟨46, cardP046⟩,
  ⟨45, cardP045⟩,
  ⟨44, cardP044⟩,
  ⟨43, cardP043⟩,
  ⟨42, cardP042⟩,
  ⟨41, cardP041⟩,
  ⟨40, cardP040⟩,
  ⟨39, cardP039⟩,
  ⟨38, cardP038⟩,
  ⟨37, cardP037⟩,
  ⟨36, cardP036⟩,
  ⟨35, cardP035⟩]

noncomputable def cardsShares : List (Sigma Card) := [
  ⟨66, cardP066⟩,
  ⟨65, cardP065⟩,
  ⟨64, cardP064⟩,
  ⟨63, cardP063⟩,
  ⟨62, cardP062⟩,
  ⟨61, cardP061⟩,
  ⟨60, cardP060⟩,
  ⟨59, cardP059⟩,
  ⟨58, cardP058⟩,
  ⟨57, cardP057⟩,
  ⟨56, cardP056⟩,
  ⟨55, cardP055⟩,
  ⟨54, cardP054⟩,
  ⟨53, cardP053⟩,
  ⟨52, cardP052⟩,
  ⟨51, cardP051⟩,
  ⟨50, cardP050⟩,
  ⟨49, cardP049⟩]

noncomputable def cardsPerformance : List (Sigma Card) := [
  ⟨82, cardP082⟩,
  ⟨81, cardP081⟩,
  ⟨80, cardP080⟩,
  ⟨79, cardP079⟩,
  ⟨78, cardP078⟩,
  ⟨77, cardP077⟩,
  ⟨76, cardP076⟩,
  ⟨75, cardP075⟩,
  ⟨74, cardP074⟩,
  ⟨73, cardP073⟩,
  ⟨72, cardP072⟩,
  ⟨71, cardP071⟩,
  ⟨70, cardP070⟩,
  ⟨69, cardP069⟩,
  ⟨68, cardP068⟩,
  ⟨67, cardP067⟩]

noncomputable def cardsSecurity : List (Sigma Card) := [
  ⟨97, cardP097⟩,
  ⟨96, cardP096⟩,
  ⟨95, cardP095⟩,
  ⟨94, cardP094⟩,
  ⟨93, cardP093⟩,
  ⟨92, cardP092⟩,
  ⟨91, cardP091⟩,
  ⟨90, cardP090⟩,
  ⟨89, cardP089⟩,
  ⟨88, cardP088⟩,
  ⟨87, cardP087⟩,
  ⟨86, cardP086⟩,
  ⟨85, cardP085⟩,
  ⟨84, cardP084⟩,
  ⟨83, cardP083⟩]

noncomputable def cardsSureties : List (Sigma Card) := [
  ⟨111, cardP111⟩,
  ⟨110, cardP110⟩,
  ⟨109, cardP109⟩,
  ⟨108, cardP108⟩,
  ⟨107, cardP107⟩,
  ⟨106, cardP106⟩,
  ⟨105, cardP105⟩,
  ⟨104, cardP104⟩,
  ⟨103, cardP103⟩,
  ⟨102, cardP102⟩,
  ⟨101, cardP101⟩,
  ⟨100, cardP100⟩,
  ⟨99, cardP099⟩,
  ⟨98, cardP098⟩]

noncomputable def cardsEndSurety : List (Sigma Card) := [
  ⟨121, cardP121⟩,
  ⟨120, cardP120⟩,
  ⟨119, cardP119⟩,
  ⟨118, cardP118⟩,
  ⟨117, cardP117⟩,
  ⟨116, cardP116⟩,
  ⟨115, cardP115⟩,
  ⟨114, cardP114⟩,
  ⟨113, cardP113⟩,
  ⟨112, cardP112⟩]

noncomputable def cardsPromise : List (Sigma Card) := [
  ⟨132, cardP132⟩,
  ⟨131, cardP131⟩,
  ⟨130, cardP130⟩,
  ⟨129, cardP129⟩,
  ⟨128, cardP128⟩,
  ⟨127, cardP127⟩,
  ⟨126, cardP126⟩,
  ⟨125, cardP125⟩,
  ⟨124, cardP124⟩,
  ⟨123, cardP123⟩,
  ⟨122, cardP122⟩]

noncomputable def cardsReview : List (Sigma Card) := [
  ⟨142, cardP142⟩,
  ⟨141, cardP141⟩,
  ⟨140, cardP140⟩,
  ⟨139, cardP139⟩,
  ⟨138, cardP138⟩,
  ⟨137, cardP137⟩,
  ⟨136, cardP136⟩,
  ⟨135, cardP135⟩,
  ⟨134, cardP134⟩,
  ⟨133, cardP133⟩]

noncomputable def cardsReimbursement : List (Sigma Card) := [
  ⟨154, cardP154⟩,
  ⟨153, cardP153⟩,
  ⟨152, cardP152⟩,
  ⟨151, cardP151⟩,
  ⟨150, cardP150⟩,
  ⟨149, cardP149⟩,
  ⟨148, cardP148⟩,
  ⟨147, cardP147⟩,
  ⟨146, cardP146⟩,
  ⟨145, cardP145⟩,
  ⟨144, cardP144⟩,
  ⟨143, cardP143⟩]

noncomputable def cardsDeposit : List (Sigma Card) := [
  ⟨162, cardP162⟩,
  ⟨161, cardP161⟩,
  ⟨160, cardP160⟩,
  ⟨159, cardP159⟩,
  ⟨158, cardP158⟩,
  ⟨157, cardP157⟩,
  ⟨156, cardP156⟩,
  ⟨155, cardP155⟩]

noncomputable def cardsAssignment : List (Sigma Card) := [
  ⟨178, cardP178⟩,
  ⟨177, cardP177⟩,
  ⟨176, cardP176⟩,
  ⟨175, cardP175⟩,
  ⟨174, cardP174⟩,
  ⟨173, cardP173⟩,
  ⟨172, cardP172⟩,
  ⟨171, cardP171⟩,
  ⟨170, cardP170⟩,
  ⟨169, cardP169⟩,
  ⟨168, cardP168⟩,
  ⟨167, cardP167⟩,
  ⟨166, cardP166⟩,
  ⟨165, cardP165⟩,
  ⟨164, cardP164⟩,
  ⟨163, cardP163⟩]

noncomputable def cardsConveyance : List (Sigma Card) := [
  ⟨190, cardP190⟩,
  ⟨189, cardP189⟩,
  ⟨188, cardP188⟩,
  ⟨187, cardP187⟩,
  ⟨186, cardP186⟩,
  ⟨185, cardP185⟩,
  ⟨184, cardP184⟩,
  ⟨183, cardP183⟩,
  ⟨182, cardP182⟩,
  ⟨181, cardP181⟩,
  ⟨180, cardP180⟩,
  ⟨179, cardP179⟩]

noncomputable def cardsSuccessionCases : List (Sigma Card) := [
  ⟨203, cardP203⟩,
  ⟨202, cardP202⟩,
  ⟨201, cardP201⟩,
  ⟨200, cardP200⟩,
  ⟨199, cardP199⟩,
  ⟨198, cardP198⟩,
  ⟨197, cardP197⟩,
  ⟨196, cardP196⟩,
  ⟨195, cardP195⟩,
  ⟨194, cardP194⟩,
  ⟨193, cardP193⟩,
  ⟨192, cardP192⟩,
  ⟨191, cardP191⟩]

noncomputable def cardsRemedies : List (Sigma Card) := [
  ⟨216, cardP216⟩,
  ⟨215, cardP215⟩,
  ⟨214, cardP214⟩,
  ⟨213, cardP213⟩,
  ⟨212, cardP212⟩,
  ⟨211, cardP211⟩,
  ⟨210, cardP210⟩,
  ⟨209, cardP209⟩,
  ⟨208, cardP208⟩,
  ⟨207, cardP207⟩,
  ⟨206, cardP206⟩,
  ⟨205, cardP205⟩,
  ⟨204, cardP204⟩]

noncomputable def cardsInterestCases : List (Sigma Card) := [
  ⟨228, cardP228⟩,
  ⟨227, cardP227⟩,
  ⟨226, cardP226⟩,
  ⟨225, cardP225⟩,
  ⟨224, cardP224⟩,
  ⟨223, cardP223⟩,
  ⟨222, cardP222⟩,
  ⟨221, cardP221⟩,
  ⟨220, cardP220⟩,
  ⟨219, cardP219⟩,
  ⟨218, cardP218⟩,
  ⟨217, cardP217⟩]

noncomputable def cardsFaultCases : List (Sigma Card) := [
  ⟨240, cardP240⟩,
  ⟨239, cardP239⟩,
  ⟨238, cardP238⟩,
  ⟨237, cardP237⟩,
  ⟨236, cardP236⟩,
  ⟨235, cardP235⟩,
  ⟨234, cardP234⟩,
  ⟨233, cardP233⟩,
  ⟨232, cardP232⟩,
  ⟨231, cardP231⟩,
  ⟨230, cardP230⟩,
  ⟨229, cardP229⟩]

noncomputable def cardsIntervals : List (Sigma Card) := [
  ⟨250, cardP250⟩,
  ⟨249, cardP249⟩,
  ⟨248, cardP248⟩,
  ⟨247, cardP247⟩,
  ⟨246, cardP246⟩,
  ⟨245, cardP245⟩,
  ⟨244, cardP244⟩,
  ⟨243, cardP243⟩,
  ⟨242, cardP242⟩,
  ⟨241, cardP241⟩]

noncomputable def cardsClosing : List (Sigma Card) := [
  ⟨261, cardP261⟩,
  ⟨260, cardP260⟩,
  ⟨259, cardP259⟩,
  ⟨258, cardP258⟩,
  ⟨257, cardP257⟩,
  ⟨256, cardP256⟩,
  ⟨255, cardP255⟩,
  ⟨254, cardP254⟩,
  ⟨253, cardP253⟩,
  ⟨252, cardP252⟩,
  ⟨251, cardP251⟩]

noncomputable def cardsRelease : List (Sigma Card) := [
  ⟨272, cardP272⟩,
  ⟨271, cardP271⟩,
  ⟨270, cardP270⟩,
  ⟨269, cardP269⟩,
  ⟨268, cardP268⟩,
  ⟨267, cardP267⟩,
  ⟨266, cardP266⟩,
  ⟨265, cardP265⟩,
  ⟨264, cardP264⟩,
  ⟨263, cardP263⟩,
  ⟨262, cardP262⟩]

noncomputable def register : List (Sigma Card) :=
  cardsRelease ++
  cardsClosing ++
  cardsIntervals ++
  cardsFaultCases ++
  cardsInterestCases ++
  cardsRemedies ++
  cardsSuccessionCases ++
  cardsConveyance ++
  cardsAssignment ++
  cardsDeposit ++
  cardsReimbursement ++
  cardsReview ++
  cardsPromise ++
  cardsEndSurety ++
  cardsSureties ++
  cardsSecurity ++
  cardsPerformance ++
  cardsShares ++
  cardsPlace ++
  cardsTender ++
  cardsRanks ++
  cardsGrounds

theorem enumeration : register.map Sigma.fst = codes 272 := by rfl

def Distinct : List Nat → Prop
  | [] => True
  | k::ks => k ∉ ks ∧ Distinct ks

theorem bounded (n k : Nat) (h : n ∈ codes k) : n ≤ k := by
  induction k with
  | zero => simp [codes] at h
  | succ k ih =>
    rw [codes,List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · exact Nat.le_succ_of_le (ih h)

theorem distinct (k : Nat) : Distinct (codes k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih => exact ⟨fun h => Nat.not_succ_le_self k (bounded _ _ h),ih⟩

theorem no_repeats : Distinct (register.map Sigma.fst) := by
  rw [enumeration]
  exact distinct _

theorem covers_all (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 272) :
    ∃ c : Card n, Sigma.mk n c ∈ register := by
  have h : n ∈ register.map Sigma.fst := by rw [enumeration]; exact member n 272 lo hi
  obtain ⟨⟨m,c⟩,hin,eq⟩ := List.mem_map.mp h
  change m = n at eq
  subst m
  exact ⟨c,hin⟩

/-- Общее утверждение для любого кода, любой ведомости, любых фактов.
Существование, обе стороны проверки, одновременность чтения всех
названных граф и отдельная непустота каждой из областей. -/
theorem all_questions (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 272) :
    ∃ c : Card n, Sigma.mk n c ∈ register ∧ (∃ v, c.area v) ∧ DocumentLaw (select n) ∧
      ∀ v, (c.area v ↔ ∃ s, s ≠ [] ∧ accepts (select n v) s = true) ∧
        Printed (select n) c.width c.indices v ∧
        (∀ s t, accepts (select n v) s = true → accepts (select n v) t = true →
          (∀ r, r ∈ s ↔ r ∈ t) ∧ answer (select n v) s = answer (select n v) t) := by
  obtain ⟨c,h⟩ := covers_all n lo hi
  exact ⟨c,h,c.proof.2.2.1,c.proof.1,reliable c⟩

end Ledger.Layout
