import Audit.BookOrderMixedStageModel
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {C V E : Type} (cs : List C) (view : Setoff.Result P → C → Except E V)
variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "T" => responds b ns seen
local notation "Z" => Certified b ns seen

def live := ∃ r, F r ∧ ∃ y, T r y
def failed := ∃ r, F r ∧ ∃ e, T r (.error e)
def unreadable := ∃ r, F r ∧ ∃ out, Z r out ∧ ∃ c ∈ cs, ∃ e, view out c = .error e
def conflict :=
  ∃ r u, F r ∧ F u ∧ ∃ x y, Z r x ∧ Z u y ∧
    ∃ c ∈ cs, ∃ v w, view x c = .ok v ∧ view y c = .ok w ∧ v ≠ w

local notation "Live" => live b ns seen ds policy vs edge rules
local notation "Fail" => failed b ns seen ds policy vs edge rules
local notation "Bad" => unreadable cs view b ns seen ds policy vs edge rules
local notation "Diff" => conflict cs view b ns seen ds policy vs edge rules

theorem criterion :
    JointlyRealizable (model cs view b ns seen ds policy vs edge rules) ↔
      Live ∧ ¬ Fail ∧ ¬ Bad ∧ ¬ Diff := by
  rw [joint_exact]
  constructor
  · rintro ⟨r,fit,out,cert,all⟩
    refine ⟨⟨r,fit,_,(certified ..).mpr cert⟩,?_,?_,?_⟩
    · rintro ⟨u,h,e,err⟩
      obtain ⟨_,eq,_⟩ := all u h _ err
      contradiction
    · rintro ⟨u,h,z,k,c,m,e,err⟩
      obtain ⟨_,eq,same⟩ := all u h _ ((certified ..).mpr k)
      cases eq
      obtain ⟨_,_,other⟩ := same c m
      rw [err] at other
      contradiction
    rintro ⟨u,v,h,k,x,y,one,two,c,m,p,q,a,b,ne⟩
    obtain ⟨_,ex,left⟩ := all u h _ ((certified ..).mpr one)
    obtain ⟨_,ey,right⟩ := all v k _ ((certified ..).mpr two)
    cases ex; cases ey
    obtain ⟨_,eq1,ox⟩ := left c m
    obtain ⟨_,eq2,oy⟩ := right c m
    exact ne (Except.ok.inj (a.symm.trans (ox.trans
      ((eq1.symm.trans eq2).trans (oy.symm.trans b)))))
  rintro ⟨⟨r,h,y,resp⟩,no,good,same⟩
  have read (u) (fit : F u) (x) (cert : Z u x) (c) (m : c ∈ cs) : ∃ v, view x c = .ok v := by
    cases e : view x c with
    | ok v => exact ⟨v,rfl⟩
    | error err => exact (good ⟨u,fit,x,cert,c,m,err,e⟩).elim
  cases y with
  | error e => exact (no ⟨r,h,e,resp⟩).elim
  | ok x =>
    have cert := (certified ..).mp resp
    refine ⟨r,h,x,cert,?_⟩
    rintro u fit (e|z) reply
    · exact (no ⟨u,fit,e,reply⟩).elim
    have second := (certified ..).mp reply
    refine ⟨z,rfl,?_⟩
    intro c m
    obtain ⟨p,a⟩ := read r h x cert c m
    obtain ⟨q,b⟩ := read u fit z second c m
    have eq : p = q := Classical.byContradiction fun ne =>
      same ⟨r,u,h,fit,x,z,cert,second,c,m,p,q,a,b,ne⟩
    exact ⟨p,a,eq.symm ▸ b⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
