import Obligations.ClaimTransfer

/-! Сарбаш, гл. 4, § 3, с. 215–219. Объём определяем на момент перехода
после всех предшествующих исполнений. Единица — рубль, копейка, штука и т. п.
по исходному требованию. -/
namespace Obligations.ClaimTransfer

/-- По существующему денежному обязательству может перейти и ещё не
причитающаяся к платежу часть. Срок исполнения остаётся в исходном графике. -/
def Claim.ofPosition (p : Security.Position Key Party) (unit : Item) : Claim Key Party Item :=
  ⟨p.id,p.debtor,p.creditor,unit,p.balance,true,.ordinary⟩

inductive Portion where
  | whole | amount (units : Nat) | fraction (numerator denominator : Nat)
  deriving DecidableEq

def Portion.resolve (p : Portion) (balance : Nat) : Except Issue Nat := do
  match p with
  | .whole => return balance
  | .amount n => return min n balance
  | .fraction n d =>
    if d = 0 || n > d then throw .invalidScope
    if (balance*n)%d != 0 then throw .fractionalUnit
    return (balance*n)/d

inductive PartialRule where | ordinary | permits | prohibits deriving DecidableEq

structure Scope where
  principal : Portion := .whole
  statute : PartialRule := .ordinary
  /-- Установленное соглашением отступление от п. 3 ст. 384. При prohibits
  стороны самой уступки обусловили переход сохранением единства требования.
  При permits согласована допустимая для должника раздельная передача. -/
  nonmoneyAgreement : PartialRule := .ordinary
  /-- Ограничение именно частичной уступки в исходном договоре. Последствия
  нарушения оцениваются с учётом знания цессионария, согласия и исхода иска. -/
  partialAssignmentRestricted : Bool := false
  divisible : Option Bool := none
  significantlyHarder : Option Bool := none
  /-- При существенном обременении без согласия должник вправе исполнить
  цеденту (п. 15 Пленума № 54). Результат спора между кредиторами о праве
  может требовать самостоятельного установления. -/
  burdenTitle : BurdenTitle := .unresolved
  deriving DecidableEq

structure Division where
  assigned : Nat
  mayPerformToOld : Bool := false
  deriving DecidableEq

/-- Дополнительная нагрузка именно из-за нового места или условий
исполнения. Она возможна и при переходе всего требования. -/
def Division.forDestination (d : Division) (change : DestinationChange) (monetary consented : Bool) :
    Except Issue Division := do
  if d.assigned = 0 || monetary || consented then return d
  match change with
  | .ordinary => return d
  | .disputed => throw .burdenEvidence
  | .substantial .passed => return {d with mayPerformToOld := true}
  | .substantial .stayed => return ⟨0,true⟩
  | .substantial .unresolved => throw .burdensomeTitle

def Scope.divide (s : Scope) (balance : Nat) (monetary consented : Bool) : Except Issue Division := do
  let n ← s.principal.resolve balance
  if n = 0 || n = balance then return ⟨n,false⟩
  match s.statute with
  | .prohibits => return ⟨0,false⟩
  | .permits => return ⟨n,false⟩
  | .ordinary => pure ()
  if monetary then return ⟨n,false⟩
  match s.nonmoneyAgreement with
  | .prohibits => return ⟨0,false⟩
  | .permits => return ⟨n,false⟩
  | .ordinary => pure ()
  let some divisible := s.divisible | throw .divisibilityEvidence
  if !divisible then return ⟨0,false⟩
  if consented then return ⟨n,false⟩
  let some burdensome := s.significantlyHarder | throw .burdenEvidence
  if !burdensome then return ⟨n,false⟩
  match s.burdenTitle with
  | .unresolved => throw .burdensomeTitle
  | .stayed => return ⟨0,true⟩
  | .passed => return ⟨n,true⟩

end Obligations.ClaimTransfer
