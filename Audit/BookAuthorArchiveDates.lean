import Audit.BookAuthorArchiveExact
namespace Obligations.Audit.BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion BookChronology Surety
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
abbrev Journal := Lawsuits String String

def dated (mode : Reading) (date : Bool) (delta : Int) (court : Nat)
    (q : Journal → Nat → Prop) :=
  if date then checked mode false false false false .liquidationFirst delta 200 9 300 700 majorSale accountMajor court q
  else checked mode true true true true .deathFirst delta 100 8 500 300 partialSale accountMinor court q

def record (date : Bool) := receive cappedOut 5 (if date then majorSale else partialSale)
def atDay (date : Bool) := if date then 9 else 8
def cap (date : Bool) := if date then 300 else 500

theorem dated_iff (mode : Reading) (date : Bool) (delta : Int) (court : Nat)
    (q : Journal → Nat → Prop) :
    dated mode date delta court q ↔
      (0 ≤ delta ∧ delta ≤ 30) ∧ court = fee mode ∧
        demands (record date) endDate (atDay date) (cap date) q := by
  cases date
  · exact exact105 mode true true true true .deathFirst delta 100 8 500 300 partialSale accountMinor
      minor resaleMinor registeredMinor rfl court q
  exact exact105 mode false false false false .liquidationFirst delta 200 9 300 700 majorSale accountMajor
    laterSale resaleMajor registeredMajor rfl court q

def primary := dated .author
def hypothesis := dated .hypotheticalOrder

theorem disjoint (date : Bool) (delta : Int) (court : Nat)
    (q : Journal → Nat → Prop) :
    ¬ (primary date delta court q ∧ hypothesis date delta court q) := by
  rintro ⟨a,b⟩
  have e : (0 : Nat) = 9 := ((dated_iff .author ..).mp a).2.1.symm.trans
    ((dated_iff .hypotheticalOrder ..).mp b).2.1
  contradiction

theorem earlier (delta : Int) (hb : 0 ≤ delta ∧ delta ≤ 30) (date : Bool) :
    (if date then scenario .author false false false false .liquidationFirst
      delta 200 9 300 700 majorSale accountMajor laterSale resaleMajor registeredMajor rfl hb
    else scenario .author true true true true .deathFirst
      delta 100 8 500 300 partialSale accountMinor minor resaleMinor registeredMinor rfl hb) =
    instanceAtDate delta hb date := by
  cases date <;> rfl

end Obligations.Audit.BookAuthorArchive
