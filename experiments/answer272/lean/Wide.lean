import Assignment
import InterestCases
import Closing
import Reimbursement
import Deposit

namespace Ledger
set_option autoImplicit false

/-- Расширенные входы не меняют смысла прежних. В сокращённом виде
три дополнительных свидетельства о делимости отсутствуют. -/
def portionFile (a b c d e f g h : Nat) : Gate :=
  if a > 1 || b > 1 || c > 100 || d > 1 || e > 1 ||
     f > 2 || g > 2 || h > 2 then halt .outside
  else portions a b c d e f g h askP168

/-- Сохранена полная область двух прежних форм wholeAnswer.
До дня 5 размер возврата дня 5 не считается совершённым. -/
def expanded144 : Guard
  | [1,c,0,42,0,0,p,s] =>
    if c ≤ 42 && (s == 4 || s == 5)
    then judgeP144 ⟨c,0,42,0,0⟩ [p,s]
    else halt .outside
  | v => P144 v

def expanded159 : Guard
  | [1,c,0,5,0,0,e,p] =>
    if !between 3 c 5 || (e != 5 && e != 6) then halt .outside
    else if c == 5 && p + put (e == 5) 8 > 10 then halt .posting
    else judgeP159 ⟨c,0,5,0,0⟩ [e,p]
  | v => P159 v

def expanded168 : Guard
  | [1,5,0,k,0,0,a,b,c,d,e] =>
    if k < 5 then halt .time else portionFile a b c d e 0 0 0
  | [1,5,0,k,0,0,a,b,c,d,e,f,g,h] =>
    if k < 5 then halt .time else portionFile a b c d e f g h
  | v => P168 v

def expanded219 : Guard
  | [1,4,0,4,0,0,a,b,d,p] =>
    if a > 1 || b > 2 then halt .outside
    else judgeP219 ⟨4,0,4,0,0⟩ [a,b,d,p]
  | v => P219 v

def expanded259 : Guard
  | [1,c,0,k,0,m,b,o,d] =>
    if m > 2 then halt .outside
    else transferBook ⟨c,0,k,0,m⟩ b o d 10 20 askP259
  | [1,c,0,k,0,m,b,o,d,n,a] =>
    if m > 2 then halt .outside
    else transferBook ⟨c,0,k,0,m⟩ b o d n a askP259
  | v => P259 v

def expanded260 : Guard
  | [1,c,0,k,0,0,a,b,d] =>
    if a > 1 || b > 1 || d > 2 then halt .outside
    else consolidation ⟨c,0,k,0,0⟩ a b d askP260
  | v => P260 v
end Ledger
