import Audit.SystematicLiability
open Obligations.Audit.SystematicLiability

example : reviewedRepair 25 = .error (.damages (.conflictingEntry "решение")) := rfl
