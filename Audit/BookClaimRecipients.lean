import Audit.BookClaimHolders
namespace Obligations.Audit.BookClaimRecipients
open BookClaimCession BookClaimHolders BookClaimJournal BookClaimDivision BookClaimPortions
open BookPointLinks (Receipt)
open BookUnified (ledger105)
open PaymentAllocation (Amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Payee := Surety.Moment → String
def send (f : Payee) (r : Receipt) := {r with recipient := f r.whenPaid}
def route (f : Payee) (r : Row) := {r with money := send f r.money}
def address2 (d : Case) (buyer : String) (m : Letter) (t : Surety.Moment) :=
  match m.state (second d buyer) t with
  | .ok .absent => some ledger105.beneficiary
  | .ok .effective => some buyer
  | _ => none

variable (d : Case) (buyer : String) (n m : Letter) (f : Payee)
def aligned (rows : List Row) :=
  ∀ r ∈ rows, address buyer n r.money.whenPaid = some (f r.money.whenPaid) ∧
    address2 d buyer m r.money.whenPaid = some (f r.money.whenPaid)

theorem exists_iff (rows : List Row) :
    (∃ g, aligned d buyer n m g rows) ↔
    ∀ r ∈ rows, ∃ p, address buyer n r.money.whenPaid = some p ∧
      address2 d buyer m r.money.whenPaid = some p := by
  constructor
  · rintro ⟨g,h⟩ r u
    exact ⟨_,h r u⟩
  intro h
  refine ⟨fun t => (address buyer n t).getD ledger105.beneficiary,?_⟩
  intro r u
  obtain ⟨p,a,b⟩ := h r u
  simp [a,b]

theorem same (rows : List Row) (g : Payee) (h : aligned d buyer n m f rows)
    (u : aligned d buyer n m g rows) : rows.map (route f) = rows.map (route g) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have eq := Option.some.inj ((h r (List.mem_cons_self ..)).1.symm.trans
      (u r (List.mem_cons_self ..)).1)
    have tail := ih (fun t v => h t (List.mem_cons_of_mem _ v))
      (fun t v => u t (List.mem_cons_of_mem _ v))
    simp only [List.map,tail]
    simp [route,send,eq]

theorem unchanged (b : Amounts) (rows : List Row) :
    run b (rows.map (route f)) = run b rows := by
  induction rows generalizing b with
  | nil => rfl
  | cons r rs ih =>
    have eq : step b (route f r) = step b r := by
      unfold step
      cases e : BookImpute.choose r.facts <;> simp [route,send,e]
      rename_i k
      cases k.credit b r.money.amount <;> rfl
    simp only [List.map,run,eq,ih]

theorem receipts (rows : List Row) (ls : List Line) :
    portions (rows.map (route f)) ls = (portions rows ls).map (send f) := by
  induction rows generalizing ls with
  | nil => cases ls <;> rfl
  | cons r rs ih =>
    cases ls with
    | nil => rfl
    | cons x xs =>
      simp only [List.map,portions,ih]
      rfl

theorem obey (rows : List Row) (ls : List Line) (h : aligned d buyer n m f rows) :
    instructed buyer n (portions (rows.map (route f)) ls) := by
  induction rows generalizing ls with
  | nil => cases ls <;> simp [instructed,portions]
  | cons r rs ih =>
    cases ls with
    | nil => simp [instructed,portions]
    | cons x xs =>
      intro p u
      rcases List.mem_cons.mp u with eq|mem
      · subst p
        exact (h r (List.mem_cons_self ..)).1
      exact ih xs (fun q v => h q (List.mem_cons_of_mem _ v)) p mem

end Obligations.Audit.BookClaimRecipients
