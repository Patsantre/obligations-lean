import Audit.BookTraceLedger
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


open Identity Sales.Timed
variable {r : Profile} {I : Type}
variable (src : I → Origin.Source Party r)
local notation "DS" => Sales.Timed.revised (books (original src)) (correction src)
local notation "F" => Versions.family DS everywhere
local notation "U" => point (I := Copy src) (P := Party) (r := r)
local notation "Plans" => fun i => planOf (expanded DS i)

def readsCash (y : Portfolio.Answers Plans) (x : I → Cash → Nat) :=
  ∀ (v : Version (Copy src) Party) (k : Cash),
    (planOf (expanded DS v)).ledger (y v) k.key = some (x v.1.1 k)

def satisfiesCash (f : Question → Reply) (C : (I → Cash → Nat) → Prop) :=
  ∃ (y : Portfolio.Answers Plans) (x : I → Cash → Nat),
    explainsAll DS f y ∧ readsCash src y x ∧ C x ∧
    ∀ a, (F).admissible a → Witness F a y ∧
      ∀ i : Version (Copy src) Party, ∀ q : Paragraph,
        Sales.Timed.accepted (query (expanded DS i) (a.history i) q)
          (f (query (expanded DS i) (a.history i) q)) ∧
        ((∃ c, (F).gap a ⟨i,⟨(q,()),c⟩⟩) ↔
          Universal.hasGap (query (expanded DS i) (a.history i) q))

theorem cash_exact (f : Question → Reply) (C : (I → Cash → Nat) → Prop) :
    satisfiesCash src f C ↔ certifiedBy src f ∧ C (fun i => amounts (src i).book) := by
  constructor
  · rintro ⟨y,x,e,read,c,all⟩
    have eq : x = fun i => amounts (src i).book := by
      funext i k
      let v : Version (Copy src) Party := (unchanged src i,[])
      exact Option.some.inj ((read v k).symm.trans (every_version src y (all U ⟨rfl,rfl⟩).1 v k))
    exact ⟨⟨y,e,all⟩,eq ▸ c⟩
  rintro ⟨⟨y,e,all⟩,c⟩
  exact ⟨y,fun i => amounts (src i).book,e,every_version src y (all U ⟨rfl,rfl⟩).1,c,all⟩

def extractCash (form : Desk.Form Party Bank) : Option (Cash → Nat) :=
  match Desk.readForm form with
  | none => none
  | some docs =>
    match decode docs with
    | none => none
    | some p => (processing p).map (fun v k => atBalance p.p v.before v.after p.other 0 k.key)

theorem extract_exact {form : Desk.Form Party Bank} (t : File form r) :
    extractCash form = some (amounts t.start.book) := by
  have processed : processing t.packet = some t.data.result := (compute_exact ..).mpr t.data.input.1
  unfold extractCash
  rw [(Desk.read_exact _ _).mpr t.original]
  simp only [decode_strip,processed,Option.map]
  unfold amounts
  rw [t.matched.payments,t.matched.before,t.matched.after,t.other]

end OriginTrace
end Obligations.Audit.BookFill.Intake
