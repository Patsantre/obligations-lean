import Audit.OpenPartsConsistency
import Obligations.Setoff
import Audit.JointComposition

namespace Obligations.Audit.SetoffPostingConsistency
open Setoff Discharge Consistency
open Surety (Moment)

def volume (id : String) : List (Record String P) → Nat
  | [] => 0
  | r :: rs => (match r.ground,r.extent with
    | .setoff n,.part p => if n = id then p.hi-p.lo else 0
    | _,_ => 0) + volume id rs

private def sumMatches (id : String) (ms : List Match) :=
  (ms.filter (·.declaration == id)).foldl (fun n x => n+x.units) 0

private theorem filter_join (f : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter f = xs.filter f ++ ys.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.filter,h,ih]

private theorem list_contains {id : String} {xs : List String} (member : id ∈ xs) :
    xs.contains id = true := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    cases member with
    | head => simp [List.contains]
    | tail _ rest =>
      have hit := ih rest
      simp [List.contains,List.elem] at hit ⊢
      split <;> simp_all

theorem paired_volume (id : String) {base rows : List (Record String P)} {ms : List Match}
    (pairs : PairedRecords base rows ms) :
    volume id rows = volume id base + 2 * sumMatches id ms.reverse := by
  induction pairs with
  | initial => simp [sumMatches]
  | post _ m active passive key known _ ih =>
    obtain ⟨a,p⟩ := equalExtinction m
    by_cases h : m.declaration = id <;>
      simp [volume,sumMatches,List.reverse_cons,filter_join,List.foldl_append,h,a,p] at ih ⊢ <;> omega

private def priorRows [DecidableEq P] (b : Book String P) (ns : List (Notice P)) :=
  b.records.filter fun row => match row.ground with
    | .setoff id => !(ns.eraseDups.map (·.id)).contains id
    | _ => true

private theorem clean_volume (id : String) (ids : List String) (member : id ∈ ids)
    (rows : List (Record String P)) :
    volume id (rows.filter fun row => match row.ground with
      | .setoff n => !ids.contains n | _ => true) = 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases hg : r.ground <;> simp [List.filter,hg,volume,ih]
    case setoff n =>
      by_cases h : n = id
      · subst n
        simp [list_contains member,ih]
      · cases keep : ids.contains n <;> simp [keep,volume,hg,h,ih] <;> cases r.extent <;> simp [h]

theorem public_volume [DecidableEq P] (b : Book String P) (ns : List (Notice P)) (out : Result P)
    (pairs : out.PairedToSource b ns) (id : String) (member : id ∈ ns.eraseDups.map (·.id)) :
    volume id out.book.records = 2 * out.applied id := by
  change PairedRecords (priorRows b ns) out.book.records out.entries.reverse at pairs
  have v := paired_volume id pairs
  rw [List.reverse_reverse] at v
  have clean := clean_volume id _ member b.records
  change volume id (priorRows b ns) = 0 at clean
  simpa [clean,sumMatches,Result.applied] using v

private def otherGround (r : Record String P) : Bool :=
  match r.ground with | .setoff _ => false | _ => true

private theorem other_pairs {base rows : List (Record String P)} {ms : List Match}
    (pairs : PairedRecords base rows ms) : rows.filter otherGround = base.filter otherGround := by
  induction pairs with
  | initial => rfl
  | post _ _ _ _ _ _ _ ih => simpa [List.filter,otherGround] using ih

private theorem other_source (ids : List String) (rows : List (Record String P)) :
    ((rows.filter fun r => match r.ground with
      | .setoff id => !ids.contains id | _ => true).filter otherGround) = rows.filter otherGround := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases hg : r.ground <;> simp [List.filter,hg,otherGround,ih]
    case setoff id => cases h : ids.contains id <;> simp [h,List.filter,hg,otherGround,ih]

theorem other_records_preserved [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (out : Result P) (pairs : out.PairedToSource b ns) :
    out.book.records.filter otherGround = b.records.filter otherGround := by
  change PairedRecords (priorRows b ns) out.book.records out.entries.reverse at pairs
  exact (other_pairs pairs).trans (other_source _ _)

/-- Последующее чтение проведённой книги использует исходный график
обязанности и все её установленные прекращения на дату чтения. -/
theorem posted_history_preserves_facts [DecidableEq P] (b : Book String P)
    (ns : List (Notice P)) (postedAt cut seen : Moment) (r : Result P) (k : Target String P)
    (d : Duty String P) (history : Delay.Case String P)
    (post : evaluate b ns postedAt = .ok r)
    (duty : (b.throughDate postedAt).findDuty k = .ok d)
    (read : r.book.history k cut seen = .ok history) :
    (∀ e ∈ d.case.ends, (e.established.atTime seen).isSome → e ∈ history.ends) ∧
    history = {d.case with ends := history.ends,schedule := {d.case.schedule with completeThrough := cut}} := by
  have found : r.book.findDuty k = .ok d := by
    rw [evaluate_preserves_book _ _ _ _ post]
    exact duty
  exact r.book.history_preserves_facts k d cut seen history found read

private def legRow (m : Match) (k : Target String P) (id : String) (known : Moment)
    (part : Subsidiary.Portion) : Record String P :=
  ⟨k,id,m.effective,.part part,.decided true known,.setoff m.declaration⟩

private theorem matching_rows {base rows : List (Record String P)} {ms : List Match}
    (paired : PairedRecords base rows ms) (m : Match) (mem : m ∈ ms) :
    ∃ a p id known, m.passiveRef = (p.contract,p.duty) ∧
      legRow m a id known m.activePart ∈ rows ∧ legRow m p id known m.passivePart ∈ rows := by
  induction paired with
  | initial => cases mem
  | post _ q a p id known target ih =>
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨a,p,id,known,target,.head _,.tail _ (.head _)⟩
    · obtain ⟨aa,pp,code,stamp,ref,ha,hp⟩ := ih earlier
      exact ⟨aa,pp,code,stamp,ref,.tail _ (.tail _ ha),.tail _ (.tail _ hp)⟩

private theorem recorded_leg [DecidableEq P] (b : Book String P) (m : Match) (k : Target String P)
    (id : String) (known : Moment) (part : Subsidiary.Portion)
    (mem : legRow m k id known part ∈ b.records) (cut seen : Moment) (d : Duty String P)
    (history : Delay.Case String P) (reached : cut.before m.effective = false)
    (available : seen.before known = false) (found : b.findDuty k = .ok d)
    (read : b.history k cut seen = .ok history) :
    HasConfirmedEnd history seen d.case.schedule.ref id m.effective part .otherDischarge := by
  obtain ⟨q,range,applied⟩ := b.history_records_confirmed k d cut seen history found read _ mem rfl reached
  have eq : part = q := by
    change d.range (.part part) = .ok q at range
    simp only [Duty.range] at range
    split at range <;> simp_all
  subst q
  exact applied (by simp [legRow,Ground.applies,Delay.together,ClaimTransfer.Statutory.Evidence.atTime,available])

/-- Обе стороны каждого сопоставления публичного зачёта представлены в
историях соответствующих обязанностей на доступном срезе. -/
def MatchedHistories [DecidableEq P] (r : Result P) (m : Match) : Prop :=
    ∃ a p id known, m.passiveRef = (p.contract,p.duty) ∧
      legRow m a id known m.activePart ∈ r.book.records ∧ legRow m p id known m.passivePart ∈ r.book.records ∧
      ∀ (active : Bool) (cut seen : Moment) (d : Duty String P) (h : Delay.Case String P),
        cut.before m.effective = false → seen.before known = false →
        r.book.findDuty (if active then a else p) = .ok d →
        r.book.history (if active then a else p) cut seen = .ok h →
        HasConfirmedEnd h seen d.case.schedule.ref id m.effective
          (if active then m.activePart else m.passivePart) .otherDischarge

theorem paired_histories [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (r : Result P) (paired : r.PairedToSource b ns) (m : Match) (mem : m ∈ r.entries) :
    MatchedHistories r m := by
  have reverseMem (xs : List Match) (inside : m ∈ xs) : m ∈ xs.reverse := by
    induction xs with
    | nil => cases inside
    | cons x xs ih =>
      rw [List.reverse_cons]
      rcases List.mem_cons.mp inside with rfl | tail
      · exact List.mem_append_of_mem_right _ (.head _)
      · exact List.mem_append_of_mem_left _ (ih tail)
  obtain ⟨a,p,id,known,ref,ha,hp⟩ := matching_rows paired m (reverseMem _ mem)
  refine ⟨a,p,id,known,ref,ha,hp,?_⟩
  intro active cut seen d h reached available found read
  cases active
  · exact recorded_leg r.book m p id known _ hp cut seen d h reached available found read
  · exact recorded_leg r.book m a id known _ ha cut seen d h reached available found read

theorem matched_histories [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (posted : Moment) (r : Result P) (run : evaluate b ns posted = .ok r) (m : Match) (mem : m ∈ r.entries) :
    MatchedHistories r m :=
  paired_histories b ns r (evaluate_paired _ _ _ _ run) m mem

/-- Любая единица обеих проводок отсутствует в доступных частях
соответствующего долга при последующем успешном чтении этой книги. -/
def UnitsExcluded [DecidableEq P] (r : Result P) (m : Match) : Prop :=
    ∃ a p id known, m.passiveRef = (p.contract,p.duty) ∧
      legRow m a id known m.activePart ∈ r.book.records ∧ legRow m p id known m.passivePart ∈ r.book.records ∧
      ∀ (active : Bool) (cut seen : Moment) (d : Duty String P) (h : Delay.Case String P)
        (scope : Subsidiary.Portion) (out : List Subsidiary.Portion) (u : Nat),
        cut.before m.effective = false → seen.before known = false →
        r.book.findDuty (if active then a else p) = .ok d →
        r.book.history (if active then a else p) cut seen = .ok h →
        h.openParts scope cut seen = .ok out →
        (if active then m.activePart else m.passivePart).has u = true →
        (out.filter (·.has u)).length = 0

theorem paired_units_excluded [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (r : Result P) (paired : r.PairedToSource b ns) (m : Match) (mem : m ∈ r.entries) :
    UnitsExcluded r m := by
  obtain ⟨a,p,id,known,ref,ha,hp,legs⟩ := paired_histories b ns r paired m mem
  refine ⟨a,p,id,known,ref,ha,hp,?_⟩
  intro active cut seen d h scope out u reached available found read opened inside
  obtain ⟨e,member,identity,_,date,part,_,yes⟩ := legs active cut seen d h reached available found read
  have frame := (r.book.history_preserves_facts _ d cut seen h found read).2
  have identity' := congrArg (fun c : Delay.Case String P => c.schedule.ref) frame
  apply OpenPartsConsistency.confirmed_unit_excluded h scope cut seen .atEvent false out u opened e member
  · exact ⟨identity.trans identity'.symm,by simp [Delay.Side.reached,date,reached],yes⟩
  · simpa only [part] using inside

theorem matched_units_excluded [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (posted : Moment) (r : Result P) (run : evaluate b ns posted = .ok r) (m : Match) (mem : m ∈ r.entries) :
    UnitsExcluded r m :=
  paired_units_excluded b ns r (evaluate_paired _ _ _ _ run) m mem

inductive Rule where | entries | book

def model (P : Type) [DecidableEq P] :
    Model (Book String P × List (Notice P)) Unit Rule String Nat (Result P) where
  admissible a := ∃ r, evaluate a.history.1 a.history.2 a.knownThrough = .ok r
  possible a r := r.PairedToSource a.history.1 a.history.2 ∧
    r.book = {a.history.1.throughDate a.knownThrough with records := r.book.records} ∧
    r.book.records.filter otherGround = a.history.1.records.filter otherGround
  derives a rule id n := id ∈ a.history.2.eraseDups.map (·.id) ∧ ∃ r,
    evaluate a.history.1 a.history.2 a.knownThrough = .ok r ∧
    n = match rule with | .entries => 2 * r.applied id | .book => volume id r.book.records
  satisfies r id n := n = 2 * r.applied id
  gap _ _ := False

theorem posting_witness [DecidableEq P] (a : Assessment (Book String P × List (Notice P)) Unit)
    (ran : evaluate a.history.1 a.history.2 a.knownThrough = .ok r) :
    Composition.Witness (model P) a r := by
  have paired := evaluate_paired _ _ _ _ ran
  refine ⟨⟨paired,evaluate_preserves_book _ _ _ _ ran,other_records_preserved _ _ _ paired⟩,?_⟩
  intro rule id n ⟨member,q,run,amount⟩
  cases Except.ok.inj (run.symm.trans ran)
  cases rule with
  | entries => exact amount
  | book => exact amount.trans (public_volume _ _ _ paired id member)

theorem posting_realizable [DecidableEq P] : JointlyRealizable (model P) := by
  rintro a ⟨r,ran⟩
  exact ⟨r,posting_witness a ran⟩

end Obligations.Audit.SetoffPostingConsistency
