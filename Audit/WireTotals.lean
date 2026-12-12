import Audit.WireClaims

namespace Obligations.Audit.WireTotals
open WireBook WireClaims PaymentAllocation DesignatedPayment EpisodeSource Consistency
open MeasuredSearch (Query)
open CourtAwardCandidates (Verdict)
open CourtInterestSettlement (AmountsDue)
open Repeated.AwardsLedger (view)

variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq P] [DecidableEq B]

def amount (d : Source K P) (q : Query) (n : Nat) : Option AmountsDue := do
  let r := q.request
  let f ← (d.claim.fileAt d.archive r.known).toOption
  let h := {d.hearing with assessment := {d.hearing.assessment with cut := r.cut, knownThrough := r.known}}
  (ResidualInterest.balances h (AwardArchive.atDate f r) (interest d r) n).toOption

def Statement (d : Source K P) (q : Query) (n : Nat) (v : AmountsDue) :=
  let r := q.request
  ∃ f snap rows price z, Qualified d r f (liability d r) ∧
    ResidualArchive.load d.hearing (tariff d r) f r = .ok (snap,rows) ∧
    ResidualInterest.Priced (view d.hearing snap) snap.ledger.file (interest d r) price ∧
    let m := EpisodeParagraphs.joint d r f snap rows price n z
    let a := (view d.hearing snap).assessment
    m.admissible a ∧ ∃ o, Composition.Witness m a o ∧ o.1.1.journal rows = v ∧
      SanctionDates.fits r.observed q.limits v

theorem exact_amount (d : Source K P) (q : Query) (n : Nat) (v : AmountsDue) :
    Statement d q n v ↔ EpisodeSearch.explains d q (some n) ∧ amount d q n = some v := by
  have result (f snap rows price z o)
      (valid : Qualified d q.request f (liability d q.request))
      (load : ResidualArchive.load d.hearing (tariff d q.request) f q.request = .ok (snap,rows))
      (w : Composition.Witness (EpisodeParagraphs.joint d q.request f snap rows price n z)
        (view d.hearing snap).assessment o) : amount d q n = some (o.1.1.journal rows) := by
    have link := ResidualArchive.loaded _ _ _ _ _ _ load
    have found := ((Composition.witness_iff ..).mp w).2.2.2.2.2.1
    unfold view at found
    rw [link.history,link.cut,link.known] at found
    simp only [amount,valid.file,Except.toOption,Option.bind_eq_bind,bind,Option.bind]
    rw [found]
  constructor
  · rintro ⟨f,snap,rows,price,z,valid,load,rated,adm,o,w,rfl,fit⟩
    exact ⟨⟨f,snap,rows,price,valid,load,rated,z,adm,o,w,fit⟩,result _ _ _ _ _ _ valid load w⟩
  · rintro ⟨⟨f,snap,rows,price,valid,load,rated,z,adm,o,w,fit⟩,read⟩
    have eq := Option.some.inj ((result _ _ _ _ _ _ valid load w).symm.trans read)
    exact ⟨f,snap,rows,price,z,valid,load,rated,adm,o,w,eq,eq ▸ fit⟩

/-- Остаток по двум договорам на конец дня. Запросы используют один момент
расчёта и один момент осведомлённости. -/
structure Report (qs : Side → List Query) where
  query : Side → Query
  requested : ∀ i, query i ∈ qs i
  cut : (query .first).request.cut = (query .second).request.cut
  known : (query .first).request.known = (query .second).request.known
  total : Nat

variable (b : Book s B L) (ds : Side → Source K P) {qs : Side → List Query}
  (r : Report qs) (x y : Nat)

def day := (r.query .first).request.cut.day

def check :=
  match amount (computed b .first (ds .first)) (r.query .first) x,
        amount (computed b .second (ds .second)) (r.query .second) y with
  | some l,some h =>
    decide ((closing b (day r) .first).total + (closing b (day r) .second).total +
      l.total + h.total = r.total)
  | _,_ => false

def matchesReport (book : Nat → Accounts s) :=
  ∃ l h, Statement (observed book .first (ds .first)) (r.query .first) x l ∧
    Statement (observed book .second (ds .second)) (r.query .second) y h ∧
    ((book (day r)).debt .first).total + ((book (day r)).debt .second).total +
      l.total + h.total = r.total

theorem check_iff (book : Nat → Accounts s) (w : Ledger b book)
    (left : fits ds qs book .first (some x)) (right : fits ds qs book .second (some y)) :
    check b ds r x y = true ↔ matchesReport ds r x y book := by
  have l := left.2 _ (r.requested .first)
  have h := right.2 _ (r.requested .second)
  simp only [same b book w] at l h
  simp only [matchesReport,exact_amount,l,h,true_and,exact_balance b _ book w,same b book w]
  cases a : amount (computed b .first (ds .first)) (r.query .first) x <;>
    cases c : amount (computed b .second (ds .second)) (r.query .second) y <;> simp [check,a,c,l,h]

variable (rs : List (Report qs))

def JointTotal :=
  compatible b ds ∧ ∃ book, Ledger b book ∧ fits ds qs book .first (some x) ∧
    fits ds qs book .second (some y) ∧ ∀ report ∈ rs, matchesReport ds report x y book

theorem exact_reports (l h : Table K) (ok : review b ds qs = .ok (l,h)) :
    (some x,Verdict.confirmed) ∈ l ∧ (some y,Verdict.confirmed) ∈ h ∧
      (rs.all fun report => check b ds report x y) = true ↔ JointTotal b ds x y rs := by
  rw [← and_assoc,review_iff _ _ _ _ _ ok,List.all_eq_true]
  constructor
  · rintro ⟨⟨a,book,w,left,right⟩,all⟩
    exact ⟨a,book,w,left,right,fun t m => (check_iff _ _ _ _ _ book w left right).mp (all t m)⟩
  · rintro ⟨a,book,w,left,right,all⟩
    exact ⟨⟨a,book,w,left,right⟩,fun t m => (check_iff _ _ _ _ _ book w left right).mpr (all t m)⟩

private def anyConfirmed (rows : Table K) (test : Nat → Bool) : Bool :=
  rows.any fun row => match row with
    | (some n,.confirmed) => test n
    | _ => false

private theorem any_iff (rows : Table K) (test : Nat → Bool) :
    anyConfirmed rows test = true ↔ ∃ n, (some n,Verdict.confirmed) ∈ rows ∧ test n = true := by
  rw [anyConfirmed,List.any_eq_true]
  constructor
  · rintro ⟨⟨opt,v⟩,m,h⟩
    cases opt <;> cases v <;> try contradiction
    exact ⟨_,m,h⟩
  · rintro ⟨n,m,h⟩
    exact ⟨_,m,h⟩

/-- Наличие подтверждённой числовой пары. Пробелы и нерешённые варианты
остаются в исходных таблицах проверки. -/
def search : Except (Error K) Bool :=
  (review b ds qs).map fun tables =>
    anyConfirmed tables.1 fun m => anyConfirmed tables.2 fun n =>
      rs.all fun report => check b ds report m n

theorem search_iff (result : Bool) (run : search b ds rs = .ok result) :
    result = true ↔ ∃ m n, JointTotal b ds m n rs := by
  cases ok : review b ds qs with
  | error err => simp [search,ok,Except.map] at run
  | ok pair =>
    obtain ⟨l,h⟩ := pair
    simp only [search,ok,Except.map,Except.ok.injEq] at run
    subst result
    simp only [any_iff,← exact_reports b ds _ _ rs l h ok]
    constructor
    · rintro ⟨m,ml,n,mh,all⟩
      exact ⟨m,n,ml,mh,all⟩
    · rintro ⟨m,n,ml,mh,all⟩
      exact ⟨m,ml,n,mh,all⟩

theorem amount_at (d : Source K P) (q t : Query) (n : Nat)
    (cut : q.request.cut = t.request.cut) (known : q.request.known = t.request.known) :
    amount d q n = amount d t n := by
  have terms : interest d q.request = interest d t.request := by
    simp only [interest,incident,known]
  simp only [amount,terms,AwardArchive.atDate,cut,known]

theorem incompatible (other : Report qs)
    (cut : (r.query .first).request.cut = (other.query .first).request.cut)
    (known : (r.query .first).request.known = (other.query .first).request.known)
    (diff : r.total ≠ other.total)
    (one : r ∈ rs) (two : other ∈ rs) : ¬ ∃ m n, JointTotal b ds m n rs := by
  rintro ⟨m,n,_,book,_,_,_,all⟩
  obtain ⟨l,h,a,c,total⟩ := all _ one
  obtain ⟨l',h',a',c',total'⟩ := all _ two
  unfold day at total total'
  rw [cut] at total
  have al := ((exact_amount ..).mp a).2
  have ah := ((exact_amount ..).mp c).2
  rw [amount_at _ _ _ _ cut known] at al
  rw [amount_at _ _ _ _ (r.cut.symm.trans (cut.trans other.cut))
    (r.known.symm.trans (known.trans other.known))] at ah
  have ll := Option.some.inj (al.symm.trans ((exact_amount ..).mp a').2)
  have hh := Option.some.inj (ah.symm.trans ((exact_amount ..).mp c').2)
  rw [ll,hh] at total
  exact diff (total.symm.trans total')

theorem total_identity (ok : JointTotal b ds x y rs) (mem : r ∈ rs) :
    ∃ l h, SanctionDates.fits (r.query .first).request.observed (r.query .first).limits l ∧
      SanctionDates.fits (r.query .second).request.observed (r.query .second).limits h ∧
      r.total + paid b (day r) .first b.rows + paid b (day r) .second b.rows =
        (b.opening.debt .first).total + (b.opening.debt .second).total + l.total + h.total := by
  obtain ⟨valid,book,w,_,_,all⟩ := ok
  obtain ⟨l,h,one,two,eq⟩ := all r mem
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,left⟩ := one
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,right⟩ := two
  have a := balance b .first _ valid.2.1 book w (day r)
  have c := balance b .second _ valid.2.2.1 book w (day r)
  refine ⟨l,h,left,right,?_⟩
  omega

end Obligations.Audit.WireTotals
