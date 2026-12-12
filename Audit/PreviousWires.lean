import Audit.CollectionWires

namespace Obligations.Audit.PreviousWires
open CollectionDocuments CollectionWires WireConsistency MultipleSureties Consistency

/-- Предыдущие поступления по одному старому долгу. Каждый пакет представляет
один банковский день до подписания. Внутридневное время задано документами. -/
structure Past (I : Type) where
  stamp : Surety.Moment
  item : Receipt I

inductive Error where
  | bank (why : CollectionWires.Problem)
  | wrongDebt
  | chronology
  | notPosted
  | wrongSurety
  | scheduleMismatch
  | journalMismatch
  | overLimit

variable {I P : Type} [DecidableEq I] [DecidableEq P]
abbrev Key (P : Type) := Discharge.Target String P

def visible (reg : Register I P) (b : Batch I P) (reading : Reading) (x : Receipt I) :=
  match inspect reg b reading x with
  | .ok (some _) => true
  | _ => false

def archive (reg : Register I P) (reading : Reading) (k : Key P) (stop : Nat) :
    Nat → List (Batch I P) → Except Error (List (Past I))
  | _,[] => .ok []
  | start,b :: bs =>
    if b.target ≠ k then .error .wrongDebt
    else if b.date.day < start ∨ stop ≤ b.date.day then .error .chronology
    else match clear reg b reading with
    | .error e => .error (.bank e)
    | .ok xs =>
      if b.receipts.all (visible reg b reading) then
        (archive reg reading k stop (b.date.day+1) bs).map (fun tail =>
          xs.map (Past.mk b.date) ++ tail)
      else .error .notPosted

def Matches (reg : Register I P) (reading : Reading) (k : Key P) (p : Past I) :=
  ∃ op, reg.entry p.item.ref = some op ∧ op.target = k ∧
    legalDay op.wire reading = some (some p.stamp.day) ∧ p.item = ticket op p.item.ref

private theorem join (x : α) (l r : List α) : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

private theorem filterJoin (f : α → Bool) (l r : List α) :
    (l ++ r).filter f = l.filter f ++ r.filter f := by
  induction l with
  | nil => rfl
  | cons y ys ih => cases h : f y <;> simp [List.filter,h,ih]

private theorem filterDay (id : String) (t : Surety.Moment) (xs : List (Receipt I)) :
    ((xs.map (Past.mk t)).filter (fun p => p.item.ref == id)).length =
      (xs.filter (fun x => x.ref == id)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : x.ref == id <;> simp [List.filter,h,ih]

theorem same_day (reg : Register I P) (reading : Reading) (k : Key P) (p q : Past I)
    (l : Matches reg reading k p) (r : Matches reg reading k q) (eq : p.item.ref = q.item.ref) :
    p.stamp.day = q.stamp.day := by
  obtain ⟨op,a,_,date,_⟩ := l
  obtain ⟨op',b,_,date',_⟩ := r
  rw [eq] at a
  cases Option.some.inj (a.symm.trans b)
  exact Option.some.inj (Option.some.inj (date.symm.trans date'))

theorem archive_sound (reg : Register I P) (reading : Reading) (k : Key P) (stop start : Nat)
    (bs : List (Batch I P)) (ps) (run : archive reg reading k stop start bs = .ok ps) :
    (∀ p ∈ ps, start ≤ p.stamp.day ∧ p.stamp.day < stop ∧ Matches reg reading k p) ∧
    (∀ id, (ps.filter (fun p => p.item.ref == id)).length ≤ 1) ∧
    ∀ b ∈ bs, ∀ x ∈ b.receipts, ∃ p ∈ ps, p.stamp = b.date ∧ Posted reg b reading x p.item := by
  induction bs generalizing start ps with
  | nil => cases run; simp
  | cons b bs ih =>
    rw [archive] at run
    split at run
    · contradiction
    · rename_i same
      have target : b.target = k := Classical.byContradiction same
      split at run
      · contradiction
      · rename_i window
        split at run
        · contradiction
        · rename_i xs checked
          split at run
          · rename_i all
            cases rest : archive reg reading k stop (b.date.day+1) bs with
            | error e => simp [rest,Except.map] at run
            | ok tail =>
              simp [rest,Except.map] at run
              subst ps
              obtain ⟨later,once,covers⟩ := ih _ _ rest
              obtain ⟨_,_,docs,unique,_⟩ := cleared _ _ _ _ checked
              have here (p) (m : p ∈ xs.map (Past.mk b.date)) :
                  p.stamp = b.date ∧ Matches reg reading k p := by
                obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
                obtain ⟨_,_,id,op,_,entry,key,_,_,date,rfl⟩ := (docs x).mp hx
                exact ⟨rfl,op,entry,key.trans target,date,rfl⟩
              refine ⟨?_,?_,?_⟩
              · intro p mem
                rcases (join ..).mp mem with first | next
                · obtain ⟨eq,ok⟩ := here _ first
                  rw [eq]
                  exact ⟨by omega,by omega,ok⟩
                · obtain ⟨lo,hi,ok⟩ := later _ next
                  exact ⟨by omega,hi,ok⟩
              · intro id
                rw [filterJoin,List.length_append,filterDay]
                have u := unique id
                have v := once id
                cases a : xs.filter (fun x => x.ref == id) with
                | nil => simpa
                | cons x more =>
                  cases z : tail.filter (fun p => p.item.ref == id) with
                  | nil => rw [a] at u; simpa using u
                  | cons y others =>
                    obtain ⟨mx,ex⟩ := List.mem_filter.mp (show x ∈ xs.filter (fun x => x.ref == id) by
                      rw [a]; exact .head _)
                    obtain ⟨my,ey⟩ := List.mem_filter.mp (show y ∈ tail.filter (fun p => p.item.ref == id) by
                      rw [z]; exact .head _)
                    have old := (here _ (List.mem_map_of_mem (Past.mk b.date) mx)).2
                    obtain ⟨laterDay,_,newer⟩ := later _ my
                    have eq : b.date.day = y.stamp.day :=
                      same_day _ _ _ _ _ old newer ((eq_of_beq ex).trans (eq_of_beq ey).symm)
                    omega
              · intro c mem x hx
                rcases List.mem_cons.mp mem with rfl | m
                · have yes := List.all_eq_true.mp all x hx
                  unfold visible at yes
                  split at yes
                  · rename_i z hz
                    have hit := (inspect_iff ..).mp hz
                    exact ⟨⟨_,z⟩,(join ..).mpr (.inl (List.mem_map_of_mem _ ((docs z).mpr ⟨x,hx,hit⟩))),rfl,hit⟩
                  · contradiction
                · obtain ⟨p,hp,e,doc⟩ := covers c m x hx
                  exact ⟨p,(join ..).mpr (.inr hp),e,doc⟩
          · contradiction

def event (p : Past I) : Delay.Entry := ⟨p.stamp,p.item.amount⟩

def receipt (f : NovationSurety.File I P) (k : Key P) (p : Past I) : Surety.Receipt String :=
  ⟨k.duty,p.stamp.day,.principal,p.item.amount,
    if p.item.debtor then none else some (f.prior p.item.payer).id⟩

private def fields (r : Surety.Receipt String) := (r.debt,r.day,r.part,r.amount,r.under)

private theorem rows_eq (l r : List (Surety.Receipt String)) :
    l.map fields = r.map fields ↔ l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons x xs ih =>
    cases r with
    | nil => simp
    | cons y ys => cases x; cases y; simp [fields,ih]

def outlay (ps : List (Past I)) (i : I) := total
  (fun p => if p.item.debtor then 0 else if p.item.payer = i then p.item.amount else 0) ps

def covers (f : NovationSurety.File I P) (k : Key P) (p : Past I) : Bool :=
  let t := f.prior p.item.payer
  p.item.debtor || (t.selects k.duty k.debtor k.creditor && t.covers .principal &&
    decide (t.effectiveFrom ≤ p.stamp.day) && t.activeOn p.stamp.day &&
    match t.check with | .ok _ => true | .error _ => false)

def fits (f : NovationSurety.File I P) (ps : List (Past I)) (p : Past I) : Bool :=
  match (f.prior p.item.payer).totalPaymentLimit with
  | none => true
  | some cap => decide (outlay ps p.item.payer ≤ cap)

def verify (f : NovationSurety.File I P) (k : Key P) (ps : List (Past I)) : Except Error Unit :=
  if f.deed.originals.any (fun old => old.target == k) then
    match f.base.findDuty k with
    | .error _ => .error .wrongDebt
    | .ok d =>
      if d.case.schedule.paid = ps.map event then
        if f.receipts.map fields = (ps.map (receipt f k)).map fields then
          if ps.all (covers f k) then
            if ps.all (fits f ps) then .ok () else .error .overLimit
          else .error .wrongSurety
        else .error .journalMismatch
      else .error .scheduleMismatch
  else .error .wrongDebt

def Reconciled (f : NovationSurety.File I P) (k : Key P) (ps : List (Past I)) :=
  (∃ o ∈ f.deed.originals, o.target = k) ∧
  (∃ d, f.base.findDuty k = .ok d ∧ d.case.schedule.paid = ps.map event) ∧
  f.receipts = ps.map (receipt f k) ∧ (∀ p ∈ ps, covers f k p = true) ∧
  ∀ i cap, (f.prior i).totalPaymentLimit = some cap → outlay ps i ≤ cap

private theorem fits_iff (f : NovationSurety.File I P) (ps : List (Past I)) :
    ps.all (fits f ps) = true ↔
      ∀ i cap, (f.prior i).totalPaymentLimit = some cap → outlay ps i ≤ cap := by
  rw [List.all_eq_true]
  constructor
  · intro all i cap hit
    by_cases found : ∃ p ∈ ps, p.item.payer = i
    · obtain ⟨p,mem,rfl⟩ := found
      simpa [fits,hit] using all p mem
    · have zero (xs : List (Past I)) (sub : ∀ p ∈ xs, p ∈ ps) : outlay xs i = 0 := by
        induction xs with
        | nil => rfl
        | cons p xs ih =>
          have diff : p.item.payer ≠ i := fun e => found ⟨p,sub p (.head _),e⟩
          have rest := ih (fun q h => sub q (.tail _ h))
          simp [outlay,total,diff] at rest ⊢
          exact rest
      rw [zero ps (fun _ m => m)]
      exact Nat.zero_le _
  · intro all p _
    unfold fits
    split
    · rfl
    · rename_i cap h
      exact decide_eq_true (all _ _ h)

theorem verify_iff (f : NovationSurety.File I P) (k : Key P) (ps : List (Past I)) :
    verify f k ps = .ok () ↔ Reconciled f k ps := by
  have old : (f.deed.originals.any (fun old => old.target == k)) = true ↔
      ∃ o ∈ f.deed.originals, o.target = k := by simp [List.any_eq_true]
  have branch (p : Prop) [Decidable p] (x : Except Error Unit) (e : Error) :
      (if p then x else .error e) = .ok () ↔ p ∧ x = .ok () := by split <;> simp_all
  cases h : f.base.findDuty k with
  | error e => simp [verify,h,Reconciled]
  | ok d =>
    simp only [verify,h,Reconciled,branch,rows_eq,old,fits_iff,List.all_eq_true]
    simp [← fits_iff]

theorem used (f : NovationSurety.File I P) (ids : Identified f) (k : Key P)
    (ps : List (Past I)) (ok : Reconciled f k ps) (day : Nat)
    (seen : ∀ p ∈ ps, p.stamp.day ≤ day) (i : I) :
    Surety.received f.receipts day (fun r => r.under = some (f.prior i).id) = outlay ps i := by
  let step := fun (n : Nat) (r : Surety.Receipt String) =>
    if r.day ≤ day && decide (r.under = some (f.prior i).id) then n + r.amount else n
  have fold (xs : List (Past I)) (sub : ∀ p ∈ xs, p.stamp.day ≤ day) (n : Nat) :
      (xs.map (receipt f k)).foldl step n = n + outlay xs i := by
    induction xs generalizing n with
    | nil => simp [outlay,total]
    | cons p xs ih =>
      have date := sub p (.head _)
      have same : (f.prior p.item.payer).id = (f.prior i).id ↔ p.item.payer = i :=
        ⟨ids _ _,fun h => by rw [h]⟩
      rw [List.map_cons,List.foldl_cons,ih (fun q m => sub q (.tail _ m))]
      cases e : p.item.debtor <;> simp [step,receipt,e,date,same,outlay,total,Nat.add_assoc] <;>
        split <;> simp_all [Nat.add_assoc]
  rw [ok.2.2.1]
  exact (fold ps seen 0).trans (Nat.zero_add _)

/-- Аудит по исходной книге. Уже внесённые строки не перезаписываются.
Расхождение хотя бы с одним из журналов останавливает расчёт. -/
def review (reg : Register I P) (f : NovationSurety.File I P) (k : Key P)
    (bs : List (Batch I P)) (t : Surety.Moment) (b : Batch I P)
    (sale : Option (NovationCollections.Sale P)) (reading : Reading) (other : Nat → Bool → Nat) :
    Except Error (List (Past I) × CollectionTransfers.History I P) :=
  if t.day < f.deed.signed.day then .error .chronology
  else match archive reg reading k f.deed.signed.day 0 bs with
  | .error e => .error e
  | .ok ps =>
    match verify f k ps with
    | .error e => .error e
    | .ok () =>
      match load reg f t b sale reading other with
      | .error e => .error (.bank e)
      | .ok h => .ok (ps,h)

variable (reg : Register I P) (f : NovationSurety.File I P) (k : Key P)
  (bs : List (Batch I P)) (t : Surety.Moment) (b : Batch I P)
  (sale : Option (NovationCollections.Sale P)) (reading : Reading) (other : Nat → Bool → Nat)
  (ps : List (Past I)) (h : CollectionTransfers.History I P)

theorem review_exact :
    review reg f k bs t b sale reading other = .ok (ps,h) ↔
      f.deed.signed.day ≤ t.day ∧ archive reg reading k f.deed.signed.day 0 bs = .ok ps ∧
      Reconciled f k ps ∧ load reg f t b sale reading other = .ok h := by
  constructor
  · intro run
    unfold review at run
    split at run
    · contradiction
    · rename_i time
      split at run
      · contradiction
      · rename_i xs before
        split at run
        · contradiction
        · rename_i checked
          split at run
          · contradiction
          · rename_i result after
            cases Except.ok.inj run
            exact ⟨by omega,before,(verify_iff ..).mp checked,after⟩
  · rintro ⟨time,before,ok,after⟩
    simp [review,Nat.not_lt_of_ge time,before,(verify_iff ..).mpr ok,after]

theorem loaded_file (ids : Identified f) (ran : load reg f t b sale reading other = .ok h) :
    b.date = t ∧ h.caseFile.file.toFile = f := by
  unfold load at ran
  split at ran
  · contradiction
  · split at ran
    · contradiction
    · rename_i result checked
      cases Except.ok.inj ran
      have valid := (prepared_iff f ids t _ sale result .originalFirst).mp checked
      exact ⟨valid.2.1,valid.2.2.2.1⟩

theorem separate (ids : Identified f)
    (run : review reg f k bs t b sale reading other = .ok (ps,h))
    (ys) (now : clear reg b reading = .ok ys) (x) (old : x ∈ ps) (y) (here : y ∈ ys) :
    x.item.ref ≠ y.ref := by
  obtain ⟨cut,prior,_,ran⟩ := (review_exact ..).mp run
  have stamp := (loaded_file _ _ _ _ _ _ _ _ ids ran).1
  obtain ⟨_,lt,op,key,_,date,_⟩ := (archive_sound _ _ _ _ _ _ _ prior).1 x old
  obtain ⟨_,_,id,q,_,entry,_,_,_,day,rfl⟩ := ((cleared _ _ _ _ now).2.2.1 y).mp here
  intro same
  change x.item.ref = id at same
  rw [same] at key
  cases Option.some.inj (key.symm.trans entry)
  have e := Option.some.inj (Option.some.inj (date.symm.trans day))
  rw [stamp] at e
  omega

theorem combined_limit (ids : Identified f)
    (run : review reg f k bs t b sale reading other = .ok (ps,h))
    (priority : Surety.Priority) (o)
    (w : Composition.Witness (CollectionTransfers.model I P) ⟨h,t,t,priority⟩ o)
    (i : I) (cap : Nat) (limited : (f.prior i).totalPaymentLimit = some cap) :
    outlay ps i + paid o.caseResult.rows i ≤ cap := by
  obtain ⟨cut,prior,ok,ran⟩ := (review_exact ..).mp run
  have orig := (loaded_file _ _ _ _ _ _ _ _ ids ran).2
  have archiveOK := (archive_sound _ _ _ _ _ _ _ prior).1
  have prev := used f ids k ps ok t.day (fun p m => Nat.le_trans
    (Nat.le_of_lt (archiveOK p m).2.1) cut) i
  have actual := CollectionTransfers.prior _ _ w
  have bound : paid o.caseResult.rows i ≤ cap -
      Surety.received h.caseFile.file.receipts t.day
        (fun e => e.under = some (h.caseFile.file.prior i).id) := by
    apply NovationCollections.old_limit _ _ actual
    change (h.caseFile.file.toFile.prior i).totalPaymentLimit = some cap
    rw [orig]; exact limited
  rw [orig,prev] at bound
  have old := ok.2.2.2.2 i cap limited
  omega

theorem origin (run : archive reg reading k f.deed.signed.day 0 bs = .ok ps)
    (p : Past I) (mem : p ∈ ps) :
    ∃ c ∈ bs, ∃ x ∈ c.receipts, p.stamp = c.date ∧ Posted reg c reading x p.item := by
  generalize zero : 0 = start at run
  clear zero
  induction bs generalizing ps start with
  | nil => cases run; cases mem
  | cons c cs ih =>
    rw [archive] at run
    split at run
    · contradiction
    split at run
    · contradiction
    split at run
    · contradiction
    rename_i xs checked
    split at run
    · cases rest : archive reg reading k f.deed.signed.day (c.date.day+1) cs with
      | error e => simp [rest,Except.map] at run
      | ok tail =>
        simp [rest,Except.map] at run
        subst ps
        rcases (join ..).mp mem with front | back
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp front
          obtain ⟨x,hx,doc⟩ := ((cleared _ _ _ _ checked).2.2.1 y).mp hy
          exact ⟨c,.head _,x,hx,rfl,doc⟩
        · obtain ⟨b,hb,hx⟩ := ih _ back _ rest
          exact ⟨b,.tail _ hb,hx⟩
    · contradiction

theorem reviewed_joint (ids : Identified f)
    (run : review reg f k bs t b sale reading other = .ok (ps,h)) (priority : Surety.Priority) :
    let a : Assessment (CollectionTransfers.History I P) Surety.Priority := ⟨h,t,t,priority⟩
    let apps := CollectionTransfers.applications I P
    ∃ ys o, clear reg b reading = .ok ys ∧
      Composition.Witness (Family.model apps.atParagraph CollectionTransfers.domain
        CollectionTransfers.possible) a o ∧
      (∀ id, (ps.filter (fun p => p.item.ref == id)).length +
        (ys.filter (fun r => r.ref == id)).length ≤ 1) ∧
      (∀ i cap, (f.prior i).totalPaymentLimit = some cap →
        outlay ps i + paid o.caseResult.rows i ≤ cap) ∧
      total Row.fromDebtor o.caseResult.rows + total Row.credit o.caseResult.rows +
        left o.caseResult.before.balance o.caseResult.rows = o.caseResult.before.balance := by
  intro a apps
  obtain ⟨_,before,_,ran⟩ := (review_exact ..).mp run
  obtain ⟨valid,ys,now,_⟩ := loaded _ _ ids _ _ _ _ _ _ priority ran
  obtain ⟨o,w⟩ := CollectionTransfers.joint a valid
  refine ⟨ys,o,now,(apps.witness_iff _ _ a o).mpr w,?_,
    combined_limit _ _ _ _ _ _ _ _ _ _ _ ids run priority o w,
    (NovationCollections.no_double_collection _ _ (CollectionTransfers.prior _ _ w)).2.1⟩
  intro id
  have l := (archive_sound _ _ _ _ _ _ _ before).2.1 id
  have r := (cleared _ _ _ _ now).2.2.2.1 id
  cases e : ps.filter (fun p => p.item.ref == id) with
  | nil => simpa
  | cons x xs =>
    cases d : ys.filter (fun y => y.ref == id) with
    | nil => rw [e] at l; simpa using l
    | cons y rest =>
      obtain ⟨mx,hx⟩ := List.mem_filter.mp (show x ∈ ps.filter (fun p => p.item.ref == id) by
        rw [e]; exact .head _)
      obtain ⟨my,hy⟩ := List.mem_filter.mp (show y ∈ ys.filter (fun p => p.ref == id) by
        rw [d]; exact .head _)
      exact False.elim (separate _ _ _ _ _ _ _ _ _ _ _ ids run ys now x mx y my
        ((eq_of_beq hx).trans (eq_of_beq hy).symm))

theorem archive_copy (stop start : Nat) (pre post : List (Batch I P)) (c : Batch I P)
    (l r : List (Receipt I)) (parts : c.receipts = l ++ r)
    (x : Receipt I) (mem : x ∈ c.receipts) (name : String)
    (key : reg.operation name = reg.operation x.ref)
    (run : archive reg reading k stop start (pre ++ c :: post) = .ok ps) :
    archive reg reading k stop start
      (pre ++ {c with receipts := l ++ {x with ref := name} :: r} :: post) = .ok ps := by
  induction pre generalizing start ps with
  | nil =>
    obtain ⟨_,_,_,id,op,eq,entry,target,copy,pos,date,_⟩ :=
      (archive_sound _ _ _ _ _ _ _ run).2.2 c (.head _) x mem
    let extra := {x with ref := name}
    have posted : Posted reg c reading extra (ticket op id) :=
      ⟨id,op,key.trans eq,entry,target,
        congrArg (fun y : Receipt I => {y with ref := name}) copy,pos,date,rfl⟩
    have shows : visible reg c reading extra = true := by
      simp [visible,(inspect_iff ..).mpr posted]
    simp only [List.nil_append,archive] at run ⊢
    split at run
    · contradiction
    rename_i a
    split at run
    · contradiction
    rename_i d
    split at run
    · contradiction
    rename_i ys clearedNow
    split at run
    · rename_i all
      have more : (l ++ extra :: r).all (visible reg c reading) = true := by
        apply List.all_eq_true.mpr
        intro y hy
        rcases (join ..).mp hy with left | right
        · exact List.all_eq_true.mp all y (parts.symm ▸ (join y l r).mpr (.inl left))
        · rcases List.mem_cons.mp right with e | e
          · exact e.symm ▸ shows
          · apply List.all_eq_true.mp all
            rw [parts]
            exact (join ..).mpr (.inr e)
      rw [if_neg a,if_neg d,insert_copy _ _ _ _ clearedNow l r parts x mem name key]
      exact (if_pos more).trans run
    · contradiction
  | cons u us ih =>
    simp only [List.cons_append,archive] at run ⊢
    split at run
    · contradiction
    rename_i a
    split at run
    · contradiction
    rename_i d
    split at run
    · contradiction
    rename_i ys ok
    split at run
    · rename_i all
      cases rest : archive reg reading k stop (u.date.day+1) (us ++ c :: post) with
      | error e => simp [rest,Except.map] at run
      | ok tail =>
        simp [rest,Except.map] at run
        simp [a,d,ok,all,ih _ _ rest,Except.map,run]
    · contradiction

theorem review_copy (pre post : List (Batch I P)) (c : Batch I P)
    (l r : List (Receipt I)) (parts : c.receipts = l ++ r)
    (x : Receipt I) (mem : x ∈ c.receipts) (name : String)
    (key : reg.operation name = reg.operation x.ref)
    (run : review reg f k (pre ++ c :: post) t b sale reading other = .ok (ps,h)) :
    review reg f k (pre ++ {c with receipts := l ++ {x with ref := name} :: r} :: post)
      t b sale reading other = .ok (ps,h) := by
  obtain ⟨time,arch,rest⟩ := (review_exact ..).mp run
  exact (review_exact ..).mpr ⟨time,
    archive_copy _ _ _ _ _ _ pre post c l r parts x mem name key arch,rest⟩

end Obligations.Audit.PreviousWires

namespace Obligations.Audit.PreviousWires.Example
open Consistency CollectionDocuments CollectionWires WireConsistency
open MultipleSureties hiding documents
open NovationCollections.Example (documents pledge)
open NovationSetoff.Example (day base)

private def fresh := documents.deed.replacement.target
private def old := {fresh with duty := "плата"}
private def before : Operation Bool String :=
  ⟨old,1,false,false,10,1,⟨"А","Б","Пермь",some 8,some 9⟩⟩
private def after (s : Nat) : Operation Bool String :=
  ⟨fresh,s,false,false,20,2,⟨"А","Б","Пермь",some 20,some 21⟩⟩
private def bank : Register Bool String where
  operation
    | "оплата" | "выписка" | "ещё копия" => some "№1"
    | "первая" => some "№2"
    | "вторая" => some "№3"
    | _ => none
  entry
    | "№1" => some before
    | "№2" => some (after 1)
    | "№3" => some (after 2)
    | _ => none

private def prior : Batch Bool String :=
  ⟨old,day 8,[ticket before "оплата",ticket before "выписка"]⟩
private def today : Batch Bool String :=
  ⟨fresh,day 20,[ticket (after 2) "вторая",ticket (after 1) "первая"]⟩
private def sale := some (NovationCollections.Sale.mk pledge 35)
private def test (f := documents) (xs := [prior]) (b := today) :=
  review bank f old xs (day 20) b sale .sarbash (fun _ _ => 0)

example : test {documents with receipts := []} = .error .journalMismatch := by rfl
example : test {documents with base := base} = .error .scheduleMismatch := by rfl
example : test {documents with receipts := documents.receipts ++ documents.receipts} =
    .error .journalMismatch := by rfl
example : test documents [prior,prior] = .error .chronology := by rfl
example : test documents [{prior with date := day 7}] = .error .notPosted := by rfl
example : test documents [prior] {today with receipts := ticket before "ещё копия" :: today.receipts} =
    .error (.bank (.mismatch "ещё копия")) := by rfl
example : test {documents with prior := fun i => {documents.prior i with totalPaymentLimit := some 9}} =
    .error .overLimit := by rfl

private def result := test documents [prior] today
private def checked := result.toOption.get (by rfl)
private def a : Assessment (CollectionTransfers.History Bool String) Surety.Priority :=
  ⟨checked.2,day 20,day 20,.originalFirst⟩
private theorem ids : Identified documents := by
  intro i j
  cases i <;> cases j
  · exact fun _ => rfl
  · exact fun e => False.elim ((by decide : "П" ≠ "П2") e)
  · exact fun e => False.elim ((by decide : "П2" ≠ "П") e)
  · exact fun _ => rfl

theorem actual : ∃ o, Composition.Witness (CollectionTransfers.model Bool String) a o ∧
    checked.1.length = 1 ∧ outlay checked.1 false = 10 ∧
    o.caseResult.before.sequence.changed.ended.map Prod.snd = [90] ∧
    o.caseResult.before.balance = 50 ∧ paid o.caseResult.rows false = 30 ∧
    total Row.extra o.caseResult.rows = 10 ∧
    outlay checked.1 false + paid o.caseResult.rows false = 40 := by
  have ran : result = .ok (checked.1,checked.2) := by rfl
  have loadedNow := ((review_exact bank documents old [prior] (day 20) today sale .sarbash
    (fun _ _ => 0) checked.1 checked.2).mp ran).2.2.2
  have valid : CollectionTransfers.domain a := (loaded _ _ ids _ _ _ _ _ _ .originalFirst loadedNow).1
  obtain ⟨o,w⟩ := CollectionTransfers.joint a valid
  have v := CollectionTransfers.prior _ _ w
  have rows := NovationCollections.exact_rows _ valid _ v
  have info := ((Family.witness_iff ..).mp v).1.1
  refine ⟨o,w,rfl,rfl,?_⟩
  rw [rows,info.2.1,info.2.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.PreviousWires.Example
