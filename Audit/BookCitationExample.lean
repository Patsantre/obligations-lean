import Audit.BookCitationProblems
namespace Obligations.Audit.BookCitation
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion BookCell
open BookSync (history freeze key file)
open BookPrior (earlier)

def schedule : Schedule := fun _ => sample

def runCase (d : Int) (ps ns : List Direction) :=
  diagnose (BookCaseKey.second 15) (freeze false) key file history d notes (ledger 50)
    archive schedule ps ns [()]

def extract (ps ns : List Direction) :=
  core (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive schedule ps ns [()]

def firstMin (x : Nat) : Direction := ⟨"D1","цена","A","I",.minimum x⟩
def secondMin (y : Nat) : Direction := ⟨"D2","цена","B","I",.minimum y⟩
def extra : Direction := ⟨"D3","цена","C","I",.exactly 50⟩
def wrong : Direction := ⟨"D4","цена","A","III",.exactly 111⟩

theorem issues :
    issue schedule current archive wrong = some .missingLoss ∧
    issue schedule current archive extra = some .otherPeriod ∧
    issue schedule current archive {wrong with receipt := "X"} = some .missingReceipt ∧
    issue schedule current archive {wrong with pool := "иная"} = some .otherPool ∧
    issue schedule archive current extra = none := by decide

theorem gap105 (d : Direction) (bad : ¬ located schedule current d) :
    BookCell.test (compile []) (compile [d]) = true ∧ runCase 20 [] [d] = .unresolvedLink := by
  constructor
  · obtain ⟨g,f,u,v,h⟩ := exists105
    exact (BookCell.exact105 _ _ _ _ history _ _ _ _ _ _ _ (BookSemantic.nonempty .author)
      [()] (by intros; simp)).mpr
        ⟨g,f,u,v,h,fun p _ => ⟨by simp [guarded,compile],irrelevant schedule current d bad p (v p)⟩⟩
  apply (diagnose_exact _ _ _ _ history _ _ _ _ _ _ _ (BookSemantic.nonempty .author)
    [()] (by intros; simp) .unresolvedLink).mpr
  exact fun h => bad (h.2 d (.head _))

theorem gap_example :
    BookCell.test (compile []) (compile [wrong]) = true ∧ runCase 20 [] [wrong] = .unresolvedLink :=
  gap105 wrong (fun h => by have := h.2; exact (show "III" ∉ ["I","II"] by decide) this)

theorem sample_iff (ps ns : List Direction) :
    runCase 20 ps ns = .accepted ↔
      addressed schedule archive current ps ns ∧
      ∃ n, 10 ≤ n ∧ n ≤ 110 ∧ allowed (compile ps) (compile ns) n := by
  have h := diagnose_exact (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive schedule ps ns (BookSemantic.nonempty .author) [()] (by intros; simp) .accepted
  refine h.trans ?_
  change BookCitation.possible _ _ _ _ _ _ _ _ _ _ _ _ _ ↔ _
  unfold BookCitation.possible
  rw [← BookCitation.exact105 _ _ _ _ history _ _ _ _ _ _ _ (BookSemantic.nonempty .author)
      [()] (by intros; simp)]
  rw [← test_exact,BookCitation.check105,Bool.and_eq_true,allLinked,Bool.and_eq_true,
    linked_exact,linked_exact]
  rfl

end Obligations.Audit.BookCitation
