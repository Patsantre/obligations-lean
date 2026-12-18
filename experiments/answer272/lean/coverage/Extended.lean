import Layout
namespace Ledger.Layout
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

theorem arithmetic (w : Nat) (first : Pattern) (t : List Nat) (f : Nat → Pattern)
    (h : first.length = w) (a : ∀ n, (f n).length = w) : Sized w ⟨first,t.map f⟩ := by
  intro pattern hp
  simp only [Menu.all,List.mem_cons,List.mem_map] at hp
  rcases hp with rfl | ⟨n,_,rfl⟩
  · exact h
  · exact a n

theorem allAwards (c : Nat) (ok : Bool) : Sized 3 (awardOptions c ok) := by
  unfold awardOptions
  split
  · exact line rfl
  · exact arithmetic _ _ _ _ rfl (fun _ => rfl)

theorem allOffsets (a b c : Nat) : Sized 3 (offsets a b c) :=
  arithmetic _ _ _ _ rfl (fun _ => rfl)

theorem byPortion (a b c d e f g h : Nat) :
    Full 5 [1,2] (portions a b c d e f g h askP168) := by
  unfold portions
  apply printed
  · exact line rfl
  · exact filter (two _ _)

theorem byProof (a b c d e f g h : Nat) :
    Full 5 [1,2] (portionFile a b c d e f g h) := by
  unfold portionFile
  split
  · apply halted
  · apply byPortion

theorem byTest {w : Nat} {cs : Row} {condition : Prop} [Decidable condition]
    {g h : Gate} (l : Full w cs g) (r : Full w cs h) :
    Full w cs (if condition then g else h) := by split <;> assumption

theorem sizeTest {w : Nat} {condition : Prop} [Decidable condition]
    {a b : Menu} (l : Sized w a) (r : Sized w b) :
    Sized w (if condition then a else b) := by split <;> assumption

theorem readTest {cs : Row} {condition : Prop} [Decidable condition]
    {a b : Ask} (l : Reads cs a) (r : Reads cs b) :
    Reads cs (if condition then a else b) := by split <;> assumption

theorem byCession (t : Time) (a b c d e : Nat) :
    Full 9 [4] (transferBook t a b c d e askP259) := by
  unfold transferBook
  apply byTest
  · apply halted
  · apply byTest
    · apply halted
    · exact printed (line rfl) (one 4)

theorem byMembers (t : Time) (a b c : Nat) :
    Full 4 [2] (consolidation t a b c askP260) := by
  unfold consolidation
  split
  · apply halted
  · split
    · apply halted
    · apply printed
      · exact line rfl
      · exact filter (one _)

theorem typedP001 (t : Time) (r : Row) : Full 2 [0] (judgeP001 t r) := by
  unfold judgeP001
  split
  · unfold factsP001
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP001 (v : Facts) : Full 2 [0] (P001 v) := by
  unfold P001
  exact interval _ _ _ _ typedP001 v

theorem typedP019 (t : Time) (r : Row) : Full 5 [2] (judgeP019 t r) := by
  unfold judgeP019
  split
  · unfold factsP019
    exact printed (alternative (fun _ => line rfl)) (one _)
  · apply halted

theorem fromP019 (v : Facts) : Full 5 [2] (P019 v) := by
  unfold P019
  exact interval _ _ _ _ typedP019 v

theorem typedP030 (t : Time) (r : Row) : Full 5 [2] (judgeP030 t r) := by
  unfold judgeP030
  split
  · unfold factsP030
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP030 (v : Facts) : Full 5 [2] (P030 v) := by
  unfold P030
  exact interval _ _ _ _ typedP030 v

theorem typedP048 (t : Time) (r : Row) : Full 5 [4] (judgeP048 t r) := by
  unfold judgeP048
  split
  · unfold factsP048
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP048 (v : Facts) : Full 5 [4] (P048 v) := by
  unfold P048
  exact interval _ _ _ _ typedP048 v

theorem typedP049 (t : Time) (r : Row) : Full 6 [2] (judgeP049 t r) := by
  unfold judgeP049
  split
  · unfold factsP049
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP049 (v : Facts) : Full 6 [2] (P049 v) := by
  unfold P049
  exact interval _ _ _ _ typedP049 v

theorem typedP080 (t : Time) (r : Row) : Full 4 [2] (judgeP080 t r) := by
  unfold judgeP080
  split
  · unfold factsP080
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP080 (v : Facts) : Full 4 [2] (P080 v) := by
  unfold P080
  exact interval _ _ _ _ typedP080 v

theorem typedP092 (t : Time) (r : Row) : Full 3 [1] (judgeP092 t r) := by
  unfold judgeP092
  split
  · unfold factsP092
    apply printed
    · apply sizeTest
      · apply allAwards
      · exact line rfl
    · exact filter (one _)
  · apply halted

theorem fromP092 (v : Facts) : Full 3 [1] (P092 v) := by
  unfold P092
  exact interval _ _ _ _ typedP092 v

theorem typedP104 (t : Time) (r : Row) : Full 3 [2] (judgeP104 t r) := by
  unfold judgeP104
  split
  · unfold factsP104
    exact printed (allOffsets _ _ _) (one _)
  · apply halted

theorem fromP104 (v : Facts) : Full 3 [2] (P104 v) := by
  unfold P104
  exact interval _ _ _ _ typedP104 v

theorem typedP112 (t : Time) (r : Row) : Full 6 [3] (judgeP112 t r) := by
  unfold judgeP112
  split
  · unfold factsP112
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP112 (v : Facts) : Full 6 [3] (P112 v) := by
  unfold P112
  exact interval _ _ _ _ typedP112 v

theorem typedP125 (t : Time) (r : Row) : Full 2 [1] (judgeP125 t r) := by
  unfold judgeP125
  split
  · unfold factsP125
    apply printed
    · exact line rfl
    · exact filter (one _)
  · apply halted

theorem fromP125 (v : Facts) : Full 2 [1] (P125 v) := by
  unfold P125
  exact interval _ _ _ _ typedP125 v

theorem typedP137 (t : Time) (r : Row) : Full 4 [2] (judgeP137 t r) := by
  unfold judgeP137
  split
  · unfold factsP137
    apply printed
    · exact line rfl
    · apply readTest
      · exact filter (one _)
      · intro; rfl
  · apply halted

theorem fromP137 (v : Facts) : Full 4 [2] (P137 v) := by
  unfold P137
  exact interval _ _ _ _ typedP137 v

theorem typedP144 (t : Time) (r : Row) : Full 3 [1] (judgeP144 t r) := by
  unfold judgeP144
  split
  · unfold factsP144
    apply printed
    · split
      · exact line rfl
      · split
        · exact line rfl
        · split
          · exact combine (line rfl) (line rfl)
          · exact line rfl
    · exact one _
  · apply halted

theorem fromP144 (v : Facts) : Full 3 [1] (P144 v) := by
  unfold P144
  exact interval _ _ _ _ typedP144 v

theorem extraP144 (v : Facts) : Full 3 [1] (expanded144 v) := by
  unfold expanded144
  split
  · split
    · apply typedP144
    · apply halted
  · apply fromP144

theorem typedP159 (t : Time) (r : Row) : Full 5 [1] (judgeP159 t r) := by
  unfold judgeP159
  split
  · unfold factsP159
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP159 (v : Facts) : Full 5 [1] (P159 v) := by
  unfold P159
  exact interval _ _ _ _ typedP159 v

theorem extraP159 (v : Facts) : Full 5 [1] (expanded159 v) := by
  unfold expanded159
  split
  · split
    · apply halted
    · split
      · apply halted
      · apply typedP159
  · apply fromP159

theorem typedP168 (t : Time) (r : Row) : Full 5 [1,2] (judgeP168 t r) := by
  unfold judgeP168
  split
  · unfold factsP168
    apply byPortion
  · apply halted

theorem fromP168 (v : Facts) : Full 5 [1,2] (P168 v) := by
  unfold P168
  exact base _ _ typedP168 v

theorem extraP168 (v : Facts) : Full 5 [1,2] (expanded168 v) := by
  unfold expanded168
  split
  · split
    · apply halted
    · apply byProof
  · split
    · apply halted
    · apply byProof
  · apply fromP168

theorem typedP186 (t : Time) (r : Row) : Full 5 [1] (judgeP186 t r) := by
  unfold judgeP186
  split
  · unfold factsP186
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP186 (v : Facts) : Full 5 [1] (P186 v) := by
  unfold P186
  exact interval _ _ _ _ typedP186 v

theorem typedP201 (t : Time) (r : Row) : Full 4 [2] (judgeP201 t r) := by
  unfold judgeP201
  split
  · unfold factsP201
    apply byTest
    · apply halted
    · exact printed (line rfl) (one _)
  · apply halted

theorem fromP201 (v : Facts) : Full 4 [2] (P201 v) := by
  unfold P201
  exact interval _ _ _ _ typedP201 v

theorem typedP214 (t : Time) (r : Row) : Full 3 [2] (judgeP214 t r) := by
  unfold judgeP214
  split
  · unfold factsP214
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP214 (v : Facts) : Full 3 [2] (P214 v) := by
  unfold P214
  exact interval _ _ _ _ typedP214 v

theorem typedP219 (t : Time) (r : Row) : Full 3 [2] (judgeP219 t r) := by
  unfold judgeP219
  split
  · unfold factsP219
    apply byTest
    · apply halted
    · apply byTest
      · apply halted
      · apply byTest
        · apply halted
        · exact printed (alternative (fun _ => line rfl)) (one _)
  · apply halted

theorem fromP219 (v : Facts) : Full 3 [2] (P219 v) := by
  unfold P219
  exact base _ _ typedP219 v

theorem extraP219 (v : Facts) : Full 3 [2] (expanded219 v) := by
  unfold expanded219
  split
  · split
    · apply halted
    · apply typedP219
  · apply fromP219

theorem typedP230 (t : Time) (r : Row) : Full 4 [2] (judgeP230 t r) := by
  unfold judgeP230
  split
  · unfold factsP230
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP230 (v : Facts) : Full 4 [2] (P230 v) := by
  unfold P230
  exact interval _ _ _ _ typedP230 v

theorem typedP246 (t : Time) (r : Row) : Full 2 [1] (judgeP246 t r) := by
  unfold judgeP246
  split
  · unfold factsP246
    exact printed (alternative (fun _ => line rfl)) (one _)
  · apply halted

theorem fromP246 (v : Facts) : Full 2 [1] (P246 v) := by
  unfold P246
  exact interval _ _ _ _ typedP246 v

theorem typedP259 (t : Time) (r : Row) : Full 9 [4] (judgeP259 t r) := by
  unfold judgeP259
  split
  · unfold factsP259
    apply byCession
  · apply halted

theorem fromP259 (v : Facts) : Full 9 [4] (P259 v) := by
  unfold P259
  exact base _ _ typedP259 v

theorem extraP259 (v : Facts) : Full 9 [4] (expanded259 v) := by
  unfold expanded259
  split
  · split
    · apply halted
    · apply byCession
  · split
    · apply halted
    · apply byCession
  · apply fromP259

theorem typedP260 (t : Time) (r : Row) : Full 4 [2] (judgeP260 t r) := by
  unfold judgeP260
  split
  · unfold factsP260
    apply byMembers
  · apply halted

theorem fromP260 (v : Facts) : Full 4 [2] (P260 v) := by
  unfold P260
  exact base _ _ typedP260 v

theorem extraP260 (v : Facts) : Full 4 [2] (expanded260 v) := by
  unfold expanded260
  split
  · split
    · apply halted
    · apply byMembers
  · apply fromP260

theorem typedP262 (t : Time) (r : Row) : Full 4 [1] (judgeP262 t r) := by
  unfold judgeP262
  split
  · unfold factsP262
    exact printed (line rfl) (one _)
  · apply halted

theorem fromP262 (v : Facts) : Full 4 [1] (P262 v) := by
  unfold P262
  exact interval _ _ _ _ typedP262 v

end Ledger.Layout
