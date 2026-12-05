module

public import Statements
public import Solution
public import ZeckendorfWinner

/-!
# Verification of `Statements.lean`

Part A proves that every definition of `Statements.lean` agrees with the definition of the same
notion in the proof modules. Part B proves every statement of `Statements.lean` from the proof
modules; each proof is followed by `#print axioms`. Parts A and B are the corresponding parts of
`Verify.lean` of the source repository, unchanged apart from the list of lemmas in the macro
`bridge` (see `PORTING.md`). Part C proves the seven statements compared by `comparator.json` from
the theorems of `Solution.lean`.
-/

@[expose] public section

namespace Verify

/-! ## Part A. Bridges between the definitions -/

section Bridges

/-! ### The game -/

theorem state_eq : Statements.State = ZeckendorfGame.State := rfl

theorem start_eq : Statements.start = ZeckendorfGame.start := rfl

theorem combine_iff {s t : ℕ →₀ ℕ} : Statements.Combine s t ↔ ZeckendorfGame.Combine s t :=
  ⟨fun h => by
    cases h with
    | ones r => exact .ones r
    | consec r i hi => exact .consec r i hi,
   fun h => by
    cases h with
    | ones r => exact .ones r
    | consec r i hi => exact .consec r i hi⟩

theorem combine_eq : Statements.Combine = ZeckendorfGame.Combine := by
  funext s t; exact propext combine_iff

theorem split_iff {s t : ℕ →₀ ℕ} : Statements.Split s t ↔ ZeckendorfGame.Split s t :=
  ⟨fun h => by
    cases h with
    | twos r => exact .twos r
    | general r i hi => exact .general r i hi,
   fun h => by
    cases h with
    | twos r => exact .twos r
    | general r i hi => exact .general r i hi⟩

theorem split_eq : Statements.Split = ZeckendorfGame.Split := by
  funext s t; exact propext split_iff

theorem move_eq : Statements.Move = ZeckendorfGame.Move := by
  funext s t
  show (Statements.Combine s t ∨ Statements.Split s t) =
    (ZeckendorfGame.Combine s t ∨ ZeckendorfGame.Split s t)
  rw [combine_eq, split_eq]

theorem terminal_eq : Statements.Terminal = ZeckendorfGame.Terminal := by
  funext s
  show (∀ t, ¬ Statements.Move s t) = (∀ t, ¬ ZeckendorfGame.Move s t)
  rw [move_eq]

theorem wsum_eq : Statements.wsum = ZeckendorfGame.wsum := rfl

theorem value_eq : Statements.value = ZeckendorfGame.value := rfl

theorem count_eq : Statements.count = ZeckendorfGame.count := rfl

theorem potWeight_eq : Statements.potWeight = ZeckendorfGame.potWeight := rfl

theorem potential_eq : Statements.potential = ZeckendorfGame.potential := rfl

theorem zeckState_eq : Statements.zeckState = ZeckendorfGame.zeckState := rfl

theorem st_eq : Statements.st = ZeckendorfGame.st := rfl

theorem play_iff {L c : ℕ} {s t : ℕ →₀ ℕ} :
    Statements.Play L c s t ↔ ZeckendorfGame.Play L c s t := by
  constructor
  · intro h
    induction h with
    | nil s => exact .nil s
    | combine hstep _ ih => exact .combine (combine_iff.1 hstep) ih
    | split hstep _ ih => exact .split (split_iff.1 hstep) ih
  · intro h
    induction h with
    | nil s => exact .nil s
    | combine hstep _ ih => exact .combine (combine_iff.2 hstep) ih
    | split hstep _ ih => exact .split (split_iff.2 hstep) ih

theorem play_eq : Statements.Play = ZeckendorfGame.Play := by
  funext L c s t; exact propext play_iff

theorem statements_wins_iff {s : ℕ →₀ ℕ} :
    Statements.Wins s ↔ ∃ t, Statements.Move s t ∧ Statements.Loses t :=
  ⟨fun h => by cases h with | intro hm hl => exact ⟨_, hm, hl⟩, fun ⟨_, hm, hl⟩ => .intro hm hl⟩

theorem statements_loses_iff {s : ℕ →₀ ℕ} :
    Statements.Loses s ↔ ∀ t, Statements.Move s t → Statements.Wins t :=
  ⟨fun h => by cases h with | intro h => exact h, fun h => .intro h⟩

/-- `Wins` and `Loses` of `Statements.lean` agree with those of `ZeckendorfWinner.lean`.  Both
pairs satisfy the same recursive characterisation (`wins_iff`, `loses_iff`), and the converse of
the move relation is well founded. -/
theorem wins_loses_iff (s : ℕ →₀ ℕ) :
    (Statements.Wins s ↔ ZeckendorfGame.Wins s) ∧
      (Statements.Loses s ↔ ZeckendorfGame.Loses s) := by
  induction s using ZeckendorfGame.move_wellFounded.induction with
  | h s ih =>
    have hl : Statements.Loses s ↔ ZeckendorfGame.Loses s := by
      rw [statements_loses_iff, ZeckendorfGame.loses_iff, move_eq]
      exact forall_congr' fun t => forall_congr' fun ht => (ih t ht).1
    have hw : Statements.Wins s ↔ ZeckendorfGame.Wins s := by
      rw [statements_wins_iff, ZeckendorfGame.wins_iff, move_eq]
      exact exists_congr fun t => and_congr_right fun ht => (ih t ht).2
    exact ⟨hw, hl⟩

theorem wins_eq : Statements.Wins = ZeckendorfGame.Wins := by
  funext s; exact propext (wins_loses_iff s).1

theorem loses_eq : Statements.Loses = ZeckendorfGame.Loses := by
  funext s; exact propext (wins_loses_iff s).2

end Bridges

/-- Rewrites the definitions of `Statements.lean` into those of the proof files. -/
macro "bridge" : tactic =>
  `(tactic| simp only [start_eq, combine_eq, split_eq, move_eq, terminal_eq, wsum_eq, value_eq,
      count_eq, potWeight_eq, potential_eq, zeckState_eq, st_eq, play_eq, wins_eq, loses_eq])

/-! ## Part B. The statements -/

/-! ### Part 3. The game -/

theorem moveValueEq : Statements.MoveValueEq := by
  unfold Statements.MoveValueEq; bridge
  exact fun _ _ h => h.value_eq
#print axioms moveValueEq

theorem movePotentialLt : Statements.MovePotentialLt := by
  unfold Statements.MovePotentialLt; bridge
  exact fun _ _ h => h.potential_lt
#print axioms movePotentialLt

theorem moveWellFounded : Statements.MoveWellFounded := by
  unfold Statements.MoveWellFounded; bridge
  exact ZeckendorfGame.move_wellFounded
#print axioms moveWellFounded

theorem noInfinitePlay : Statements.NoInfinitePlay := by
  unfold Statements.NoInfinitePlay; bridge
  exact ZeckendorfGame.no_infinite_play
#print axioms noInfinitePlay

theorem existsTerminal : Statements.ExistsTerminal := by
  unfold Statements.ExistsTerminal; bridge
  exact ZeckendorfGame.exists_terminal
#print axioms existsTerminal

theorem terminalEqZeckState : Statements.TerminalEqZeckState := by
  unfold Statements.TerminalEqZeckState; bridge
  exact fun _ h h0 => h.eq_zeckState h0
#print axioms terminalEqZeckState

theorem terminalIffEqZeckState : Statements.TerminalIffEqZeckState := by
  unfold Statements.TerminalIffEqZeckState; bridge
  exact fun _ _ h => ZeckendorfGame.terminal_iff_eq_zeckState h
#print axioms terminalIffEqZeckState

theorem valueZeckState : Statements.ValueZeckState := by
  unfold Statements.ValueZeckState; bridge
  exact ZeckendorfGame.value_zeckState
#print axioms valueZeckState

theorem countZeckState : Statements.CountZeckState := by
  unfold Statements.CountZeckState; bridge
  exact ZeckendorfGame.count_zeckState
#print axioms countZeckState

theorem playCombineCount : Statements.PlayCombineCount := by
  unfold Statements.PlayCombineCount; bridge
  exact fun _ _ _ _ h ht => ZeckendorfGame.play_combine_count h ht
#print axioms playCombineCount

theorem playLengthGe : Statements.PlayLengthGe := by
  unfold Statements.PlayLengthGe; bridge
  exact fun _ _ _ _ h ht => ZeckendorfGame.play_length_ge h ht
#print axioms playLengthGe

theorem existsShortestPlay : Statements.ExistsShortestPlay := by
  unfold Statements.ExistsShortestPlay; bridge
  exact ZeckendorfGame.exists_shortest_play
#print axioms existsShortestPlay

theorem winsOrLoses : Statements.WinsOrLoses := by
  unfold Statements.WinsOrLoses; bridge
  exact ZeckendorfGame.wins_or_loses
#print axioms winsOrLoses

theorem notWinsOfLoses : Statements.NotWinsOfLoses := by
  unfold Statements.NotWinsOfLoses; bridge
  exact fun _ h => ZeckendorfGame.not_wins_of_loses h
#print axioms notWinsOfLoses

theorem moveStIff : Statements.MoveStIff := by
  unfold Statements.MoveStIff; bridge
  exact fun _ _ _ _ _ _ hok => ZeckendorfGame.move_st_iff hok
#print axioms moveStIff

theorem losesStOfNineLe : Statements.LosesStOfNineLe := by
  unfold Statements.LosesStOfNineLe; bridge
  exact ZeckendorfGame.loses_st_of_nine_le
#print axioms losesStOfNineLe

theorem losesStSmall : Statements.LosesStSmall := by
  unfold Statements.LosesStSmall; bridge
  exact ZeckendorfGame.loses_st_small
#print axioms losesStSmall

theorem playerTwoWins : Statements.PlayerTwoWins := by
  unfold Statements.PlayerTwoWins; bridge
  exact ZeckendorfGame.player_two_wins
#print axioms playerTwoWins

theorem playerOneWinsTwo : Statements.PlayerOneWinsTwo := by
  unfold Statements.PlayerOneWinsTwo; bridge
  exact ZeckendorfGame.player_one_wins_two
#print axioms playerOneWinsTwo

/-! ## Part C. The theorems of `Solution.lean` have the types recorded in `Statements.lean` -/

/-- Rewrites the definitions of the proof modules into those of `Solution.lean`. -/
macro "to_solution" : tactic =>
  `(tactic| simp only [← ZeckGame.Bridge.start_eq, ← ZeckGame.Bridge.combine_eq,
      ← ZeckGame.Bridge.split_eq, ← ZeckGame.Bridge.move_eq, ← ZeckGame.Bridge.terminal_eq,
      ← ZeckGame.Bridge.zeckState_eq, ← ZeckGame.Bridge.play_eq, ← ZeckGame.Bridge.wins_eq,
      ← ZeckGame.Bridge.loses_eq])

theorem solution_no_infinite_play : Statements.NoInfinitePlay := by
  unfold Statements.NoInfinitePlay; bridge; to_solution
  exact ZeckGame.no_infinite_play
#print axioms solution_no_infinite_play
#print axioms ZeckGame.no_infinite_play

theorem solution_terminal_iff_eq_zeckState : Statements.TerminalIffEqZeckState := by
  unfold Statements.TerminalIffEqZeckState; bridge; to_solution
  exact fun n t h => ZeckGame.terminal_iff_eq_zeckState n t h
#print axioms solution_terminal_iff_eq_zeckState
#print axioms ZeckGame.terminal_iff_eq_zeckState

theorem solution_play_combine_count : Statements.PlayCombineCount := by
  unfold Statements.PlayCombineCount; bridge; to_solution
  exact fun L c n t h ht => ZeckGame.play_combine_count L c n t h ht
#print axioms solution_play_combine_count
#print axioms ZeckGame.play_combine_count

theorem solution_play_length_ge : Statements.PlayLengthGe := by
  unfold Statements.PlayLengthGe; bridge; to_solution
  exact fun L c n t h ht => ZeckGame.play_length_ge L c n t h ht
#print axioms solution_play_length_ge
#print axioms ZeckGame.play_length_ge

theorem solution_exists_shortest_play : Statements.ExistsShortestPlay := by
  unfold Statements.ExistsShortestPlay; bridge; to_solution
  exact ZeckGame.exists_shortest_play
#print axioms solution_exists_shortest_play
#print axioms ZeckGame.exists_shortest_play

theorem solution_player_two_wins : Statements.PlayerTwoWins := by
  unfold Statements.PlayerTwoWins; bridge; to_solution
  exact ZeckGame.player_two_wins
#print axioms solution_player_two_wins
#print axioms ZeckGame.player_two_wins

theorem solution_player_one_wins_two : Statements.PlayerOneWinsTwo := by
  unfold Statements.PlayerOneWinsTwo; bridge; to_solution
  exact ZeckGame.player_one_wins_two
#print axioms solution_player_one_wins_two
#print axioms ZeckGame.player_one_wins_two

end Verify
