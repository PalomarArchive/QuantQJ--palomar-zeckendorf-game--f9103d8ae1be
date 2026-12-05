module

public import Mathlib

/-!
# Statements

The definitions and the statements about the Zeckendorf game, with no proofs and no import of any
proof file. Every claimed theorem is a `def Name : Prop`; `Verify.lean` proves each of them from
the proof modules and prints the axioms it depends on.

This file is Part 3 of `Statements.lean` of the source repository
(QuantQJ/zeckendorf-game-lean at commit d2d4a896724b9b54caf6a0a77c1ed2aa484d82f7), unchanged; see
`PORTING.md`. "Paper" in the docstrings is James Campbell Ross Stuart Kerr, *The Zeckendorf game
in Lean: termination, game length, and the second player's win*, Zenodo, 2026,
doi:10.5281/zenodo.24875611. The file names in the docstrings are those of the proof modules.

Conventions.

* The game follows Baird-Smith, Epstein, Flint and Miller, *The Zeckendorf Game*
  (arXiv:1809.04881), Definition 1.1.  The paper's Fibonacci numbers are `F₁ = 1`, `F₂ = 2`,
  `Fᵢ₊₁ = Fᵢ + Fᵢ₋₁`, so the paper's `Fᵢ` is `Nat.fib (i + 1)`.
* `Z(n)` is `(Nat.zeckendorf n).length`, with Mathlib's `Nat.zeckendorf`
  (`Mathlib/Data/Nat/Fib/Zeckendorf.lean`): the list of indices `k`, all at least `2`, no two
  consecutive, with `n = ∑ Nat.fib k`.
-/

@[expose] public section

namespace Statements

open Finset Real

/-! ## Part 3. The two-player Zeckendorf game -/

section Game

open Finsupp

/-- A state of the game: `s i` is the number of copies of `Fᵢ` (paper's indexing) in the list.
(`ZeckendorfGame.lean`, `ZeckendorfGame.State`.) -/
abbrev State := ℕ →₀ ℕ

/-- The starting state of the game on `n`: `n` copies of `F₁`.
(`ZeckendorfGame.lean`, `ZeckendorfGame.start`.) -/
noncomputable def start (n : ℕ) : State := single 1 n

/-- Combining moves.

* `ones`: `F₁ ∧ F₁ → F₂` (rule (2)(a) of Definition 1.1 of arXiv:1809.04881).
* `consec`: `Fᵢ ∧ Fᵢ₊₁ → Fᵢ₊₂` for `i ≥ 1` (rule (1), which the paper writes as
  `Fᵢ₋₁ ∧ Fᵢ → Fᵢ₊₁`).

(`ZeckendorfGame.lean`, `ZeckendorfGame.Combine`.) -/
inductive Combine : State → State → Prop
  | ones (r : State) : Combine (r + single 1 2) (r + single 2 1)
  | consec (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Combine (r + single i 1 + single (i + 1) 1) (r + single (i + 2) 1)

/-- Splitting moves.

* `twos`: `F₂ ∧ F₂ → F₁ ∧ F₃` (rule (2)(b)).
* `general`: `Fᵢ₊₂ ∧ Fᵢ₊₂ → Fᵢ ∧ Fᵢ₊₃` for `i ≥ 1` (rule (2)(c), which the paper writes as
  `Fᵢ ∧ Fᵢ → Fᵢ₋₂ ∧ Fᵢ₊₁` for `i ≥ 3`).

(`ZeckendorfGame.lean`, `ZeckendorfGame.Split`.) -/
inductive Split : State → State → Prop
  | twos (r : State) : Split (r + single 2 2) (r + single 1 1 + single 3 1)
  | general (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Split (r + single (i + 2) 2) (r + single i 1 + single (i + 3) 1)

/-- A move of the Zeckendorf game.  (`ZeckendorfGame.lean`, `ZeckendorfGame.Move`.) -/
def Move (s t : State) : Prop := Combine s t ∨ Split s t

/-- A state with no move.  (`ZeckendorfGame.lean`, `ZeckendorfGame.Terminal`.) -/
def Terminal (s : State) : Prop := ∀ t, ¬ Move s t

/-- The sum of `w i` over the list, with multiplicity.
(`ZeckendorfGame.lean`, `ZeckendorfGame.wsum`.) -/
noncomputable def wsum (w : ℕ → ℕ) (s : State) : ℕ := s.sum fun i c => c * w i

/-- The sum of the list: `∑ i, s i * Fᵢ`.  (`ZeckendorfGame.lean`, `ZeckendorfGame.value`.) -/
noncomputable def value (s : State) : ℕ := wsum (fun i => Nat.fib (i + 1)) s

/-- The number of terms of the list.  (`ZeckendorfGame.lean`, `ZeckendorfGame.count`.) -/
noncomputable def count (s : State) : ℕ := wsum (fun _ => 1) s

/-- Weight of one copy of `Fᵢ` in the potential used for termination.
(`ZeckendorfGame.lean`, `ZeckendorfGame.potWeight`.) -/
def potWeight (i : ℕ) : ℕ := if i = 2 then 9 else 3 * i + 2

/-- The potential of a state.  (`ZeckendorfGame.lean`, `ZeckendorfGame.potential`.) -/
noncomputable def potential (s : State) : ℕ := wsum potWeight s

/-- The Zeckendorf decomposition of `n` as a state: `zeckState n j = 1` if `j + 1` occurs in
`Nat.zeckendorf n`, and `0` otherwise (Mathlib lists the indices `k` of the terms `Nat.fib k`,
and `Fⱼ = Nat.fib (j + 1)`).  The last argument is the proof that the function vanishes outside
the given finite set.  (`ZeckendorfGame.lean`, `ZeckendorfGame.zeckState`.) -/
noncomputable def zeckState (n : ℕ) : State :=
  Finsupp.onFinset ((Nat.zeckendorf n).toFinset.image (· - 1))
    (fun j => if j + 1 ∈ Nat.zeckendorf n then 1 else 0) (by
      intro j hj
      have hj' : j + 1 ∈ Nat.zeckendorf n := by
        by_contra hc
        exact hj (by simp [hc])
      exact Finset.mem_image.2 ⟨j + 1, List.mem_toFinset.2 hj', rfl⟩)

/-- `Play L c s t`: a sequence of `L` moves from `s` to `t`, `c` of which are combining moves.
(`ZeckendorfGame.lean`, `ZeckendorfGame.Play`.) -/
inductive Play : ℕ → ℕ → State → State → Prop
  | nil (s : State) : Play 0 0 s s
  | combine {L c : ℕ} {s t u : State} : Combine s t → Play L c t u → Play (L + 1) (c + 1) s u
  | split {L c : ℕ} {s t u : State} : Split s t → Play L c t u → Play (L + 1) c s u

mutual
/-- `Wins s`: the player about to move from `s` has a winning strategy: some move leads to a
state from which the player about to move loses.
(`ZeckendorfWinner.lean`, `ZeckendorfGame.Wins`.) -/
inductive Wins : State → Prop
  | intro {s t : State} : Move s t → Loses t → Wins s
/-- `Loses s`: the player about to move from `s` loses against best play: every move leads to a
state from which the player about to move wins.  A state with no move is of this kind: the
player who made the last move has won.
(`ZeckendorfWinner.lean`, `ZeckendorfGame.Loses`.) -/
inductive Loses : State → Prop
  | intro {s : State} : (∀ t, Move s t → Wins t) → Loses s
end

/-- The state with `a` copies of `F₁`, `b` of `F₂`, `c` of `F₃`, `d` of `F₄`, `e` of `F₅`.
(`ZeckendorfWinner.lean`, `ZeckendorfGame.st`.) -/
noncomputable def st (a b c d e : ℕ) : State :=
  single 1 a + single 2 b + single 3 c + single 4 d + single 5 e

/-- Paper, Theorem 3(a): a move preserves the sum of the list.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.Move.value_eq`. -/
def MoveValueEq : Prop :=
  ∀ s t : State, Move s t → value t = value s

/-- Paper, Theorem 3(b): a move lowers the potential.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.Move.potential_lt`. -/
def MovePotentialLt : Prop :=
  ∀ s t : State, Move s t → potential t < potential s

/-- Paper, Theorem 3(c): the converse of the move relation is well founded.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.move_wellFounded`. -/
def MoveWellFounded : Prop :=
  WellFounded (fun t s : State => Move s t)

/-- Paper, Theorem 3(c): there is no infinite sequence of moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.no_infinite_play`. -/
def NoInfinitePlay : Prop :=
  ¬ ∃ f : ℕ → State, ∀ k, Move (f k) (f (k + 1))

/-- Paper, Theorem 3(c): from every state, a state with no move is reached.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.exists_terminal`. -/
def ExistsTerminal : Prop :=
  ∀ s : State, ∃ t, Relation.ReflTransGen Move s t ∧ Terminal t

/-- Paper, Theorem 4: a state with no move and nothing at index `0` is the Zeckendorf
decomposition of its value.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.Terminal.eq_zeckState`. -/
def TerminalEqZeckState : Prop :=
  ∀ s : State, Terminal s → s 0 = 0 → s = zeckState (value s)

/-- Paper, Theorem 4: a state reached from `n` copies of `F₁` has no move if and only if it is the
Zeckendorf decomposition of `n`.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.terminal_iff_eq_zeckState`. -/
def TerminalIffEqZeckState : Prop :=
  ∀ (n : ℕ) (t : State), Relation.ReflTransGen Move (start n) t →
    (Terminal t ↔ t = zeckState n)

/-- Paper, Theorem 4: the state `zeckState n` has sum `n`.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.value_zeckState`. -/
def ValueZeckState : Prop :=
  ∀ n : ℕ, value (zeckState n) = n

/-- Paper, Theorem 4: the state `zeckState n` has `Z(n)` terms.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.count_zeckState`. -/
def CountZeckState : Prop :=
  ∀ n : ℕ, count (zeckState n) = (Nat.zeckendorf n).length

/-- Paper, Theorem 5(a): every complete game on `n` has exactly `n - Z(n)` combining moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.play_combine_count`. -/
def PlayCombineCount : Prop :=
  ∀ (L c n : ℕ) (t : State), Play L c (start n) t → Terminal t →
    c = n - (Nat.zeckendorf n).length

/-- Paper, Theorem 5(b): every complete game on `n` has at least `n - Z(n)` moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.play_length_ge`. -/
def PlayLengthGe : Prop :=
  ∀ (L c n : ℕ) (t : State), Play L c (start n) t → Terminal t →
    n - (Nat.zeckendorf n).length ≤ L

/-- Paper, Theorem 5(c): some complete game on `n` has exactly `n - Z(n)` moves, all of them
combining moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.exists_shortest_play`. -/
def ExistsShortestPlay : Prop :=
  ∀ n : ℕ, ∃ t,
    Play (n - (Nat.zeckendorf n).length) (n - (Nat.zeckendorf n).length) (start n) t ∧
      Terminal t

/-- Paper, Lemma 7: from every state, one of the two players has a winning strategy.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.wins_or_loses`. -/
def WinsOrLoses : Prop :=
  ∀ s : State, Wins s ∨ Loses s

/-- Paper, Lemma 7: no state is both won and lost for the player about to move.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.not_wins_of_loses`. -/
def NotWinsOfLoses : Prop :=
  ∀ s : State, Loses s → ¬ Wins s

/-- Paper, Lemma 9: the moves from a state with terms among `F₁, …, F₅`, when no move
produces `F₆`.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.move_st_iff`. -/
def MoveStIff : Prop :=
  ∀ (a b c d e : ℕ) (t : State), e ≤ 1 ∧ (d = 0 ∨ e = 0) →
    (Move (st a b c d e) t ↔
      (2 ≤ a ∧ t = st (a - 2) (b + 1) c d e) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ t = st (a - 1) (b - 1) (c + 1) d e) ∨
      (1 ≤ b ∧ 1 ≤ c ∧ t = st a (b - 1) (c - 1) (d + 1) e) ∨
      (1 ≤ c ∧ 1 ≤ d ∧ t = st a b (c - 1) (d - 1) (e + 1)) ∨
      (2 ≤ b ∧ t = st (a + 1) (b - 2) (c + 1) d e) ∨
      (2 ≤ c ∧ t = st (a + 1) b (c - 2) (d + 1) e) ∨
      (2 ≤ d ∧ t = st a (b + 1) c (d - 2) (e + 1)))

/-- Paper, Theorem 8, case `n ≥ 9`: the player about to move from `n = m + 9` copies of `F₁`
loses.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.loses_st_of_nine_le`. -/
def LosesStOfNineLe : Prop :=
  ∀ m : ℕ, Loses (st (m + 9) 0 0 0 0)

/-- Paper, Theorem 8, case `2 < n < 9`: the player about to move from `n` copies of `F₁` loses.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.loses_st_small`. -/
def LosesStSmall : Prop :=
  ∀ n : ℕ, 2 < n → n < 9 → Loses (st n 0 0 0 0)

/-- Paper, Theorem 8 (Theorem 1.7 of arXiv:1809.04881): for all `n > 2`, Player 2 has a winning
strategy in the game on `n`; that is, the player about to move from `n` copies of `F₁`, who is
Player 1, loses.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.player_two_wins`. -/
def PlayerTwoWins : Prop :=
  ∀ n : ℕ, 2 < n → Loses (start n)

/-- Paper, Theorem 8: for `n = 2`, Player 1 wins.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.player_one_wins_two`. -/
def PlayerOneWinsTwo : Prop :=
  Wins (start 2)

end Game

end Statements
