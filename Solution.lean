module

public import Mathlib
public import ZeckendorfWinner

/-!
# The Zeckendorf game: termination, the terminal state, game lengths, and the winner

The Zeckendorf game of Baird-Smith, Epstein, Flint and Miller (*The Zeckendorf Game*,
arXiv:1809.04881, Definition 1.1) is played by two players on a finite unordered list of Fibonacci
numbers. With the indexing of that paper, `F₁ = 1`, `F₂ = 2`, `Fᵢ₊₁ = Fᵢ + Fᵢ₋₁`. The game on `n`
starts from `n` copies of `F₁`. A move is one of:

* (1) replace `Fᵢ₋₁, Fᵢ` by `Fᵢ₊₁` (for `i ≥ 2`);
* (2a) replace `F₁, F₁` by `F₂`;
* (2b) replace `F₂, F₂` by `F₁, F₃`;
* (2c) replace `Fᵢ, Fᵢ` by `Fᵢ₋₂, Fᵢ₊₁` (for `i ≥ 3`).

The players alternate, and the player who makes the last move wins. Moves (1) and (2a) are called
combining moves, (2b) and (2c) splitting moves.

`Z(n)` denotes the number of terms of the Zeckendorf decomposition of `n` (the representation of `n`
as a sum of pairwise non-adjacent Fibonacci numbers); in Lean it is `(Nat.zeckendorf n).length`, with
Mathlib's `Nat.zeckendorf`.

The seven theorems below are statements of James Campbell Ross Stuart Kerr, *The Zeckendorf game
in Lean: termination, game length, and the second player's win* (Zenodo, 2026,
doi:10.5281/zenodo.24875611), which formalizes results of arXiv:1809.04881:

* `no_infinite_play` (Theorem 3(c)): there is no infinite sequence of moves.
* `terminal_iff_eq_zeckState` (Theorem 4): a state reached from `n` copies of `F₁` has no move if and
  only if it is the Zeckendorf decomposition of `n`.
* `play_combine_count` (Theorem 5(a)): every complete game on `n` has exactly `n - Z(n)` combining
  moves.
* `play_length_ge` (Theorem 5(b)): every complete game on `n` has at least `n - Z(n)` moves.
* `exists_shortest_play` (Theorem 5(c)): some complete game on `n` has exactly `n - Z(n)` moves.
* `player_two_wins` (Theorem 8; Theorem 1.7 of arXiv:1809.04881): for every `n > 2` the second
  player has a winning strategy.
* `player_one_wins_two` (Theorem 8): for `n = 2` the first player wins.

A state is a finitely supported function `s : ℕ →₀ ℕ`; `s i` is the number of copies of `Fᵢ` in the
list, and `Fᵢ = Nat.fib (i + 1)` with Mathlib's `Nat.fib`. `Finsupp.single i c` is the list with `c`
copies of `Fᵢ`.

This file is `Challenge.lean` with the proofs filled in. The proofs are the theorems of the same
names in the namespace `ZeckendorfGame` of the modules `ZeckendorfGame` and `ZeckendorfWinner`.
-/

@[expose] public section

namespace ZeckGame

open Finsupp

/-- A state of the game: `s i` is the number of copies of `Fᵢ` in the list, where `F₁ = 1`,
`F₂ = 2`, `Fᵢ₊₁ = Fᵢ + Fᵢ₋₁`, that is `Fᵢ = Nat.fib (i + 1)`. No move creates or removes a term of
index `0`, and the starting states have none. -/
abbrev State := ℕ →₀ ℕ

/-- The starting state of the game on `n`: `n` copies of `F₁`. -/
noncomputable def start (n : ℕ) : State := single 1 n

/-- Combining moves. `Combine s t`: `t` is obtained from `s` by one combining move.

* `ones`: `F₁, F₁` become `F₂` (rule (2a)).
* `consec`: `Fᵢ, Fᵢ₊₁` become `Fᵢ₊₂`, for `i ≥ 1` (rule (1), which arXiv:1809.04881 writes as
  `Fᵢ₋₁, Fᵢ` become `Fᵢ₊₁`).

In both rules `r` is the rest of the list. -/
inductive Combine : State → State → Prop
  | ones (r : State) : Combine (r + single 1 2) (r + single 2 1)
  | consec (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Combine (r + single i 1 + single (i + 1) 1) (r + single (i + 2) 1)

/-- Splitting moves. `Split s t`: `t` is obtained from `s` by one splitting move.

* `twos`: `F₂, F₂` become `F₁, F₃` (rule (2b)).
* `general`: `Fᵢ₊₂, Fᵢ₊₂` become `Fᵢ, Fᵢ₊₃`, for `i ≥ 1` (rule (2c), which arXiv:1809.04881 writes
  as `Fᵢ, Fᵢ` become `Fᵢ₋₂, Fᵢ₊₁` for `i ≥ 3`).

In both rules `r` is the rest of the list. -/
inductive Split : State → State → Prop
  | twos (r : State) : Split (r + single 2 2) (r + single 1 1 + single 3 1)
  | general (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Split (r + single (i + 2) 2) (r + single i 1 + single (i + 3) 1)

/-- A move of the Zeckendorf game: a combining move or a splitting move. -/
def Move (s t : State) : Prop := Combine s t ∨ Split s t

/-- A terminal state: a state with no move. -/
def Terminal (s : State) : Prop := ∀ t, ¬ Move s t

/-- The Zeckendorf decomposition of `n` as a state: one copy of `Fⱼ` for each term `Fⱼ` of the
decomposition, and nothing else. Mathlib's `Nat.zeckendorf n` is the list of the indices `k` with
`n = ∑ Nat.fib k` (all at least `2`, no two consecutive), and `Fⱼ = Nat.fib (j + 1)`, so
`zeckState n j = 1` if `j + 1` occurs in `Nat.zeckendorf n`, and `0` otherwise. The last argument
of `Finsupp.onFinset` is the proof that this function vanishes outside the given finite set. -/
noncomputable def zeckState (n : ℕ) : State :=
  Finsupp.onFinset ((Nat.zeckendorf n).toFinset.image (· - 1))
    (fun j => if j + 1 ∈ Nat.zeckendorf n then 1 else 0) (by
      intro j hj
      have hj' : j + 1 ∈ Nat.zeckendorf n := by
        by_contra hc
        exact hj (by simp [hc])
      exact Finset.mem_image.2 ⟨j + 1, List.mem_toFinset.2 hj', rfl⟩)

/-- `Play L c s t`: there is a sequence of `L` moves from `s` to `t`, exactly `c` of which are
combining moves. -/
inductive Play : ℕ → ℕ → State → State → Prop
  | nil (s : State) : Play 0 0 s s
  | combine {L c : ℕ} {s t u : State} : Combine s t → Play L c t u → Play (L + 1) (c + 1) s u
  | split {L c : ℕ} {s t u : State} : Split s t → Play L c t u → Play (L + 1) c s u

mutual
/-- `Wins s`: the player about to move from `s` has a winning strategy: some move leads to a state
from which the player about to move loses. -/
inductive Wins : State → Prop
  | intro {s t : State} : Move s t → Loses t → Wins s
/-- `Loses s`: the other player has a winning strategy: every move from `s` leads to a state from
which the player about to move wins. A terminal state is of this kind: the player who made the
last move has won. -/
inductive Loses : State → Prop
  | intro {s : State} : (∀ t, Move s t → Wins t) → Loses s
end

/-! ## Agreement with the definitions of the proof modules

The proof modules state the theorems for their own copies of the definitions above, in the
namespace `ZeckendorfGame`. The lemmas below prove that the two copies agree; they are the lemmas
of the source repository's `Verify.lean`, with the definitions of this file in place of those of
its `Statements.lean`. -/

namespace Bridge

theorem state_eq : ZeckGame.State = ZeckendorfGame.State := rfl

theorem start_eq : ZeckGame.start = ZeckendorfGame.start := rfl

theorem combine_iff {s t : ℕ →₀ ℕ} : ZeckGame.Combine s t ↔ ZeckendorfGame.Combine s t :=
  ⟨fun h => by
    cases h with
    | ones r => exact .ones r
    | consec r i hi => exact .consec r i hi,
   fun h => by
    cases h with
    | ones r => exact .ones r
    | consec r i hi => exact .consec r i hi⟩

theorem combine_eq : ZeckGame.Combine = ZeckendorfGame.Combine := by
  funext s t; exact propext combine_iff

theorem split_iff {s t : ℕ →₀ ℕ} : ZeckGame.Split s t ↔ ZeckendorfGame.Split s t :=
  ⟨fun h => by
    cases h with
    | twos r => exact .twos r
    | general r i hi => exact .general r i hi,
   fun h => by
    cases h with
    | twos r => exact .twos r
    | general r i hi => exact .general r i hi⟩

theorem split_eq : ZeckGame.Split = ZeckendorfGame.Split := by
  funext s t; exact propext split_iff

theorem move_eq : ZeckGame.Move = ZeckendorfGame.Move := by
  funext s t
  show (ZeckGame.Combine s t ∨ ZeckGame.Split s t) =
    (ZeckendorfGame.Combine s t ∨ ZeckendorfGame.Split s t)
  rw [combine_eq, split_eq]

theorem terminal_eq : ZeckGame.Terminal = ZeckendorfGame.Terminal := by
  funext s
  show (∀ t, ¬ ZeckGame.Move s t) = (∀ t, ¬ ZeckendorfGame.Move s t)
  rw [move_eq]

theorem zeckState_eq : ZeckGame.zeckState = ZeckendorfGame.zeckState := rfl

theorem play_iff {L c : ℕ} {s t : ℕ →₀ ℕ} :
    ZeckGame.Play L c s t ↔ ZeckendorfGame.Play L c s t := by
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

theorem play_eq : ZeckGame.Play = ZeckendorfGame.Play := by
  funext L c s t; exact propext play_iff

theorem zeckGame_wins_iff {s : ℕ →₀ ℕ} :
    ZeckGame.Wins s ↔ ∃ t, ZeckGame.Move s t ∧ ZeckGame.Loses t :=
  ⟨fun h => by cases h with | intro hm hl => exact ⟨_, hm, hl⟩, fun ⟨_, hm, hl⟩ => .intro hm hl⟩

theorem zeckGame_loses_iff {s : ℕ →₀ ℕ} :
    ZeckGame.Loses s ↔ ∀ t, ZeckGame.Move s t → ZeckGame.Wins t :=
  ⟨fun h => by cases h with | intro h => exact h, fun h => .intro h⟩

/-- `Wins` and `Loses` of `ZeckGame.lean` agree with those of `ZeckendorfWinner.lean`.  Both
pairs satisfy the same recursive characterisation (`wins_iff`, `loses_iff`), and the converse of
the move relation is well founded. -/
theorem wins_loses_iff (s : ℕ →₀ ℕ) :
    (ZeckGame.Wins s ↔ ZeckendorfGame.Wins s) ∧
      (ZeckGame.Loses s ↔ ZeckendorfGame.Loses s) := by
  induction s using ZeckendorfGame.move_wellFounded.induction with
  | h s ih =>
    have hl : ZeckGame.Loses s ↔ ZeckendorfGame.Loses s := by
      rw [zeckGame_loses_iff, ZeckendorfGame.loses_iff, move_eq]
      exact forall_congr' fun t => forall_congr' fun ht => (ih t ht).1
    have hw : ZeckGame.Wins s ↔ ZeckendorfGame.Wins s := by
      rw [zeckGame_wins_iff, ZeckendorfGame.wins_iff, move_eq]
      exact exists_congr fun t => and_congr_right fun ht => (ih t ht).2
    exact ⟨hw, hl⟩

theorem wins_eq : ZeckGame.Wins = ZeckendorfGame.Wins := by
  funext s; exact propext (wins_loses_iff s).1

theorem loses_eq : ZeckGame.Loses = ZeckendorfGame.Loses := by
  funext s; exact propext (wins_loses_iff s).2

end Bridge

/-- Rewrites the definitions of this file into those of the proof modules. -/
local macro "bridge" : tactic =>
  `(tactic| simp only [Bridge.start_eq, Bridge.combine_eq, Bridge.split_eq, Bridge.move_eq,
      Bridge.terminal_eq, Bridge.zeckState_eq, Bridge.play_eq, Bridge.wins_eq, Bridge.loses_eq])

/-! ## The theorems -/

/-- **Every game terminates** (Theorem 3(c) of doi:10.5281/zenodo.24875611; part of Theorem 1.2 of
arXiv:1809.04881): there is no infinite sequence of moves, from any state. -/
theorem no_infinite_play : ¬ ∃ f : ℕ → State, ∀ k, Move (f k) (f (k + 1)) := by
  bridge
  exact ZeckendorfGame.no_infinite_play

/-- **The terminal state** (Theorem 4; part of Theorem 1.2 of arXiv:1809.04881): a state `t` reached
from `n` copies of `F₁` by any number of moves has no move if and only if it is the Zeckendorf
decomposition of `n`. -/
theorem terminal_iff_eq_zeckState (n : ℕ) (t : State)
    (h : Relation.ReflTransGen Move (start n) t) : Terminal t ↔ t = zeckState n := by
  revert h; bridge; intro h
  exact ZeckendorfGame.terminal_iff_eq_zeckState h

/-- **Combining moves** (Theorem 5(a)): every complete game on `n`, that is every sequence of `L`
moves from `n` copies of `F₁` to a terminal state, has exactly `n - Z(n)` combining moves. The
subtraction is that of natural numbers; `Z(n) ≤ n`. -/
theorem play_combine_count (L c n : ℕ) (t : State) (h : Play L c (start n) t)
    (ht : Terminal t) : c = n - (Nat.zeckendorf n).length := by
  revert h ht; bridge; intro h ht
  exact ZeckendorfGame.play_combine_count h ht

/-- **Lower bound for the length** (Theorem 5(b); part of Theorem 1.3 of arXiv:1809.04881): every
complete game on `n` has at least `n - Z(n)` moves. -/
theorem play_length_ge (L c n : ℕ) (t : State) (h : Play L c (start n) t)
    (ht : Terminal t) : n - (Nat.zeckendorf n).length ≤ L := by
  revert h ht; bridge; intro h ht
  exact ZeckendorfGame.play_length_ge h ht

/-- **The shortest game** (Theorem 5(c); part of Theorem 1.3 of arXiv:1809.04881): some complete
game on `n` has exactly `n - Z(n)` moves, all of them combining moves. -/
theorem exists_shortest_play (n : ℕ) :
    ∃ t, Play (n - (Nat.zeckendorf n).length) (n - (Nat.zeckendorf n).length) (start n) t ∧
      Terminal t := by
  bridge
  exact ZeckendorfGame.exists_shortest_play n

/-- **The second player wins** (Theorem 8; Theorem 1.7 of arXiv:1809.04881): for every `n > 2`,
the player about to move from `n` copies of `F₁`, who is Player 1, loses against best play; that
is, Player 2 has a winning strategy in the Zeckendorf game on `n`. -/
theorem player_two_wins (n : ℕ) (hn : 2 < n) : Loses (start n) := by
  bridge
  exact ZeckendorfGame.player_two_wins n hn

/-- **The case `n = 2`** (Theorem 8): Player 1 wins the Zeckendorf game on `2`. -/
theorem player_one_wins_two : Wins (start 2) := by
  bridge
  exact ZeckendorfGame.player_one_wins_two

end ZeckGame
