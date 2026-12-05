# The Zeckendorf game

Lean 4 / Mathlib proofs of theorems on the two-player Zeckendorf game of P. Baird-Smith,
A. Epstein, K. Flint and S. J. Miller ([arXiv:1809.04881](https://arxiv.org/abs/1809.04881)).

The game is played on a finite unordered list of Fibonacci numbers, with F₁ = 1, F₂ = 2,
Fᵢ₊₁ = Fᵢ + Fᵢ₋₁. The game on n starts from n copies of F₁. A move replaces Fᵢ₋₁, Fᵢ by Fᵢ₊₁, or
F₁, F₁ by F₂ (combining moves), or F₂, F₂ by F₁, F₃, or Fᵢ, Fᵢ by Fᵢ₋₂, Fᵢ₊₁ for i ≥ 3 (splitting
moves). The players alternate, and the player who makes the last move wins. Z(n) is the number of
terms of the Zeckendorf decomposition of n.

| Theorem | Statement | In arXiv:1809.04881 |
|---|---|---|
| `ZeckGame.no_infinite_play` | There is no infinite sequence of moves. | Theorem 1.2 |
| `ZeckGame.terminal_iff_eq_zeckState` | A state reached from n copies of F₁ has no move if and only if it is the Zeckendorf decomposition of n. | Theorem 1.2 |
| `ZeckGame.play_combine_count` | Every complete game on n has exactly n − Z(n) combining moves. | |
| `ZeckGame.play_length_ge` | Every complete game on n has at least n − Z(n) moves. | Theorem 1.3 |
| `ZeckGame.exists_shortest_play` | Some complete game on n has exactly n − Z(n) moves. | Theorem 1.3 |
| `ZeckGame.player_two_wins` | For every n > 2 the second player has a winning strategy. | Theorem 1.7 |
| `ZeckGame.player_one_wins_two` | For n = 2 the first player wins. | |

The statements in this form are Theorems 3, 4, 5 and 8 of James Campbell Ross Stuart Kerr, *The
Zeckendorf game in Lean: termination, game length, and the second player's win*, Zenodo, 2026,
[doi:10.5281/zenodo.24875611](https://doi.org/10.5281/zenodo.24875611), a note that describes this
development; it is not refereed. According to that note, the count of combining moves is stated
as Theorem 1.3 of Cheigh et al., *Towards the Gaussianity of Random Zeckendorf Games*,
arXiv:2210.11038.

These are known theorems; this repository contains Lean proofs of them. The bounds for the longest
game and the results on random games are not addressed.

## Other formal proofs

- [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Combinatorics/ImpartialGame/ZeckendorfGame.lean),
  `PaperLib/Combinatorics/ImpartialGame/ZeckendorfGame.lean` (Lean 4), formalizes the same game
  and proves termination, the terminal configuration theorem and the theorem that the second
  player wins exactly when n ≠ 2 (`zeckendorfDigraph_wellFounded_flip`,
  `zeckendorfDigraph_terminal_eq_zeckendorfBoard`,
  `zeckendorfDigraph_single_zero_isPPosition_iff`). That file was committed on 2026-12-04, before
  the first commit of the source of this repository (2026-12-05). The two developments are
  independent, and their statements have not been compared in Lean.
- [google-deepmind/formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025/tree/bfaa4f13b7518d350b03f1062732c77e95c9d9bc/arxiv/2508.20222),
  folder `arxiv/2508.20222` (Lean 4, *The Ordered Zeckendorf Game*): its module
  `ClassicalGame.lean` proves that the shortest game of the classical game has n − Z(n) moves
  (`classical_shortest_game_length`). It predates this work.
- [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/36883427dda06ca3477b92055a5ee39b6b5485b3/MathlibExt/Combinatorics/AcceleratedZeckendorfGame.lean)
  (Lean 4) formalizes the accelerated Zeckendorf game, a variant.
- Mathlib's `Nat.zeckendorf` (`Mathlib/Data/Nat/Fib/Zeckendorf.lean`) is Zeckendorf's theorem and
  is used here.

## Files

- `Challenge.lean`: the definitions and the seven statements, with `sorry` in place of the proofs. Imports only Mathlib.
- `Solution.lean`: the same text with the proofs, which use the proof modules.
- `HarmonicCollapse.lean`, `CollapseLength.lean`, `ZeckendorfGame.lean`, `ZeckendorfWinner.lean`: the
  proofs, ported to Lean's module system from the files of the same names of
  [QuantQJ/zeckendorf-game-lean](https://github.com/QuantQJ/zeckendorf-game-lean/tree/d2d4a896724b9b54caf6a0a77c1ed2aa484d82f7)
  with no change to statements or proofs (`PORTING.md`).
- `Statements.lean`: the definitions and 19 statements about the game as `Prop`s, importing only
  Mathlib, with no proofs: the seven above and twelve more (invariance of the sum, the decreasing
  potential, determinacy and others).
- `Verify.lean`: proves the statements of `Statements.lean` from the proof modules, proves the
  seven compared ones also from `Solution.lean`, and prints the axioms.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata. `formalization.yaml` lists the
  differences between the Lean statements and the wording of the papers (`fidelity.divergences`).
- `verification/`: record of the local build and checks.

## Building

Lean 4.35.0 (`lean-toolchain`), Mathlib v4.35.0 (`lake-manifest.json`, revision
56a005855ea17e0b0958f73ec801ae140b0a1679); no other dependency.

    lake exe cache get
    lake build

Axioms of each of the seven theorems: `propext`, `Classical.choice`, `Quot.sound`.

## How this was made

The Lean proof was written by AI coding agents directed by the author, James Campbell Ross Stuart Kerr, and compiled
locally. It has not been reviewed by a third party.

## Licence

Apache-2.0 (`LICENSE`).
