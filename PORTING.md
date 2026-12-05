# Port to Lean's module system

Source: https://github.com/QuantQJ/zeckendorf-game-lean at commit
`d2d4a896724b9b54caf6a0a77c1ed2aa484d82f7`, Lean `v4.35.0`, Mathlib `v4.35.0` (revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`). Lean and Mathlib versions are unchanged here.

## What was copied

| Source file | Lines in source | File here |
|---|---|---|
| `HarmonicCollapse.lean` | 323 | `HarmonicCollapse.lean` |
| `CollapseLength.lean` | 95 | `CollapseLength.lean` |
| `ZeckendorfGame.lean` | 531 | `ZeckendorfGame.lean` |
| `ZeckendorfWinner.lean` | 376 | `ZeckendorfWinner.lean` |

These four files are `ZeckendorfWinner.lean` and every project file it imports. The other Lean
files of the source repository (`HarmonicEncoding.lean`, `BergmanZPhi.lean`, `BergmanZPhiAdd.lean`,
`AxiomCheck.lean`) are not included; `Statements.lean` and `Verify.lean` are included in part, as
described below.

## Mechanical changes (by script, `verification/port.py`)

1. The leading comment of the file, if there is one, stays first. After it, a line `module` and a
   blank line are inserted.
2. Every `import X` becomes `public import X`.
3. A blank line and the line `@[expose] public section` are inserted after the last import.

Nothing else differs. Undoing these edits gives back each source file byte for byte
(`verification/port_check.py`, `verification/port_check.txt`). No declaration, statement, proof,
attribute, option, comment or docstring was edited, and no `private` modifier was added or removed.

## Non-mechanical changes

None in the ported files. The mechanical port compiled without further edits.

## Things a reader should know

- `@[expose] public section` makes every declaration of a file public and exposes every definition
  body, including helpers that a hand-written port might keep private. This was chosen because it
  changes no declaration.
- The header comments and docstrings of the ported files are those of the source. They describe the
  source files and may mention results or files that are not part of this repository.
- The `#print axioms` commands of the source are kept; their output is in `verification/build.log`.
- The source project's Lake configuration is replaced by the `lakefile.toml` of this repository;
  `lake-manifest.json` pins the same Mathlib revision and the same revisions of Mathlib's
  dependencies.

## New files (not in the source repository)

`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`,
`README.md`, `PORTING.md`, `.github/workflows/palomar-preflight.yml`, `verification/`, and new
versions of `Statements.lean` and `Verify.lean`:

- `Statements.lean` is lines 127-342 of the source `Statements.lean` (its Part 3, the game: all
  definitions and the 19 statements), unchanged, between a new header and the lines
  `namespace Statements`, `open Finset Real`, `end Statements` of the source. Parts 1, 2 and 4 of
  the source file (the collapse rule and base φ) are left out.
- `Verify.lean` contains lines 61-163 (the proofs that the definitions of `Statements.lean` agree
  with those of the proof modules) and lines 242-337 (the proofs of the 19 statements, each with
  `#print axioms`) of the source `Verify.lean`, unchanged. The macro `bridge` is the source's with
  the lemmas of the omitted parts removed from its list. Part C is new: it proves the seven
  compared statements from the theorems of `Solution.lean`.
- The definitions in `Challenge.lean` and `Solution.lean` are those of `Statements.lean` with
  rewritten docstrings, in the namespace `ZeckGame` (the proof modules use the namespace
  `ZeckendorfGame` for their own copies). The seven theorem statements are the bodies of
  `Statements.NoInfinitePlay`, `TerminalIffEqZeckState`, `PlayCombineCount`, `PlayLengthGe`,
  `ExistsShortestPlay`, `PlayerTwoWins` and `PlayerOneWinsTwo`, with the hypotheses written as
  arguments. The lemmas of `ZeckGame.Bridge` in `Solution.lean` are those of lines 63-163 of the
  source `Verify.lean` that concern the definitions used, with `ZeckGame` in place of `Statements`.

`LICENSE` is the Apache-2.0 text, as in the source repository.
