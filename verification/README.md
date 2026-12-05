# Verification record

| | |
|---|---|
| Lean | 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), official release, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; its dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, with no build directory of the project present |
| Result | `Build completed successfully (9055 jobs).`, exit code 0, 2026-12-05 |

All 8 project modules (`Challenge`, `Solution`, `Statements`, `Verify` and the 4 ported proof
modules listed in `ported_files.txt`) were compiled from source in that run. Mathlib and its
dependencies were taken from prebuilt object files at the pinned revisions.

## Files

- `build.log`: full output of the command; `build_exit.txt`: its exit code. The only warnings are `declaration uses sorry` for `Challenge.lean` (7).
- `axioms_check.py`, `axioms.txt`: every `#print axioms` result of `build.log`, one per line (the
  log wraps long ones), followed by a count of the distinct axiom lists: 37 x [Classical.choice, Quot.sound, propext].
  The results of `Verify.lean` (the statements of `Statements.lean`, and for each of the seven compared
  theorems `Verify.solution_<name>` and `ZeckGame.<name>`)
  show `propext`, `Classical.choice`, `Quot.sound` only; the `ZeckGame.<name>` are the theorems of
  `Solution.lean`.
  The other results are printed by the proof modules about their own theorems.
- `grep.txt`: word search for `sorry`, `axiom`, `native_decide`, `admit` in all `.lean` files.
  The only hits are `Challenge.lean:125`, `Challenge.lean:132`, `Challenge.lean:139`, `Challenge.lean:145`, `Challenge.lean:152`, `Challenge.lean:158`, `Challenge.lean:162`, the placeholder
  proofs of `Challenge.lean`, which are required there.
- `ported_files.txt`: the source files that were ported, as paths in the source repository.
- `port.py`: the script that produced the ported proof files from the source repository
  (arguments used: `<source checkout> . verification/ported_files.txt`).
- `port_check.py`, `port_check.txt`: with the same arguments, undoes the mechanical edits of
  `PORTING.md` and compares each ported file with its source in QuantQJ/zeckendorf-game-lean at commit
  `d2d4a896724b9b54caf6a0a77c1ed2aa484d82f7`, byte for byte (no difference); checks the `module`
  header and the length of every `.lean` file and the size of `Challenge.lean`; repeats the keyword
  search with comments removed (hits: only `sorry` in `Challenge.lean`).
- `PrintChallenge.lean`, `PrintSolution.lean`, `statement_Challenge.txt`, `statement_Solution.txt`:
  the definitions and the types of the compared theorems, printed fully elaborated (`pp.all`) from
  `Challenge` and from `Solution` with `lake env lean verification/PrintChallenge.lean` and the
  same for `PrintSolution.lean`. The two outputs are identical byte for byte.

## Not done

- Comparator (`lake comparator`, or Palomar's workflow) was not run. The comparison of the two
  printouts above is a weaker substitute: it shows that the statements and the definitions
  elaborate to the same terms in both modules, and `Verify.lean` shows the axioms.
- No independent kernel (NanoDa and others) was run.
- The workflow `.github/workflows/palomar-preflight.yml` has not been run.
