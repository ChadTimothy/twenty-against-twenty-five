# Twenty against twenty-five

Read `Twenty-Review.pdf` first. It gives the score table, proof, mixed-support classification, outcome quotient and one-counter algorithm for the normal-play partizan octal game 0.41 : 0.13. The claims under consideration come from [Liang, Problems 8.1 and 8.2](https://arxiv.org/pdf/2612.33204v1#page=19).

## Reproduction

Run `sh replay_twenty.sh` inside this directory with Lean 4.37.1 on the search path. This checks the thirteen Lean files in dependency order and invokes `leanchecker` after each build. The files depend only on Lean’s core library. Generated object files need no distribution. The saved output is `Twenty-replay.txt`.

Run `python3 verify_twenty.py` with Python 3.10 or later and assertions enabled. The expected output is `Twenty-check.txt`. The optional PDF rebuild uses `typst compile Twenty-Review.typ Twenty-Review.pdf`.

## Scope

Theorem `Twenty.outcomes` proves both turn outcomes by minimax on arbitrary positive heap lists. Theorems `Twenty.pair` and `Twenty.minimum` give the missed pair and the necessary size bound. Theorems `Twenty.criterion`, `Twenty.largest`, `Twenty.unique` and `Twenty.tail` concern all mixed supports. The theorem `Twenty.Machine.machine` proves the binary-word evaluator correct, counting a token as true and a delimiter as false. The decoder disregards empty runs and lists completed heaps in reverse order. The lemma `bounded_next` proves closure of finite control bounds. Sections 9–10 of the paper distinguish the mathematical arguments outside the Lean proof. This is an AI-generated research draft. Priority, prize eligibility and external review remain unverified.

## Review priorities

Start with `Twenty.properly_partial` in Classification41.lean. Read `Mixed` in Mixed41.lean against the source definition, then `Twenty.Digits.moves` against the octal code. The first check is about the scope of the claim, the second about what the formal game models. The kernel cannot decide whether a definition faithfully represents the question.

For the one-counter result, check the end-of-word convention in Machine41.lean. For the finite-state lower bound, inspect `short_error` in Nonregular41.lean. The word uses one bit per token and one separator between runs. The bound concerns recognition of second-player wins in this encoding.

The game-order interpretation in §6 uses the standard theorem that a short normal-play game has value zero exactly when the second player wins. The Lean development verifies the underlying starting-player tests. It does not formalize the full theory of short games.

## Provenance

AI systems developed the argument, wrote the exposition, generated Lean and Python code, and conducted internal audits. Lean checks the declarations. No human mathematical certification, external review, or claim of first discovery is represented. This review version adds five modules to the eight original modules. The original sources are unchanged. No third-party Lean package is required.
