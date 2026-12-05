# Rules for working in this repository

* Every `.lean` file starts with `module` (after an optional comment) and stays under 10,000
  lines; split files well before that.
* `Challenge.lean` imports only Mathlib, stays under 1000 lines and 100 KiB, and changes only
  when a statement is wrong. After any change run `python3 scripts/sync-statement.py` and keep
  `TransitiveOperators/Main.lean` in step.
* `Solution.lean` and the development never import `Challenge`.
* No `sorry` in finished modules, no new `axiom`, no `native_decide`, no `implemented_by`,
  no `extern`, no `unsafe`. Only `propext`, `Quot.sound` and `Classical.choice` may appear in
  `#print axioms` of a target.
* Before a commit: `lake build TransitiveOperators Challenge Solution`,
  `python3 scripts/check-lean-sources.py`, `python3 scripts/sync-statement.py --check`.
* Stage only the files of the task at hand. Never commit tokens, credentials or files from
  `references/`, `scratch/` or `logs/`.
* Keep `PLAN.md` current: mark modules when they are finished and log progress.
