# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session and of the
  sub-agents that proved and reviewed was Claude Opus 5.6 (`claude-opus-5-6`). Two sub-agents that read web pages used
  Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3, with the
  conventions of the collection. The choices that they leave open were made without questions to the maintainer: every
  result that the proofs cite is proved, the running time is a theorem about a program of a machine defined here, and each
  statement that fails as printed is refuted and stated in the closest correct form.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, all Claude Opus 5.6, checked the
  statements against the scan, compared the proofs, the numerical tables and the routes with the paper, and checked the
  report, with its findings and its account of the literature, against the scan and the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the scan of the paper, which has no TeX source, recomputed its examples, and wrote the inventory of
  its claims, the definitions, and the statements with the Challenge. A sub-agent compared the statements with the scan
  while the first proofs were written, and its corrections were applied.
- The main session proved the theorem of Hoffman and Wielandt, the results of Sections II to V, the counterexamples and the
  tables of the examples. A sub-agent proved the Hungarian method and its running time, on a machine adapted from
  [lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992).
- A sub-agent compared the proofs, the tables and the routes with the paper. Its findings showed that two entries of the
  tables (52) and (53), which had been taken for misprints, are right for another choice of the eigenvectors. They are
  proved as printed.
- The main session ran the audit of the axioms, the route check and Comparator, searched the literature, and wrote the report,
  the README and the metadata of the submission.
- A sub-agent checked the report and the README against the scan, the Lean code and the sources. It corrected two
  statements about the paper's criteria and perturbations, and found Schönemann (1968) and Klus and Sahai (2018). Its
  corrections were applied.

Figures, from the start (2026-12-26 08:26 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26 09:24 PST):

- Elapsed time: 1.0 h.
- Sub-agents: 7, at most 2 at once, with 0.6 h of work in all. One of them worked on a question outside the formalization.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 214 | 0.37 M | 1.17 M | 24 M |
| Sub-agents | 222 | 0.26 M | 1.30 M | 11 M |

- Model calls: Claude Opus 5.6, 115 by the main session and 72 by sub-agents; Claude Haiku 5.5, 6 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after
that commit: these credits, the metadata of the submission and the last checks.
