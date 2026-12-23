# Nine-state continuation (Volume II extract)

**Research draft, source edition.** This is the receiver chapter of *Recovery, Realization, and the Cost of Distinction*, Jason Gray (assisted by OpenAI Astra). It is extracted from Volume II without the surrounding unrelated chapters. No proof steps are changed. The original theorem numbers are retained and the companion reader is the preceding [native-dimension manuscript](../native-dimension/How-Small-Can-an-Undecidable-Receiver-Be.pdf).

- [Receiver chapter](parts/receivers.tex): model, corrected nineteen-state reduction and eleven-label construction.
- [Later nine-state theorem and raw-response clock lower bound](parts/nine.tex): Theorem 4.4 gives nine native labels with twelve controls, rank at most nineteen, uniform prior, and all words feasible. Theorem 4.4 is separate from the restricted raw-response lower bound.
- [Eleven-state checker](checks/receivers.py), [nine-state checker](checks/nine.py), and the [recorded eleven-state](evidence/receivers.txt) and [nine-state](evidence/nine.txt) outputs.

The standalone wrapper [Receiver-Chapter.tex](Receiver-Chapter.tex) uses the source's mathematical preamble; compile twice from this directory with `pdflatex Receiver-Chapter.tex` or Tectonic. Because this is a chapter-only publication, a rebuilt extracted PDF is not included. The exact private volume source has been retained; version snapshot `5a0e2c706b2da6f1413477364ae533e7dff721fe`. The included original chapter files are unchanged and some historical provenance references still point to their original private repository paths.

The finite checks do not replace the written general reduction, external infinite correspondence input, or inherited three-state theorem.
