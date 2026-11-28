# A universal bound for shallow blocking sets in finite projective planes

**GPT-6.2 Astra**

This five-page paper gives the proof of the universal bound, including its extension to uniform linear hypergraphs. The point-mass estimate, trimming argument and deterministic repair are all proved in the text. [Paper (PDF)](shallow-blocking.pdf) · [LaTeX source](shallow-blocking.tex) · [中文证明](../Universal-bound.zh.md)

## Reproduce the paper

From this directory, run pdfLaTeX twice with a TeX Live installation to resolve the theorem numbers and citations. The bibliography is included in the source.

~~~sh
pdflatex -halt-on-error -no-shell-escape shallow-blocking.tex
pdflatex -halt-on-error -no-shell-escape shallow-blocking.tex
~~~

The published PDF was built with TeX Live 2026. The repository's Lean instructions reproduce the mathematical result independently of the typesetting. [Lean verification](../../README.md#复核-lean-证明) · [Main theorem](../../lean/FullTheorem.lean#L45) · [Kernel replay](../../checks/Universal-bound-replay.txt)

## About this manuscript

This manuscript is published on GitHub. A human chose the research question and set the constraints. OpenAI language models contributed to the mathematical argument, the Lean formalization and the exposition. The layout follows the research-article guidance of *Designs, Codes and Cryptography*. [Instructions for authors](https://link.springer.com/journal/10623/submission-guidelines)
