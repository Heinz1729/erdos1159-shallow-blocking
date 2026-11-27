# A universal bound for shallow blocking sets in finite projective planes

This five-page paper gives the proof of the universal bound, including its extension to uniform linear hypergraphs. The point-mass estimate, trimming argument and deterministic repair are all proved in the text. [Paper (PDF)](shallow-blocking.pdf) · [LaTeX source](shallow-blocking.tex) · [中文证明](../Universal-bound.zh.md)

## Reproduce the paper

From this directory, run pdfLaTeX twice with a TeX Live installation to resolve the theorem numbers and citations. The bibliography is included in the source.

~~~sh
pdflatex -halt-on-error -no-shell-escape shallow-blocking.tex
pdflatex -halt-on-error -no-shell-escape shallow-blocking.tex
~~~

The published PDF was built with TeX Live 2026. The repository's Lean instructions reproduce the mathematical result independently of the typesetting. [Lean verification](../../README.md#复核-lean-证明) · [Main theorem](../../lean/FullTheorem.lean#L45) · [Kernel replay](../../checks/Universal-bound-replay.txt)

## Submission status

This is a public pre-submission manuscript. Its presentation follows the research-article guidance of *Designs, Codes and Cryptography*, whose scope includes finite geometry. The PDF contains the abstract, keywords, MSC codes, numbered references, code availability and a statement describing the use of AI. [Journal scope](https://link.springer.com/journal/10623/aims-and-scope) · [Instructions for authors](https://link.springer.com/journal/10623/submission-guidelines)

The public copy omits the byline. For formal submission the responsible human author must approve the text, supply author names, affiliation or unaffiliated location and correspondence details, and confirm contributions, funding and competing interests.
