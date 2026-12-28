# Proof of Brualdi–Cao–Goldwasser Conjecture 1.2

Lean 4 proof of Conjecture 1.2 of R. A. Brualdi, L. Cao and J. L. Goldwasser,
[*Permutation forcing (0,1)-matrices*](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p201.pdf),
Australas. J. Combin. **95**(2) (2026), 201–213.

> Let 2 ≤ k ≤ n. Every n × n 12⋯k-permutation forcing (0,1)-matrix with nonzero permanent
> has at least n(k−2) − k(k−3)/2 zeros.

The bound is attained for all 2 ≤ k ≤ n, which is also proved. The statement is in
`Challenge.lean`, the proof in `Solution.lean` and `BCGConjecture/`.

Authors: Andreas Haberl, Jakob Stegerer, Tamás Nemes. The proof and the Lean code were
generated with AI (Claude), directed by the authors.
The proof has not yet been fully reviewed by a human.

Build: `lake exe cache get && lake build`. License: Apache-2.0.
