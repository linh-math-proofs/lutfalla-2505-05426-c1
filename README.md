# Recurrent sets of generalised Langton's ants can be horizontal strips

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Lutfalla has conjectured that for every non-trivial generalised Langton's ant $w$ and for every initial configuration $C$, the set $\Rec_{w,C}$ of cells that are visited infinitely often is empty or equal to $\Z^2$. We exhibit initial configurations for which $\Rec_{w,C}$ is a horizontal strip: $\Z\times\{0,1,2,3\}$ in the case of the ant $LLR$, and $\Z\times\{1,2\}$ in the case of the original ant $LR$. In both cases the ant oscillates between two receding frontiers and the proof proceeds by induction on the oscillation period, resting on a finite number of explicit finite calculations. In addition to the self-contained proof below, the refutation of the conjecture by the ant $LLR$ (from the stated configuration it never leaves four rows and returns to the cell $(0,0)$ infinitely often) is machine-checked in Lean 4 using only standard axioms; the determination of the full recurrent set for $LLR$ and the result for $LR$ are proved below but are not part of the formalization.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
