# Exact Odd-Order Maximum Spans of Interval Edge-Colorings

Companion artifact repository for **Justin Bronder**, *Exact Odd-Order Maximum Spans of Interval Edge-Colorings: An Infinite Obstruction Family, Complete Classification through $n = 36$, and Lean 4 Verification* (December 9, 2026), addressing the odd-order open problem of Yu-Chia Lin (`arXiv:2612.05310v1` [`math.CO`]).

## Main Results

Let $W(G)$ denote the maximum span of an interval edge-coloring of a finite simple graph $G$, let $M(n) := \max_{|V(G)| = n} W(G)$, and let $W^*(n) := 2n - 2 - \lceil n\mathcal{T}(1/n)\rceil$ be Lin's Takagi upper bound (`arXiv:2612.05310v1`, Theorems 1.1–1.2 and Lemma 3.6).

1. **Infinite Obstruction Family (Theorem 1.1):** For every integer $k \ge 2$ and $n = 3 \cdot 2^k - 1$ ($n = 11, 23, 47, 95, 191, \dots$),
   $$M(n) = W^*(n) - 1 = 6 \cdot 2^k - k - 7.$$
2. **Exact Classification through $n = 36$, plus $n = 45$ (Theorem 1.2):**
   - $M(n) = W^*(n)$ for $n \in \{15, 19, 27, 29, 31, 35\}$ via explicit simple-graph interval $W^*(n)$-colorings (`verifiers/witnesses_odd_colorings.json`, $1{,}921$ edges total).
   - $M(21) = 34 = W^*(21) - 1$ and $M(45) = 81 = W^*(45) - 1$ via exact zero-float branch-and-bound exclusions ($27$ and $534$ nodes respectively).
3. **Triple-Split Detachment Lemma (Theorem 1.4):** A two-way detachment sufficient construction yielding interval $(W(K_{2g}) + 2)$-colorings on $2g + 1$ vertices.

All six `SimpleGraph (Fin n)` witnesses (`theorem2_witnesses`, `theorem2_takagi_span`), the all-$k \ge 2$ infinite-family event-path exclusion against the untruncated real Takagi series (`theorem1_obstruction`), and the $561$-node proof-term finite exclusions (`obstruction_order21`, `obstruction_order45`) are formally verified in **Lean 4** (`v4.36.0`, Mathlib `fc4f59e5`) across $80$ modules with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` (see Table 2 of the manuscript for the exact `Events.EventPathData` interface to `arXiv:2612.05310v1`).

## Reproducing All Checks

### 1. Pure-stdlib zero-float Python verifier (Python 3.10+, no third-party packages)

```bash
python verifiers/verify_odd_interval_coloring.py
```

### 2. Lean 4 formal verification (`v4.36.0`, Mathlib `fc4f59e5`)

```bash
lake -d lean exe cache get
lake -d lean build Dec2026Bounds Verify
```

## Repository Layout

| Path | Contents |
| :--- | :--- |
| [`paper/odd_interval_coloring.pdf`](paper/odd_interval_coloring.pdf) | Compiled `amsart` manuscript (9 pages) |
| [`paper/odd_interval_coloring.tex`](paper/odd_interval_coloring.tex) | Self-contained LaTeX source |
| [`paper/odd_interval_coloring.md`](paper/odd_interval_coloring.md) | Markdown manuscript |
| [`lean/Dec2026Bounds/OddIntervalColoring.lean`](lean/Dec2026Bounds/OddIntervalColoring.lean) | Root Lean 4 formalization module (`80` files in `OddIntervalColoring/`) |
| [`lean/Verify.lean`](lean/Verify.lean) | `#guard_msgs in #print axioms` verification harness |
| [`verifiers/verify_odd_interval_coloring.py`](verifiers/verify_odd_interval_coloring.py) | Standalone stdlib exact rational/integer verifier + 4 negative controls |
| [`verifiers/witnesses_odd_colorings.json`](verifiers/witnesses_odd_colorings.json) | Explicit edge-colored simple-graph witnesses for $n \in \{15, 19, 27, 29, 31, 35\}$ |

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
