# Exact Odd-Order Maximum Spans of Interval Edge-Colorings: An Infinite Obstruction Family and Complete Classification through $n = 36$

**Target Reference:** Yu-Chia Lin, *The Takagi Function and the Maximum Span of Interval Edge-Colorings*, `arXiv:2612.05310v1` (`math.CO`, Dec 2026).

---

## 1. Preliminaries and Verbatim Open Problem

Recall from `arXiv:2612.05310`:
- An *interval $w$-coloring* of a finite simple graph $G$ is a proper edge-coloring using each color in $\{1, \dots, w\}$ at least once such that the colors incident to every nonisolated vertex form a contiguous integer interval.
- $W(G)$ denotes the maximum $w$ for which $G$ admits an interval $w$-coloring, and $M(n) = \max_{|V(G)|=n} W(G)$ over all $n$-vertex interval-colorable simple graphs with at least one edge.
- Let $\mathcal{T}(x) = \sum_{j=0}^{\infty} 2^{-j} \operatorname{dist}(2^j x, \mathbb{Z})$ be the Takagi function, $V_n(x) = \frac{n}{2}\mathcal{T}(x/n)$, $D(n) = \lceil n \mathcal{T}(1/n) \rceil = q + \mathbf{1}_{\{3\cdot 2^{q-2} < n < 2^q\}}$ ($q = \lceil \log_2 n \rceil$), and $W^*(n) = 2n - 2 - D(n)$.
- Theorem 1.1 & Theorem 1.2 of `arXiv:2612.05310` prove:
  - $W(G) \le W^*(n)$ for every $n$-vertex simple graph ($n \ge 2$).
  - $M(n) = W(K_n) = W^*(n)$ for every even $n \ge 2$.
  - $W^*(n) - 1 \le M(n) \le W^*(n)$ for every odd $n \ge 3$, with $M(n) = W^*(n)$ for $n = 2^j + 1$ and $n = 3\cdot 2^j + 1$ ($j \ge 1$).
  - Proposition 11.2 proves the single sporadic obstruction $M(11) = 15 = W^*(11) - 1$.
- Verbatim open problem (`arXiv:2612.05310`, Section 11, *Concluding perspective*; raw LaTeX `\W` is defined as `W^*` in the preamble):
  > *"Characterizing which odd orders satisfy $M(n)=W^*(n)$ (beginning at $n=15$), and determining the remaining non-divisible cases of $M_r(n)$, are natural directions for further work."*

### Summary of New Results

1. **Theorem 1 (Infinite Obstruction Family):** For every integer $k \ge 2$ and $n = 3 \cdot 2^k - 1$ ($n = 11, 23, 47, 95, 191, \dots$),
   $$M(n) = W^*(n) - 1 = 6 \cdot 2^k - k - 7.$$
2. **Theorem 2 (Complete Exact Classification for $n \le 36$, plus $n = 45$):**
   - $M(n) = W^*(n)$ for $n \in \{15, 19, 27, 29, 31, 35\}$ (explicit verified interval $W^*(n)$-colorings in `witnesses_odd_colorings.json`; in particular, $M(15) = 23 = W^*(15)$ resolves the first open odd order).
   - $M(21) = 34 = W^*(21) - 1$ and $M(45) = 81 = W^*(45) - 1$ (exact zero-float branch-and-bound proofs in `verify_odd_interval_coloring.py`, visiting 27 and 534 nodes respectively).
   - Combined with Theorem 1 ($n = 11, 23$) and `arXiv:2612.05310` Theorem 1.2 (all even $n$ and $n = 2^j+1, 3\cdot 2^j+1$), $M(n)$ is now completely determined for every integer $2 \le n \le 36$.
3. **Theorem 3 (Triple-Split Detachment Lemma):** A general sufficient condition in the pair-contracted multigraph $\mathcal{G}_g$ producing an interval $(W^*(2g)+2)$-coloring on $2g+1$ vertices via two-way detachment (illustrating a $+2$-over-$K_{2g}$ structural mechanism; Theorem 2 does not depend on Theorem 3 since each witness graph is verified directly).
4. **Lean 4.36.0 Formalization (`Dec2026Bounds.OddIntervalColoring`, Section 5):** All six `SimpleGraph (Fin n)` witnesses (`theorem2_witnesses`, `theorem2_takagi_span`), the all-$k \ge 2$ extremal event-path exclusion against the untruncated real Takagi series (`theorem1_obstruction`), and the 561-node proof-term finite replay for $n = 21$ and $n = 45$ (`obstruction_order21`, `obstruction_order45`) are formally verified in Lean 4 (`80` modules, `1,227` theorem declarations, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## 2. Proof of Theorem 1: $M(3 \cdot 2^k - 1) = W^*(3 \cdot 2^k - 1) - 1$ for All $k \ge 2$

Fix an integer $k \ge 2$, let $N = 3 \cdot 2^k$, and set $n = N - 1 = 3 \cdot 2^k - 1$. Then $q = \lceil \log_2 n \rceil = k + 2$ and $n < 3 \cdot 2^{q-2} = 3 \cdot 2^k$, so Lemma 3.6 of `arXiv:2612.05310v1` gives $D(n) = k + 2$ and $W^*(n) = 2n - 2 - (k + 2) = 6 \cdot 2^k - k - 6$. Since Theorem 1.2 of `arXiv:2612.05310v1` already gives $M(n) \ge W^*(n) - 1$, it suffices to show that no $n$-vertex simple graph $G$ admits an interval $W^*(n)$-coloring.

Suppose for contradiction that an $n$-vertex simple graph $G$ admits an interval $W^*(n)$-coloring. Because $D(n) = D(n - 1) = k + 2$ (as $n - 1 = 3\cdot 2^k - 2 > 2^{k+1}$ for $k \ge 2$), Lemma 3.6 gives $W^*(n') \le W^*(n - 1) = W^*(n) - 2 < W^*(n)$ for every $n' < n$. Hence $G$ has no isolated vertices, and the refined event path of [Lin, Lemma 2.1] satisfies $1 \le b_x \le \min(x, n - x)$ for all $1 \le x < n$, $b_0 = b_n = 0$, and $|b_{x+1} - b_x| \le 1$ ($0 \le x < n$).

Following Section 3 of `arXiv:2612.05310`, let $\delta_x = 2 - \lambda_x$, $C(x) = \sum_{y=1}^{n-1} \delta_y (x - y)_+ \in \mathbb{Z}$, $H = C(n)$, and $U(x) = \frac{x}{n} H - C(x)$. Then $U(0) = U(n) = 0$, $U(1) + U(n - 1) = D(n) = k + 2$, $\Delta_1 U(x) = \delta_x$, $\Delta_{b_x} U(x) \ge b_x$ ([Lin, Lemma 3.1]), and $U(x) \ge V_n(x)$ for all $0 \le x \le n$ ([Lin, Theorem 3.4]). Set $\alpha := \frac{k + 2}{2}$. Reversing colors ($t \mapsto W^*(n) + 1 - t$) reflects coordinates ($x \mapsto n - x$) and swaps $U(1)$ with $U(n - 1)$, so we may assume $U(1) \le \alpha$.

Put $\varepsilon := \alpha - U(1) \ge 0$, and define the two shifted potentials
$$Z(x) := U(x) + \varepsilon x = \alpha x - C(x), \qquad W(r) := Z(n - r) - Z(n) = U(n - r) - \varepsilon r = \alpha r - C_{\mathrm{rev}}(r)$$
for $0 \le x, r \le n$, where $C_{\mathrm{rev}}(r) = \sum_{s=1}^{r-1} \delta_{n-s}(r - s) \in \mathbb{Z}$. Both potentials satisfy:
1. $Z(0) = W(0) = 0$, $Z(1) = W(1) = \alpha$;
2. **Lattice congruence:** $Z(x) \equiv \alpha x \pmod 1$ and $W(r) \equiv \alpha r \pmod 1$ (since $C(x), C_{\mathrm{rev}}(r) \in \mathbb{Z}$), so every second difference $\Delta_b Z(x) = \Delta_b U(x) \in \mathbb{Z}$ and $\Delta_b W(r) = \Delta_b U(n - r) \in \mathbb{Z}$;
3. **Capacity bounds:** $\Delta_{b_x} Z(x) \ge b_x$ and $\Delta_{b_{n-r}} W(r) \ge b_{n-r}$;
4. **Pointwise lower bounds:** $Z(x) \ge V_n(x)$ and $W(r) \ge V_n(r) - \varepsilon r$.

For $k \in \{2, 3, 4, 5, 6\}$, all exact rational inequalities in Lemmas 2.1–2.5 below are verified explicitly in `verify_odd_interval_coloring.py` (with zero floating-point arithmetic; in fact $k = 2, 3, 4$ are also directly ruled out in $2, 1, 2$ branch-and-bound nodes). We prove the general bounds analytically for all $k \ge 2$ (noting where $k \ge 7$ simplifies edge cases already certified for $k \le 6$).

### Lemma 2.1 (Comparison Potential $V_N$ and Exact Second Differences)
For $N = 3 \cdot 2^k$ and every integer $x \ge 0$,
$$V_N(x) = \frac{1}{2} \sum_{t=0}^{k-1} 2^{-t} \operatorname{dist}(2^t x, N\mathbb{Z}) + \mathbf{1}_{\{3 \nmid x\}}.$$
Moreover:
1. $V_N(x) \equiv \alpha x \pmod 1$ for every $x \in \mathbb{Z}$.
2. $V_N(2^j) = 2^{j-1}(k + 2 - j)$ for $0 \le j \le k$, and $V_N(2^{k+1}) = 2^k$.
3. For all $1 \le j \le k$ and $0 \le s < j$, $\Delta_{2^s} V_N(2^j) = 2^s$.

*Proof.* From $\mathcal{T}(z) = \sum_{t=0}^{k-1} 2^{-t}\operatorname{dist}(2^t z, \mathbb{Z}) + 2^{-k}\mathcal{T}(2^k z)$ at $z = x/N$, we have $2^k z = x/3$, and $\mathcal{T}(x/3) = \frac{2}{3}\mathbf{1}_{\{3 \nmid x\}}$. Multiplying by $N/2 = 3\cdot 2^{k-1}$ yields the stated formula.
For (1), since $2^{t+1} \mid N$ for all $0 \le t \le k - 1$, $\operatorname{dist}(2^t x, N\mathbb{Z}) \equiv 2^t x \pmod{2^{t+1}}$, so $\frac{1}{2} 2^{-t}\operatorname{dist}(2^t x, N\mathbb{Z}) \equiv \frac{x}{2} \pmod 1$; summing over $0 \le t \le k - 1$ gives $V_N(x) \equiv \frac{k}{2} x \equiv \frac{k+2}{2} x = \alpha x \pmod 1$.
For (2), for $0 \le j \le k$, $\operatorname{dist}(2^t \cdot 2^j, N\mathbb{Z})$ equals $2^{t+j}$ for $0 \le t < k - j$ (contributing $\frac{1}{2} 2^j$ each, total $(k - j)2^{j-1}$) and equals $2^k$ for $k - j \le t \le k - 1$ (contributing $2^{k-1-t}$ each, total $2^j - 1$); adding $\mathbf{1}_{\{3 \nmid 2^j\}} = 1$ gives $2^{j-1}(k + 2 - j)$. Since $N - 2^{k+1} = 2^k$, $V_N(2^{k+1}) = V_N(2^k) = 2^k$.
For (3), let $d = j - s \ge 1$. For $t < k - j$, $2^t(2^j + 2^s) < 3\cdot 2^{k-1} = N/2$, so $\operatorname{dist}(2^t \cdot, N\mathbb{Z})$ is linear on $[2^j - 2^s, 2^j + 2^s]$. For $t = k - j + u$ with $0 \le u < d$, $2^t \cdot 2^j \bmod N$ is $2^k$ (even $u$) or $2\cdot 2^k$ (odd $u$), while $2^t \cdot 2^s = 2^{k - d + u} \le 2^{k-1}$, so $[2^t(2^j - 2^s), 2^t(2^j + 2^s)]$ lies completely in $[0, N/2]$ (even $u$) or $[N/2, N]$ (odd $u$), where $\operatorname{dist}(\cdot, N\mathbb{Z})$ is affine. Hence every $t < k - s$ contributes $0$ to $\Delta_{2^s} V_N(2^j)$. For $t = k - s, \dots, k - 1$, $2^t \cdot 2^j \equiv \pm 2^k \pmod N$, while among $y_- = 2^j - 2^s = 2^s(2^d - 1)$ and $y_+ = 2^j + 2^s = 2^s(2^d + 1)$, exactly one is divisible by $3$ (contributing $0$ to every term $t \ge k - s$ and $0$ to $\mathbf{1}_{\{3\nmid\cdot\}}$) and the other is not (contributing $2^k$ to every term $t \ge k - s$ and $1$ to $\mathbf{1}_{\{3\nmid\cdot\}}$). Thus
$$\Delta_{2^s} V_N(2^j) = \frac{1}{2} \sum_{t=k-s}^{k-1} 2^{-t}(2\cdot 2^k - 0 - 2^k) + (2 - 0 - 1) = \sum_{u=0}^{s-1} 2^u + 1 = 2^s. \qquad\square$$

### Lemma 2.2 (Uniform Takagi Gap Bound)
Define $g_k := 2^k - V_n(2^k)$. For every $k \ge 2$:
1. $V_n(2^j) = V_N(2^j) - 2^{j-k} g_k$ for $0 \le j \le k$, $V_n(2^{k+1}) = V_n(2^k - 1) = 2^k - 2 g_k$, and $\varepsilon \le \alpha - V_n(1) = 2^{-k} g_k$.
2. $g_k < \frac{19}{48}$ if $k \ge 2$ is even, and $g_k < \frac{3}{8}$ if $k \ge 3$ is odd.

*Proof.* For $0 \le x < n/2$, the functional equation $\mathcal{T}(z) = z + \frac{1}{2}\mathcal{T}(2z)$ yields $V_n(x) = \frac{x}{2} + \frac{1}{2} V_n(2x)$. Applying this inductively at $x = 2^j < n/2$ ($0 \le j \le k - 1$) gives $V_N(2^j) - V_n(2^j) = \frac{1}{2}(V_N(2^{j+1}) - V_n(2^{j+1})) = 2^{j-k} g_k$, and at $x = 2^k < n/2$ gives $V_n(2^k) = 2^{k-1} + \frac{1}{2} V_n(2^{k+1})$, whence $V_n(2^{k+1}) = 2 V_n(2^k) - 2^k = 2^k - 2 g_k$. At $j = 0$, $V_N(1) = \alpha$ gives $\varepsilon \le \alpha - V_n(1) = 2^{-k} g_k$.

For (2), let $\delta = \frac{1}{3n}$, so $\frac{2^k}{n} = \frac{1}{3} + \delta$. Set $R = \lfloor k/2 \rfloor$. For $0 \le r < R$, we have $2^{2r+1} \delta \le \frac{2^{k-1}}{3(3\cdot 2^k - 1)} < \frac{1}{6}$, so $\operatorname{dist}(2^{2r} \cdot \frac{2^k}{n}, \mathbb{Z}) = \frac{1}{3} + 2^{2r}\delta$ and $\operatorname{dist}(2^{2r+1} \cdot \frac{2^k}{n}, \mathbb{Z}) = \frac{1}{3} - 2^{2r+1}\delta$. The $\pm\delta$ terms cancel in every pair $(2r, 2r+1)$, leaving
$$\mathcal{T}\!\left(\frac{2^k}{n}\right) = \frac{2}{3}(1 - 4^{-R}) + 4^{-R}\mathcal{T}(t), \qquad t = \frac{1}{3} + \frac{4^R}{3n}.$$
Hence $g_k = 2^k - \frac{n}{2}\mathcal{T}(2^k/n) = \frac{1}{3} + \frac{n}{2} 4^{-R}(\frac{2}{3} - \mathcal{T}(t))$.
- **Even $k \ge 4$** ($4^R = 2^k$): $t = \frac{4\cdot 2^k - 1}{3(3\cdot 2^k - 1)} \in (\frac{4}{9}, \frac{21}{47}] \subset [\frac{7}{16}, \frac{9}{20}]$. On $[\frac{7}{16}, \frac{9}{20}]$, the first six terms $j = 0, \dots, 5$ of $\mathcal{T}(t)$ are $t$, $\frac{1}{2}(1-2t)$, $\frac{1}{4}(2-4t)$, $\frac{1}{8}(4-8t)$, $\frac{1}{16}(16t-7)$, $\frac{1}{32}(32t-14)$, whose sum is identically $\frac{5}{8}$ (with strictly positive tail since $t$ is non-dyadic). Thus $\mathcal{T}(t) > \frac{5}{8}$, giving $g_k < \frac{1}{3} + \frac{3}{2}(\frac{2}{3} - \frac{5}{8}) = \frac{19}{48}$. For $k = 2$, $g_2 = \frac{12}{31} < \frac{19}{48}$ directly.
- **Odd $k \ge 3$** ($4^R = 2^{k-1}$): $t = \frac{7\cdot 2^{k-1} - 1}{3(3\cdot 2^k - 1)} \in (\frac{7}{18}, \frac{9}{23}] \subset [\frac{3}{8}, \frac{2}{5}]$. The first four terms $j = 0, 1, 2, 3$ sum identically to $\frac{5}{8}$, and $u := 16t - 6 \in (\frac{2}{9}, \frac{6}{23}]$ satisfies $\operatorname{dist}(u, \mathbb{Z}) = u > \frac{2}{9}$ and $\operatorname{dist}(2u, \mathbb{Z}) \ge \min(\frac{4}{9}, 1 - \frac{12}{23}) = \frac{4}{9}$, so $\mathcal{T}(u) > \frac{2}{9} + \frac{1}{2}\cdot\frac{4}{9} = \frac{4}{9}$. Thus $\mathcal{T}(t) > \frac{5}{8} + \frac{1}{16}\cdot\frac{4}{9} = \frac{47}{72}$, giving $g_k < \frac{1}{3} + 3(\frac{2}{3} - \frac{47}{72}) = \frac{3}{8}$. $\square$

### Lemma 2.3 (Boros Separation for Non-Power-of-2 Steps)
For $1 \le c < 2^k$, set $\Phi_k(c) := c - \Delta_c V_n(2^k)$. By the quantitative Boros identity (Lemma 3.2 of `arXiv:2612.05310`),
$$\Phi_k(c) = \sum_{s=0}^{\infty} 2^{-s} \bigl(d_n(2^s c) - d_n(2^s \cdot 2^k)\bigr)_+, \qquad d_n(u) := \operatorname{dist}(u, n\mathbb{Z}).$$
For every $k \ge 2$ and every $1 \le c < 2^k$ that is **not** a power of $2$:
1. If $c$ is odd and $c \ne 3$, then $\Phi_k(c) > 2 g_k$.
2. If $c$ is even, then $\Phi_k(c) > 4 g_k$.

*Proof.* For $k \in \{2, 3, 4\}$, this holds by exact rational evaluation (`verify_odd_interval_coloring.py`). Assume $k \ge 5$. For every $0 \le s \le k - 1$, induction gives $2^{k+s} \equiv (-1)^s \frac{n + (-1)^s 2^s}{3} \pmod n$, whence
$$d_n(2^s \cdot 2^k) = 2^k + \frac{(-1)^s 2^s - 1}{3} \qquad (0 \le s \le k - 1).$$
Since $1 \le c < 2^k$ is not a power of $2$, there is a unique integer $r \ge 1$ with $2^k < u := 2^r c < 2^{k+1}$. Note $r \le k - 2$ for every $c \ge 5$ (and every even $c \ge 6$), and $d_n(u) = \min(u, 3\cdot 2^k - 1 - u)$.

- **Even $c$ (not a power of $2$):** Since $2^{r+1} \mid u$ and $2^k < u < 2^{k+1}$, we have $2^k + 2^{r+1} \le u \le 2^{k+1} - 2^{r+1}$, so $d_n(u) \ge 2^k + 2^{r+1} - 1$. Term $s = r$ alone gives:
  - If $r$ is odd: $2^{-r}(d_n(u) - d_n(2^{k+r})) \ge 2^{-r}\bigl(2^{r+1} - 1 + \frac{2^r + 1}{3}\bigr) = \frac{7}{3} - \frac{2}{3} 2^{-r} \ge 2 > 4 g_k$.
  - If $r \ge 4$ is even: $2^{-r}(d_n(u) - d_n(2^{k+r})) \ge \frac{5}{3} - \frac{2}{3} 2^{-r} \ge \frac{13}{8} = 1.625 > \frac{19}{12} > 4 g_k$.
  - If $r = 2$: the bound above gives $\ge \frac{3}{2}$, which already exceeds $4 g_k < \frac{3}{2}$ for all odd $k \ge 5$. For even $k \ge 6$: if $u \notin \{2^k + 8, 2^{k+1} - 8\}$, then $d_n(u) \ge 2^k + 15$, giving $2^{-2}(d_n(u) - d_n(2^{k+2})) \ge \frac{14}{4} = \frac{7}{2} > 4 g_k$. If $u = 2^k + 8$, then $d_n(u) = 2^k + 8$ gives $\frac{7}{4} > \frac{19}{12}$ at $s = 2$ alone! If $u = 2^{k+1} - 8$ ($c = 2^{k-1} - 2$), then $2^4 c = 2^{k+3} - 32 \equiv 2^{k+1} + 2 - 32 = 2^{k+1} - 30 \pmod n$, so $d_n(2^4 c) = 2^k + 29$, while $d_n(2^{k+4}) = 2^k + 5$; thus term $s = 4$ adds $\frac{24}{16} = \frac{3}{2}$, giving $\Phi_k(c) \ge \frac{3}{2} + \frac{3}{2} = 3 > 4 g_k$.

- **Odd $c \ge 5$:** Since $2^r \mid u$, we have $2^k + 2^r \le u \le 2^{k+1} - 2^r$, so $d_n(u) \ge 2^k + 2^r - 1$.
  - If $2^k + 2^{r+1} \le u \le 2^{k+1} - 2^{r+1}$, the calculation above gives $2^{-r}(d_n(u) - d_n(2^{k+r})) \ge \frac{3}{2} > \frac{19}{24} > 2 g_k$.
  - Otherwise $u \in \{2^k + 2^r, 2^{k+1} - 2^r\}$. If $r$ is odd, term $s = r$ gives $\ge 2^{-r}\bigl(2^r - 1 + \frac{2^r + 1}{3}\bigr) = \frac{4}{3} - \frac{2}{3} 2^{-r} \ge 1 > 2 g_k$. If $r \ge 2$ is even, term $s = r$ gives $\ge \frac{2}{3} - \frac{2}{3} 2^{-r} \ge \frac{1}{2}$. For $r + 2 \le k - 1$: $2^{r+2} c \equiv 2^k + 1 + 2^{r+2}$ (when $u = 2^k + 2^r$) or $2^{k+1} + 2 - 2^{r+2}$ (when $u = 2^{k+1} - 2^r$) modulo $n$, so $d_n(2^{r+2} c) \ge 2^k + 2^{r+2} - 3$ while $d_n(2^{k+r+2}) = 2^k + \frac{2^{r+2} - 1}{3}$; hence term $s = r + 2$ adds $\ge \frac{2}{3} - \frac{8}{3} 2^{-(r+2)} \ge \frac{1}{2}$, yielding $\Phi_k(c) \ge 1 > 2 g_k$. Finally, if $r = k - 2$ is even (so $k \ge 6$ is even and $c \in \{5, 7\}$): writing $2^k = 3m + 1$, we have $2^{2k} = m(3\cdot 2^k - 1) + m + 2^k \equiv \frac{4\cdot 2^k - 1}{3} \pmod n$ and hence $2^{2k+1} \equiv n - \frac{2^k - 1}{3} \pmod n$, giving $d_n(2^{2k+1}) = \frac{2^k - 1}{3}$.
    - For $c = 5$: term $s = k - 2$ gives $\frac{2}{3} + \frac{1}{3\cdot 2^{k-2}}$, and since $5\cdot 2^{k+1} = 3n + 2^k + 3$, $d_n(5\cdot 2^{k+1}) = 2^k + 3$, so term $s = k + 1$ adds $2^{-(k+1)}\frac{2\cdot 2^k + 10}{3} > \frac{1}{3}$, yielding $\Phi_k(5) > 1 > \frac{19}{24} > 2 g_k$.
    - For $c = 7$: term $s = k - 2$ gives $\frac{2}{3} - \frac{2}{3\cdot 2^{k-2}} \ge \frac{5}{8}$ (for $k \ge 6$), and since $7\cdot 2^{k+1} = 4n + 2^{k+1} + 4$, $d_n(7\cdot 2^{k+1}) = 2^k - 5$, so term $s = k + 1$ adds $2^{-(k+1)}\frac{2\cdot 2^k - 14}{3} \ge \frac{1}{3} - \frac{7}{192} = \frac{57}{192}$, yielding $\Phi_k(7) \ge \frac{5}{8} + \frac{57}{192} = \frac{177}{192} > \frac{19}{24} > 2 g_k$. $\square$

### Lemma 2.4 (Power-of-2 Steps via Exact Lattice Comparison against $V_N$)
Let $1 \le j \le k$ and $0 \le s < j$, and write $\{y_{\mathrm{div}}, y_{\mathrm{ndiv}}\} = \{2^j - 2^s, 2^j + 2^s\}$ with $3 \mid y_{\mathrm{div}}$ and $3 \nmid y_{\mathrm{ndiv}}$. For every $k \ge 2$:
1. $V_n(y_{\mathrm{div}}) > V_N(y_{\mathrm{div}})$ and $V_n(y_{\mathrm{ndiv}}) > V_N(y_{\mathrm{ndiv}}) - 1$.
2. If $j \le k - 1$, then $V_n(y_{\mathrm{ndiv}}) - \varepsilon y_{\mathrm{ndiv}} > V_N(y_{\mathrm{ndiv}}) - 1$; and unless $k$ is even and $(j, s) = (k - 1, 0)$, also $V_n(y_{\mathrm{div}}) - \varepsilon y_{\mathrm{div}} > V_N(y_{\mathrm{div}})$.

*Proof.* For $k \in \{2, \dots, 6\}$, all inequalities are verified directly in exact rational arithmetic (`verify_odd_interval_coloring.py`). Assume $k \ge 7$. Write $d = j - s \ge 1$ and decompose $V_n(y) - V_N(y) = H(y) + \operatorname{tail}(y) - \mathbf{1}_{\{3\nmid y\}}$, where
$$H(y) = \sum_{t=0}^{k-1} 2^{-(t+1)}\bigl(d_n(2^t y) - d_N(2^t y)\bigr), \qquad \operatorname{tail}(y) = \frac{n}{2^{k+1}} \mathcal{T}\!\left(\frac{2^k y}{n}\right).$$

**Part A ($y = y_{\mathrm{div}} = 2^j + (-1)^{d+1} 2^s$):**
Write $y_{\mathrm{div}} = 3\ell$ with $0 \le \ell < 2^k$. For each $0 \le t \le k - 1$, put $i := k - 1 - t$ (so $N = 3\cdot 2^k = 6\cdot 2^t \cdot 2^i$), decompose $\ell = 2^i(2q + p) + r$ with $p \in \{0, 1\}$, $0 \le r < 2^i$, and $0 \le q < 2^t$, and set $R := 3\cdot 2^t(2^i p + r)$. Then $2^t(3\ell) = q N + R = q(N - 1) + (R + q)$ with $R + q < N - 1$. When $p = 0$, $2(R + q) + 1 \le 6\cdot 2^t(2^i - 1) + 2^{t+1} \le N$ puts both remainders in the lower half of $[0, N]$, giving $d_n(2^t y_{\mathrm{div}}) - d_N(2^t y_{\mathrm{div}}) = (R + q) - R = +q$; when $p = 1$, $2R \ge 6\cdot 2^t \cdot 2^i = N$ puts both remainders in the upper half, giving $(N - 1 - R - q) - (N - R) = -(q + 1)$. Hence $d_n(2^t(3\ell)) - d_N(2^t(3\ell)) = \delta(\lfloor \ell / 2^i \rfloor)$, where $\delta(m) := m/2$ for $m$ even and $\delta(m) := -\lfloor m/2 \rfloor - 1$ for $m$ odd, so
$$2^{k+1} H(3\ell) = F(k, \ell) := \sum_{i=0}^{k-1} 2^{i+1} \delta\!\big(\lfloor \ell / 2^i \rfloor\big).$$
Separating the $i = 0$ term yields the binary digit recursion $F(k + 1, 2\ell) = 2 F(k, \ell) + 2\ell$ and $F(k + 1, 2\ell + 1) = 2 F(k, \ell) - 2\ell - 2$, whence $F(k + s, 2^s \ell) = 2^s\big(F(k, \ell) + s\ell\big)$ by induction on $s$. Define $E_0 := 0$ and $E_{m+1} := 4 E_m + 1 = 2(2 E_m) + 1$, so $3 E_m + 1 = 4^m$ and induction on $m$ gives $F(r + 2m + 2, E_{m+1}) = 2 F(r + 2m + 1, 2 E_m) - 4 E_m - 2 = 4 F(r + 2m, E_m) - 2 = -8 E_m - 2 = -2 E_{m+1}$ for every $r \ge 0$. Applying $F(k, \ell)$ to:
- $d = 2m$ even ($\ell = 2^s E_m$, $r = k - s - 2m \ge 0$): $F(k, 2^s E_m) = 2^s\big(F(r + 2m, E_m) + s E_m\big) = (s - 2) 2^s E_m = \frac{(s - 2) y_{\mathrm{div}}}{3}$;
- $d = 2m + 1$ odd ($\ell = 2^s(2 E_m + 1)$, $r = k - s - 2m - 1 \ge 0$): $F(k, \ell) = 2^s\big(F(r + 2m + 1, 2 E_m + 1) + s(2 E_m + 1)\big) = 2^s\big(2 F(r + 2m, E_m) - 2 E_m - 2 + s(2 E_m + 1)\big) = 2^s\big((s - 3)(2 E_m + 1) + 1\big) = \frac{(s - 3) y_{\mathrm{div}} + 3\cdot 2^s}{3}$.

Dividing by $2^{k+1}$ establishes the exact closed form (formally verified in Lean 4 as `PartA.head_even` and `PartA.head_odd`, and checked for all $k \le 10$ in `verify_odd_interval_coloring.py`):
$$H(y_{\mathrm{div}}) = \begin{cases} \dfrac{(s - 2) y_{\mathrm{div}}}{6 \cdot 2^k} & (d \text{ even}), \\[8pt] \dfrac{(s - 3) y_{\mathrm{div}} + 3\cdot 2^s}{6 \cdot 2^k} & (d \text{ odd}). \end{cases}$$
Since $3 \mid y_{\mathrm{div}}$, $\frac{2^k y_{\mathrm{div}}}{n} \equiv \frac{y_{\mathrm{div}}}{3n} \pmod 1$. Set $x := \frac{y_{\mathrm{div}}}{3n}$ and $u := 2^m x$. For $d = 3$ ($y_{\mathrm{div}} = 9\cdot 2^{j-3}$), the maximal index with $2^m x \le \frac{1}{2}$ is $m = k - j + 1$, where $2^{k-j+1} x = \frac{3\cdot 2^{k-2}}{n} < \frac{1}{2}$; applying the functional equation $\mathcal{T}(w) = w + \frac{1}{2}\mathcal{T}(2w)$ one further time gives the exact same display with $m = k - j + 2$ and $u = \frac{N}{2n} \in (\frac{1}{2}, \frac{3}{5})$, whose reflection $1 - u \in (\frac{2}{5}, \frac{1}{2})$ still satisfies $\mathcal{T}(u) = \mathcal{T}(1-u) \ge \frac{1}{2}$. For all $d \ge 2$ ($d \ne 3$), $m = k - j + 2$ directly places $u \in (\frac{1}{4}, \frac{1}{2}]$. On $[\frac{1}{4}, \frac{1}{2}]$, $\mathcal{T}(u) = \frac{1}{2} + \frac{1}{4}\mathcal{T}(4u) \ge \frac{1}{2} + \frac{1}{4}\operatorname{dist}(4u, \mathbb{Z}) \ge \frac{1}{2}$; on $[\frac{7}{16}, \frac{1}{2}]$ the first four terms give $\mathcal{T}(u) \ge \frac{3}{2} - 2u$; and on $[\frac{3}{8}, \frac{9}{20}]$ the first four terms (on $[\frac{3}{8}, \frac{7}{16}]$) and first six terms (on $[\frac{7}{16}, \frac{9}{20}]$) give $\mathcal{T}(u) \ge \frac{5}{8}$ (strictly at every non-dyadic $u$, including all rational $u$ with odd denominator $3n$). Using $\mathcal{T}(x) = m x + 2^{-m}\mathcal{T}(u)$:
- For $d = 1$ ($y_{\mathrm{div}} = 3\cdot 2^{j-1}$, $m = k - j + 1$): $H(y_{\mathrm{div}}) + \operatorname{tail}(y_{\mathrm{div}}) > \frac{(k - 2) 2^{j-1}}{2 \cdot 2^k} \ge \frac{5}{2} \frac{2^{j-1}}{2^k} > \frac{19}{48} \frac{y_{\mathrm{div}}}{2^k} > \varepsilon y_{\mathrm{div}}$.
- For $d \ge 2$: $\operatorname{tail}(y_{\mathrm{div}}) = \frac{(k - j + 2) y_{\mathrm{div}}}{6\cdot 2^k} + \frac{n \cdot 2^j}{8\cdot 4^k}\mathcal{T}(u)$.
  - Left side ($j \le k$): if $d$ is even, $H + \operatorname{tail} \ge \frac{(k - d) y_{\mathrm{div}}}{6\cdot 2^k} + \frac{n \cdot 2^j}{16\cdot 4^k} > 0$. If $d$ is odd and $d \le k - 1$, $k - d - 1 \ge 0$ gives $> 0$. If $d = k$ ($j = k, s = 0$, $k$ odd), $H = -\frac{1}{2}$ and $u = \frac{4(2^k + 1)}{3n} \in (\frac{4}{9}, \frac{9}{20})$ gives $\mathcal{T}(u) \ge \frac{5}{8}$, so $\operatorname{tail} \ge \frac{2^k+1}{3\cdot 2^k} + \frac{5n}{64\cdot 2^k} > \frac{1}{3} + \frac{5\cdot 2.99}{64} > 0.56 > \frac{1}{2}$.
  - Right side ($j \le k - 1$, subtracting $\varepsilon y_{\mathrm{div}} < \frac{19}{48}\frac{y_{\mathrm{div}}}{2^k}$ for even $k$ and $< \frac{3}{8}\frac{y_{\mathrm{div}}}{2^k}$ for odd $k$):
    - If $d$ is even and $k - d \ge 2$: $\frac{2}{6} + \frac{3}{16}\cdot\frac{n}{N} - \frac{19}{48} > \frac{1}{8} - \frac{1}{1000} > 0$.
    - If $d$ is even and $k - d = 1$ ($k$ odd, $j = k - 1, s = 0$): $u = \frac{8(2^{k-1}-1)}{3n} \in (\frac{3}{8}, \frac{4}{9})$ gives $\mathcal{T}(u) \ge \frac{5}{8}$, so $\frac{1}{6} + \frac{3}{8}\cdot\frac{5}{8}\cdot\frac{n}{N} - \frac{3}{8} > 0.02 > 0$.
    - If $d$ is odd and $k - d - 1 \ge 2$ (which covers all even $k$ since $d \ne k - 1$, and all odd $k$ with $d \le k - 4$): since $y_{\mathrm{div}} \le \frac{9}{8} 2^j$, $\frac{2}{6} + \frac{3}{16}\cdot\frac{8}{9}\cdot\frac{n}{N} - \frac{19}{48} = \frac{5}{48} - O(2^{-k}) > 0$.
    - If $d$ is odd and $k - d - 1 = 1$ ($k \ge 7$ odd, $d = k - 2 \ge 5$): $y_{\mathrm{div}} \le \frac{33}{32} 2^j$ and $u \le \frac{4(33/32) 2^7}{3\cdot 383} = \frac{528}{1149} < 0.4596$, so $\mathcal{T}(u) \ge \frac{3}{2} - 2u > 0.5808$, giving $\frac{1}{6} + \frac{3}{8}\cdot\frac{32}{33}\cdot\frac{383}{384}\cdot 0.5808 - \frac{3}{8} > 0.002 > 0$.

**Part B ($y = y_{\mathrm{ndiv}} = 2^j + (-1)^d 2^s$):**
Put $B = 2^k$. For $t \in [k - j, k - 1]$, write $2^t y_{\mathrm{ndiv}} = q_t N + e_t = q_t n + (e_t + q_t)$ with nearest-integer quotient $q_t \in \mathbb{Z}_{\ge 0}$ and signed remainder $e_t \in (-N/2, N/2]$. Since $y_{\mathrm{ndiv}} \le \frac{5}{4}B$ and $k \ge 7$, we have $q_t \le \frac{5}{24}B + \frac{1}{2} < \frac{B}{4}$. In the middle block $t \in [k-j, k-s-2]$, $2^{t+s} \le B/4$ keeps $|e_t| \in [\frac{3}{4}B, \frac{5}{4}B]$; at $t = k - s - 1$, $2^{k+d-1} + (-1)^d \frac{B}{2} \equiv (-1)^{d+1}\frac{B}{2} \pmod N$ gives $|e_t| = \frac{B}{2}$; and in the final block $t \in [k-s, k-1]$, $e_t = \pm B$ alternates sign. In every case $q_t < \min(|e_t|, N/2 - |e_t|)$, so $d_n(2^t y_{\mathrm{ndiv}}) - d_N(2^t y_{\mathrm{ndiv}})$ equals $+q_t$ when $e_t > 0$ and $-q_t$ when $e_t < 0$. Moreover, $e_t$ alternates sign at every step within each block: a positive-then-negative pair $(t, t+1)$ has $q_{t+1} = 2q_t + 1$ and weighted sum $2^{-(t+1)}q_t - 2^{-(t+2)}(2q_t + 1) = -2^{-(t+2)}$, while a negative-then-positive pair $(t, t+1)$ has $q_{t+1} = 2q_t - 1$ and weighted sum $-2^{-(t+1)}q_t + 2^{-(t+2)}(2q_t - 1) = -2^{-(t+2)}$. Pairing consecutive opposite-sign steps within each block (starting indices spaced by at least $2$), all pairs combined contribute at least $-\frac{1}{3\cdot 2^{k-j}}$; an odd-length middle block ($d$ odd) ends on the positive branch $e_{k-s-1} = +B/2 > 0$, so only a possible unpaired terminal negative branch at $t = k - 1$ can cost an additional magnitude $\le 2^{-k} q_{k-1} \le \frac{y_{\mathrm{ndiv}} + 2}{6\cdot 2^k} \le \frac{1}{4}$ (and $\le \frac{1}{8}$ when $j \le k - 1$). Thus $H(y_{\mathrm{ndiv}}) \ge -\frac{7}{12}$ for $j \le k$, and $H(y_{\mathrm{ndiv}}) \ge -\frac{7}{24}$ for $j \le k - 1$.
For the tail, $\frac{2^k y_{\mathrm{ndiv}}}{n} \equiv \frac{y_{\mathrm{ndiv}}}{3} + \frac{y_{\mathrm{ndiv}}}{3n} \pmod 1$ with $y_{\mathrm{ndiv}} \le \frac{5}{4} 2^j$.
- For $j \le k$: either $u \in (\frac{1}{3}, \frac{1}{2})$ (where $\mathcal{T}(u) \ge u + \frac{1}{2}(1-2u) = \frac{1}{2}$) or $z := 1 - u = \frac{1}{3} - \frac{y_{\mathrm{ndiv}}}{3n} \in (\frac{3}{16}, \frac{1}{3})$. On $[\frac{1}{4}, \frac{1}{3}]$, $\mathcal{T}(z) \ge z + \frac{1}{2}(1 - 2z) = \frac{1}{2}$; on $[\frac{3}{16}, \frac{1}{4}]$, writing $w = 1 - 4z \in [0, \frac{1}{4}]$ gives $\mathcal{T}(z) = \frac{1}{2} - \frac{w}{2} + \frac{1}{4}\mathcal{T}(w) \ge \frac{1}{2}$ since $\mathcal{T}(w) \ge w + \frac{1}{2}(2w) = 2w$ on $[0, \frac{1}{4}]$. Hence $\mathcal{T}(u) = \mathcal{T}(z) \ge \frac{1}{2}$ throughout, so $\operatorname{tail}(y_{\mathrm{ndiv}}) \ge \frac{n}{2^{k+2}} > 0.74$, giving $H + \operatorname{tail} - 1 > -\frac{7}{12} + 0.74 - 1 > -0.85 > -1$.
- For $j \le k - 1$: $y_{\mathrm{ndiv}} \le \frac{5}{8} 2^k$, so $z \ge \frac{1}{3} - \frac{5}{72} - O(2^{-k}) > \frac{1}{4}$ and $\mathcal{T}(u) \ge \frac{1}{2}$, giving $\operatorname{tail}(y_{\mathrm{ndiv}}) \ge \frac{n}{2^{k+2}} > 0.74$. Subtracting $\varepsilon y_{\mathrm{ndiv}} < \frac{19}{48}\cdot\frac{5}{8} < 0.25$ yields $H + \operatorname{tail} - 1 - \varepsilon y_{\mathrm{ndiv}} > -\frac{7}{24} + 0.74 - 1 - 0.25 > -0.81 > -1$. $\square$

### Lemma 2.5 (Doubling Chains and Window Contradiction)
1. **Left chain:** $Z(2^j) = V_N(2^j) = 2^{j-1}(k + 2 - j)$ for all $0 \le j \le k$, $b_{2^j} = 2^j$ for all $1 \le j \le k$, and $Z(2^{k+1}) = 2^k$.
2. **Right chain:** $W(2^j) = V_N(2^j) = 2^{j-1}(k + 2 - j)$ and $b_{n - 2^j} = 2^j$ for all $1 \le j \le k - 1$.

*Proof.* **Left chain** by induction on $j$: at $j = 0$, $Z(1) = \alpha = V_N(1)$. At $j = 1$, $b_1 = 1$ gives $Z(2) \le 2 Z(1) - 1 = k + 1 = V_N(2)$, while Lemma 2.2 gives $Z(2) \ge V_n(2) = V_N(2) - 2^{1-k} g_k > V_N(2) - 1$; by lattice congruence $Z(2) \equiv V_N(2) \pmod 1$, hence $Z(2) = V_N(2)$.
Suppose $Z(2^j) = V_N(2^j)$ for some $1 \le j \le k$. We show $b_{2^j} = 2^j$ by ruling out every $1 \le b < 2^j$:
- Put $c = 2^{k-j} b \in \{1, \dots, 2^k - 1\}$. By the functional equation for $V_n$ on $[0, 2^k]$ (since $2^j + b < 2^{j+1} \le 2^k < n/2$ for $j < k$), $b - \Delta_b V_n(2^j) = 2^{j-k}\Phi_k(c)$. Hence
  $$\Delta_b Z(2^j) - b \le (\Delta_b V_n(2^j) - b) + 2(Z(2^j) - V_n(2^j)) = 2^{j-k}\bigl(2 g_k - \Phi_k(c)\bigr).$$
- If $c$ is not a power of $2$ and $c \ne 3$, Lemma 2.3 gives $\Phi_k(c) > 2 g_k$, so $\Delta_b Z(2^j) < b$, contradicting $\Delta_{b_x} Z(x) \ge b_x$.
- If $c = 3$ (so $j = k$, $b = 3$): for even $k$, term $s = k - 1$ of $\Phi_k(3)$ gives $d_n(3\cdot 2^{k-1}) = 3\cdot 2^{k-1} - 1$ and $d_n(2^{2k-1}) = 2^k - \frac{2^{k-1}+1}{3}$, contributing $2^{-(k-1)}\bigl(\frac{2}{3} 2^k - \frac{2}{3}\bigr) = \frac{4}{3}(1 - 2^{-k}) \ge 1 > 2 g_k$. For odd $k \ge 3$, put $B = 2^k$ and $L = B/4$. Direct evaluation of $V_N$ gives $V_N(B - 3) = B - \frac{3}{2}$ and $V_N(B + 3) = B - \frac{1}{2}$, so $\Delta_3 V_N(B) = 2$. Moreover, for $y = B \pm 3$ (both $\equiv 2 \pmod 3$), the raw differences $d_n(2^t y) - d_N(2^t y)$ equal $\frac{(-1)^t 2^t - 1}{3}$ for $0 \le t \le k - 3$, and for $t = k - 2, k - 1$ equal $\frac{L - 2}{3}, -\frac{2L - 1}{3}$ (for $y = B - 3$) and $-\frac{L + 1}{3}, -\frac{2L + 2}{3}$ (for $y = B + 3$). Summing $2^{-(t+1)}(d_n - d_N)$ yields $H(B - 3) = -\frac{B - 2}{6B}$ and $H(B + 3) = -\frac{1}{2}$. For the tail, $\frac{B y}{n} \equiv \frac{2}{3} + \frac{y}{3n} \pmod 1$, so the reflected argument $z = \frac{1}{3} - \frac{y}{3n} \in (0, \frac{1}{3})$ is non-dyadic and its first two Takagi terms sum to $\min(2z, \frac{1}{2})$ (with strictly positive remaining tail). Hence $\operatorname{tail}(y) > \frac{n}{2B}\min(2z, \frac{1}{2}) = \min\!\left(\frac{n - y}{3B}, \frac{n}{4B}\right) \ge \frac{2B - 4}{3B} \ge \frac{1}{2}$ (for all odd $k \ge 3$). Thus $H(y) + \operatorname{tail}(y) - 1 > -1$ for both $y = B \pm 3$, so lattice congruence forces $Z(B \pm 3) \ge V_N(B \pm 3)$ and $\Delta_3 Z(B) \le 2 < 3$.
- If $c = 2^r$ (so $b = 2^s$, $0 \le s < j$): Lemma 2.4(1) + lattice congruence gives $Z(y_{\mathrm{div}}) \ge V_N(y_{\mathrm{div}}) + 1$ and $Z(y_{\mathrm{ndiv}}) \ge V_N(y_{\mathrm{ndiv}})$. By Lemma 2.1(3), $\Delta_{2^s} Z(2^j) \le \Delta_{2^s} V_N(2^j) - 1 = 2^s - 1 < 2^s$.
Thus $b_{2^j} = 2^j$ is forced, giving $Z(2^{j+1}) \le 2 Z(2^j) - 2^j = V_N(2^{j+1})$. By Lemma 2.2, $V_n(2^{j+1}) > V_N(2^{j+1}) - 1$ (since $2 g_k < 1$ even at $j = k$), so lattice congruence forces $Z(2^{j+1}) = V_N(2^{j+1})$, completing the induction through $j = k$.

**Right chain** by induction on $j = 0, \dots, k - 1$: $W(1) = \alpha = V_N(1)$ and $b_{n-1} = 1$ gives $W(2) \le V_N(2)$, while $W(2) \ge V_n(2) - 2\varepsilon \ge V_N(2) - 2^{2-k} g_k > V_N(2) - 1$, forcing $W(2) = V_N(2)$. Suppose $W(2^j) = V_N(2^j)$ for some $1 \le j \le k - 1$. For any $1 \le b < 2^j$, put $c = 2^{k-j} b$ (which is **even** since $j \le k - 1$):
$$\Delta_b W(2^j) - b \le 2 W(2^j) - (V_n(2^j - b) - \varepsilon(2^j - b)) - (V_n(2^j + b) - \varepsilon(2^j + b)) - b = 2^{j-k}\bigl(2 g_k + 2\cdot 2^k \varepsilon - \Phi_k(c)\bigr) \le 2^{j-k}\bigl(4 g_k - \Phi_k(c)\bigr).$$
- If $c$ is not a power of $2$, Lemma 2.3(2) gives $\Phi_k(c) > 4 g_k$, so $\Delta_b W(2^j) < b$.
- If $c$ is a power of $2$ ($b = 2^s$, $0 \le s < j$), Lemma 2.4(2) + Lemma 2.1(3) gives $\Delta_{2^s} W(2^j) \le 2^s - 1 < 2^s$ in all cases **except** when $k$ is even and $(j, s) = (k - 1, 0)$ (i.e., $r = 2^{k-1}, b = 1$).
- **Excluding $b_{n - r} = 1$ at $r = 2^{k-1}$ for even $k \ge 2$:** Write $A := W(r) = 3 \cdot 2^{k-2}$. Lemma 2.4(2) gives $W(r - 1) \ge V_N(r - 1) = A - 1$. At $r + 1$, Lemma 2.4(1) gives $V_n(r + 1) > V_N(r + 1) = A$ (since $3 \mid (r + 1)$ for even $k$), and Lemma 2.2 gives $\varepsilon(r + 1) \le 2^{-k} g_k (2^{k-1} + 1) < \frac{19}{48}(\frac{1}{2} + \frac{1}{4}) < 1$, so $W(r + 1) \ge V_n(r + 1) - \varepsilon(r + 1) > A - 1$ and lattice congruence forces $W(r + 1) \ge A$. Suppose $b_{n - r} = 1$. Then $\Delta_1 W(r) = 2A - W(r - 1) - W(r + 1) \ge 1$ forces $W(r + 1) = A$, and $|b_{n - (r+1)} - b_{n - r}| \le 1$ forces $b_{n - (r+1)} \in \{1, 2\}$. Next, at $r + 2 = 2^{k-1} + 2$: for $k \ge 4$, Lemma 2.4(2) at $(j, s) = (k - 1, 1)$ (where $3 \nmid (r + 2)$) gives $W(r + 2) \ge V_N(r + 2) = A + 1$; for $k = 2$, exact evaluation gives $V_{11}(4) - 4\varepsilon \ge \frac{112}{31} - 4\cdot\frac{3}{31} = \frac{100}{31} > 3$, so $W(4) \ge 4 = A + 1$ as well. Since $\Delta_1 W(r + 2) = 2 - \lambda_{n - r - 2} \le 2$, we obtain
  $$W(r + 3) \ge 2 W(r + 2) - W(r + 1) - 2 \ge 2(A + 1) - A - 2 = A.$$
  Therefore at $r + 1$:
  - $b = 1$: $\Delta_1 W(r + 1) = 2A - W(r) - W(r + 2) \le 2A - A - (A + 1) = -1 < 1$;
  - $b = 2$: $\Delta_2 W(r + 1) = 2A - W(r - 1) - W(r + 3) \le 2A - (A - 1) - A = 1 < 2$.
  Both contradict $\Delta_{b_{n-(r+1)}} W(r + 1) \ge b_{n-(r+1)}$. Hence $b_{n - 2^j} = 2^j$ for all $1 \le j \le k - 1$ (and $W(2^{j+1}) = V_N(2^{j+1})$ for $j < k - 1$ since $2^{j+2-k} g_k \le 2 g_k < 1$).

**Final Contradiction (Window Degree Inequality):**
Apply Theorem 11.1 of `arXiv:2612.05310` to the interval $[x, y]$ with $x = 2^k$ and $y = n - 2^{k-1} = 5\cdot 2^{k-1} - 1$. By Lemma 2.5, $b_x = 2^k$ and $b_y = 2^{k-1}$, so
$$y - x = 3\cdot 2^{k-1} - 1 < 3\cdot 2^{k-1} = b_x + b_y.$$
Hence Theorem 11.1 gives $\sum_{i=x}^y \lambda_i \le \Delta(G) \le n - 1 = 3\cdot 2^k - 2$. Since $y - x + 1 = 3\cdot 2^{k-1}$,
$$\sum_{i=x}^y \delta_i = 2(y - x + 1) - \sum_{i=x}^y \lambda_i \ge 3\cdot 2^k - (3\cdot 2^k - 2) = 2.$$
On the other hand, telescoping $\delta_i = \Delta_1 Z(i)$ and noting $Z(y) - Z(y + 1) = W(2^{k-1}) - W(2^{k-1} - 1)$ gives
$$\sum_{i=x}^y \delta_i = \bigl(Z(2^k) - Z(2^k - 1)\bigr) + \bigl(W(2^{k-1}) - W(2^{k-1} - 1)\bigr).$$
By Lemma 2.4 and lattice congruence:
- If $k$ is **even**: $3 \mid (2^k - 1)$ gives $Z(2^k - 1) \ge V_N(2^k - 1) + 1 = 2^k$, and $3 \nmid (2^{k-1} - 1)$ gives $W(2^{k-1} - 1) \ge V_N(2^{k-1} - 1) = 3\cdot 2^{k-2} - 1$. Thus the sum is $\le 0 + 1 = 1$.
- If $k$ is **odd**: $3 \nmid (2^k - 1)$ gives $Z(2^k - 1) \ge V_N(2^k - 1) = 2^k - \frac{1}{2}$, and $3 \mid (2^{k-1} - 1)$ gives $W(2^{k-1} - 1) \ge V_N(2^{k-1} - 1) + 1 = 3\cdot 2^{k-2} - \frac{1}{2}$. Thus the sum is $\le \frac{1}{2} + \frac{1}{2} = 1$.

In both parities we obtain $2 \le \sum_{i=x}^y \delta_i \le 1$, a contradiction. Therefore $M(3\cdot 2^k - 1) = W^*(3\cdot 2^k - 1) - 1$ for every $k \ge 2$. $\square$

---

## 3. Proof of Theorem 2: Complete Classification through $n = 36$ (and $n = 45$)

1. **Lower bounds $M(n) \ge W^*(n)$ for $n \in \{15, 19, 27, 29, 31, 35\}$:**
   Explicit edge-colored simple graphs on $\{0, \dots, n - 1\}$ using all colors in $\{1, \dots, W^*(n)\}$ are stored in `witnesses_odd_colorings.json` and independently verified by `verify_odd_interval_coloring.py` (exact integer check of simplicity, properness, full color surjectivity, and contiguous color spectrum at every vertex):
   - $n = 15$: $W^*(15) = 23$, $92$ edges.
   - $n = 19$: $W^*(19) = 31$, $147$ edges.
   - $n = 27$: $W^*(27) = 46$, $319$ edges.
   - $n = 29$: $W^*(29) = 50$, $374$ edges.
   - $n = 31$: $W^*(31) = 54$, $427$ edges.
   - $n = 35$: $W^*(35) = 62$, $562$ edges.
   Combined with Theorem 1.1 of `arXiv:2612.05310` ($W(G) \le W^*(n)$), this establishes $M(n) = W^*(n)$ for all six orders.

2. **Upper bounds $M(n) \le W^*(n) - 1$ for $n \in \{21, 45\}$ (and cross-checks for $n \in \{11, 23, 47\}$):**
   For any odd $n$ with $D(n) = D(n - 1)$, an interval $W^*(n)$-coloring on $n$ vertices has no isolated vertices (as $W^*(n') \le W^*(n - 1) = W^*(n) - 2$), hence gives integer sequences $(b_0, \dots, b_n)$ and $(C(0), \dots, C(n))$ satisfying:
   - $b_0 = b_n = 0$, $1 \le b_x \le \min(x, n - x)$ ($1 \le x < n$), $|b_{x+1} - b_x| \le 1$;
   - $C(0) = C(1) = 0$, $C(n) = H \in [\lceil n V_n(1) \rceil, \lfloor n D(n)/2 \rfloor]$ (by color-reversal symmetry), $C(n - 1) = H - D(n)$, and $-(n - 1)W^*(n) \le C(x) \le \lfloor \frac{x H}{n} - V_n(x) \rfloor$;
   - $C(x - 1) + C(x + 1) - 2 C(x) \le 2$ (nonnegativity of $\lambda_x$);
   - $C(x - b_x) + C(x + b_x) - 2 C(x) \ge b_x$ (triangular capacity);
   - $(C(y + 1) - C(y)) - (C(x) - C(x - 1)) \ge 2(y - x + 1) - \min(n - 1, y - x + b_x + b_y - 1)$ whenever $y - x < b_x + b_y$ (Theorem 11.1 of `arXiv:2612.05310`).
   Exhaustive zero-float interval propagation and branch-and-bound in `verify_odd_interval_coloring.py` proves this system has no integer solution for $n = 21$ ($H \in \{50, 51, 52\}$, 27 nodes total, $0.041\text{ s}$) and $n = 45$ ($H \in \{133, 134, 135\}$, 534 nodes total, $5.38\text{ s}$). Combined with `arXiv:2612.05310` Theorem 1.2 ($M(n) \ge W^*(n) - 1$), this proves $M(21) = 34$ and $M(45) = 81$.

### Complete Odd-Order Classification Table ($3 \le n \le 35$)

| $n$ | $D(n)$ | $W^*(n)$ | Exact $M(n)$ | Status / Source |
|---:|---:|---:|---:|---|
| 3, 5, 7, 9 | 2, 3, 4, 4 | 2, 5, 8, 12 | $W^*(n)$ | `arXiv:2612.05310` ($2^j+1, 3\cdot 2^j+1$) |
| **11** | 4 | 16 | **15** ($W^*-1$) | `arXiv:2612.05310` Prop. 11.2 & Theorem 1 ($k=2$) |
| 13 | 5 | 19 | 19 ($W^*$) | `arXiv:2612.05310` ($3\cdot 2^2+1$) |
| **15** | 5 | 23 | **23** ($W^*$) | **NEW** (92-edge witness; resolves first open case) |
| 17 | 5 | 27 | 27 ($W^*$) | `arXiv:2612.05310` ($2^4+1$) |
| **19** | 5 | 31 | **31** ($W^*$) | **NEW** (147-edge witness) |
| **21** | 5 | 35 | **34** ($W^*-1$) | **NEW** (exact zero-float proof, 27 nodes) |
| **23** | 5 | 39 | **38** ($W^*-1$) | **NEW** (Theorem 1, $k=3$; also 1-node exact proof) |
| 25 | 6 | 42 | 42 ($W^*$) | `arXiv:2612.05310` ($3\cdot 2^3+1$) |
| **27** | 6 | 46 | **46** ($W^*$) | **NEW** (319-edge witness) |
| **29** | 6 | 50 | **50** ($W^*$) | **NEW** (374-edge witness) |
| **31** | 6 | 54 | **54** ($W^*$) | **NEW** (427-edge witness) |
| 33 | 6 | 58 | 58 ($W^*$) | `arXiv:2612.05310` ($2^5+1$) |
| **35** | 6 | 62 | **62** ($W^*$) | **NEW** (562-edge witness) |

---

## 4. Proof of Theorem 3: Triple-Split Detachment Lemma

Let $g \ge 4$ and let $\mathcal{G}_g$ be the pair-contracted multigraph on $[0, g)$ from Section 4 of `arXiv:2612.05310` (4 parallel edges between every distinct pair, 1 loop of degree 2 at each vertex, so $\mathcal{G}_g$ is $(4g - 2)$-regular).

**Theorem 3 (Triple-Split Detachment Lemma).** *Suppose $\mathcal{G}_g$ admits an edge-disjoint packing of:*
1. *$r = R(g) = 2g - 2 - D(g)$ split spanning $2$-factors, ordered by nondecreasing cuts $1 = a_1 \le a_2 \le \dots \le a_r \le g - 1$ with $a_1 = 1$ and $a_2 \ge 2$;*
2. *a $2$-regular subgraph $M_L$ on $[0, g - 1)$;*
3. *a $2$-regular subgraph $M_R$ on $[2, g)$; and*
4. *a triangle $T$ on $\{0, 1, g - 1\}$ (one edge on each of $\{0,1\}, \{0,g-1\}, \{1,g-1\}$).*

*Then there exists a simple graph on $2g + 1$ vertices admitting an interval $(W(K_{2g}) + 2)$-coloring. In particular, whenever $D(2g + 1) = D(2g)$ (so $W^*(2g + 1) = W(K_{2g}) + 2$), we have $M(2g + 1) = W^*(2g + 1)$.*

*Proof.* Note first that $g \ge 4$ implies $D(g) \le g - 2$ and $r = 2g - 2 - D(g) \ge 4 \ge 2$, so $a_2$ is well-defined. Every vertex $v \in [0, g)$ has degree $2r + 4$ in the union of (1)–(4): vertices $0, 1$ receive $2$ from $M_L$ and $2$ from $T$; vertices $2, \dots, g - 2$ receive $2$ from $M_L$ and $2$ from $M_R$; vertex $g - 1$ receives $2$ from $M_R$ and $2$ from $T$. Since $g \ge 4$ implies $D(g) \ge 2$, we have $2r + 4 = 4g - 2D(g) \le 4g - 4 < 4g - 2$, so the residual multigraph of $\mathcal{G}_g$ is $2(D(g) - 1)$-regular. Orienting its Euler circuits and applying Hall's theorem (as in [Lin, Lemma 4.2]) decomposes the residual into $u := D(g) - 1 \ge 1$ spanning $2$-factors $U_1, \dots, U_u$ (where a split $2$-factor at cut $a$ is a $2$-regular spanning subgraph of $\mathcal{G}_g$ with no edge joining $[0, a)$ to $[a, g)$).

Now apply sequential two-way detachment ([Lin, Lemma 4.2]) to split each vertex $v \in [0, g)$ into a pair $P_v = \{2v + 1, 2v + 2\} \subseteq \{1, \dots, 2g\}$, treating the $r$ split $2$-factors, the $u$ residual $2$-factors, $M_L$, $M_R$, and $T$ as distinct color classes. At every vertex $v$ incident to a color class, that color class has degree $2$ at $v$, while each neighbor of $v$ has even multiplicity ($4$ if unsplit, $2$ if already split or a loop treated as a dedicated neighbor node of degree $2$). Hence the auxiliary color–neighbor bipartite multigraph at each step has all degrees even, and alternating $0/1$ along its Euler circuits separates the two half-edges of each loop across $P_v$ (turning the loop into the internal pair edge $(2v+1, 2v+2)$) and halves every neighbor multiplicity, detaching $\mathcal{G}_g$ into $K_{2g}$ on $\{1, \dots, 2g\}$ such that:
- each split $2$-factor at cut $a_i$ detaches into a split $1$-factor of $K_{2g}$ on $\{1,\dots,2a_i\} \sqcup \{2a_i+1,\dots,2g\}$;
- $U_1, \dots, U_u$ detach into $u$ full $1$-factors of $K_{2g}$;
- $M_L$ detaches into a perfect matching on $\{1, \dots, 2g - 2\}$;
- $M_R$ detaches into a perfect matching on $\{5, \dots, 2g\}$;
- $T$ detaches into a matching of $3$ pairwise vertex-disjoint edges joining $P_0$–$P_1$, $P_0$–$P_{g-1}$, and $P_1$–$P_{g-1}$. Relabeling within each of $P_0, P_1, P_{g-1}$ (which preserves every cut), we may assume these three edges are $(1, 3)$, $(2, 2g)$, and $(4, 2g - 1)$.

Delete the two edges $(2, 2g)$ and $(4, 2g - 1)$ from $K_{2g}$, add a new vertex $0$ with edges $(0, 1), (0, 2), (0, 3)$, and assign consecutive colors $1, \dots, w$ (with $w = 2r + u + 4 = 2g + 1 + r = W(K_{2g}) + 2$) in the following order:
- Color $1$: $\{(0, 1)\}$ (active set $\{0, 1\}$);
- Color $2$: prefix of cut-$a_1$ split factor (which is $\{(1, 2)\}$) together with $(0, 3)$ (active set $\{0, 1, 2, 3\}$);
- Color $3$: $\{(0, 2), (1, 3)\}$ (active set $\{0, 1, 2, 3\}$);
- Colors $4, \dots, r + 2$: prefixes of the remaining $r - 1$ split factors in nondecreasing cut order $a_2 \le \dots \le a_r$ (active sets $\{1, \dots, 2a_i\}$, all containing $\{1, 2, 3, 4\}$ since $a_2 \ge 2$);
- Color $r + 3$: $M_L$ (active set $\{1, \dots, 2g - 2\}$);
- Colors $r + 4, \dots, r + 3 + u$: full $1$-factors $U_1, \dots, U_u$ (active set $\{1, \dots, 2g\}$);
- Color $r + 4 + u$: suffix of cut-$a_1$ split factor (active set $\{3, \dots, 2g\}$);
- Next colors: suffixes of all split factors with $a_i = 2$, followed immediately by $M_R$ (all with active set $\{5, \dots, 2g\}$), followed by suffixes of split factors with $a_i \ge 3$ in nondecreasing cut order.

Every color class is a nonempty matching and all edges are pairwise distinct. Vertex $0$ appears exclusively in colors $1, 2, 3$ (interval $[1, 3]$) and exits as vertex $4$ enters between colors $3$ and $4$. On the old vertices $\{1, \dots, 2g\}$, treating $M_L$ as a prefix of cut $g - 1$ and $M_R$ as a suffix of cut $2$ shows that the active sets restricted to $\{1, \dots, 2g\}$ grow monotonically up to the full $1$-factors $U_1, \dots, U_u$ and shrink monotonically thereafter. Hence every vertex receives a contiguous interval of colors: vertex $0$ has $[1, 3]$, vertex $1$ has $[1, r + 3 + u]$, vertex $2$ has $[2, r + 3 + u]$, vertex $3$ has $[2, r + 4 + u]$, vertex $4$ has $[4, r + 4 + u]$; each pair $P_v$ ($2 \le v \le g - 2$) enters at the first prefix of cut $\ge v + 1$ (which exists and is at latest $M_L$) and remains active continuously through $U_1, \dots, U_u$ until the last suffix of cut $\le v$ (which exists and is at earliest $M_R$); and $P_{g - 1}$ enters at $U_1$ and remains active continuously until color $w$. Thus the coloring is an interval $(W(K_{2g}) + 2)$-coloring on $2g + 1$ vertices. $\square$

---

## 5. Lean 4.36.0 Formal Verification (`Dec2026Bounds.OddIntervalColoring`)

The new graph witnesses and event-path obstructions in Theorems 1 and 2 have been formally verified in Lean `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) under `lean/Dec2026Bounds/OddIntervalColoring.lean` (`80` Lean files, `1,227` theorem declarations, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms; top-level `#guard_msgs in #print axioms` audit integrated in `lean/Verify.lean`):

1. **Certified Simple-Graph Witnesses (`Witness.lean`, `WitnessExamples.lean`, `Span.lean`):**
   - `theorem2_witnesses` and `theorem2_takagi_span` construct `SimpleGraph (Fin n)` instances (`1,921` undirected colored edges total across $n \in \{15, 19, 27, 29, 31, 35\}$) and prove symmetry, properness, color surjectivity onto $\{1, \dots, w\}$, and `Finset.Icc` spectrum contiguity at every nonisolated vertex, matching both the closed-form `spanBenchmark n` and the infinite-series ceiling $2n - 2 - \lceil n\mathcal{T}(1/n)\rceil$ (`takagiSpan n`).
2. **All-$k \ge 2$ Infinite Obstruction Family (`Potential.lean`, `Boros.lean`, `PartA.lean`, `PartB.lean`, `TheoremOne.lean`):**
   - `Potential.takagi` defines the untruncated real Takagi series $\sum'_{t \ge 0} 2^{-t} |2^t x - \mathrm{round}(2^t x)|$.
   - `theorem1_obstruction (k : ℕ) (hk : 2 ≤ k) (E : FamilyPath k) : False` excludes any event path satisfying Lin's refined event-path, triangular-capacity, pointwise Takagi lower-bound, and window degree constraints (`Events.EventPathData`, matching Sections 2, 3, and 11 of `arXiv:2612.05310`) at candidate span $W^*(3\cdot 2^k - 1) = 6\cdot 2^k - k - 6$.
3. **Finite Proof-Term Replay for $n = 21$ and $n = 45$ (`FiniteReplay.lean`, `Obstruction21.lean`, `Obstruction45.lean`):**
   - `obstruction_order21` (`27` search nodes across oriented total heights $H \in \{50, 51, 52\}$) and `obstruction_order45` (`534` search nodes across $H \in \{133, 134, 135\}$) replay every propagation and branch step as kernel-checked Lean proof terms (`0 native_decide`), proving inconsistency of `EventPathData 21 3 (V 21)` (candidate span $35$) and `EventPathData 45 4 (V 45)` (candidate span $82$).
   - *Interface boundary:* Converting `theorem2_witnesses` into $M(n) = W^*(n)$ uses Lin's universal upper bound (`arXiv:2612.05310`, Theorem 1.1), and converting `theorem1_obstruction` / `obstruction_order21` / `obstruction_order45` into $M(n) = W^*(n) - 1$ uses Lin's graph-to-event-path construction and odd-order lower bound (`arXiv:2612.05310`, Lemma 2.1, Theorem 3.4, Theorem 1.2, and Theorem 11.1).
