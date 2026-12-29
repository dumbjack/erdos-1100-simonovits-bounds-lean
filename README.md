# Erdős Problem #1100: Erdős–Simonovits Exponential Bounds for Consecutive Coprime Divisors

A Lean 4 formalization of the Erdős–Simonovits two-sided exponential bounds for the maximum number of consecutive coprime divisor pairs among squarefree integers with $k$ distinct prime factors (`Erdos1100.erdos_1100.variants.erdos_simonovits`), adapted from `google-deepmind/formal-conjectures`.

## 1. Mathematical Statement

For a positive integer $n$, let $1 = d_0 < d_1 < \dots < d_{\tau(n)-1} = n$ be its divisors in strictly increasing order, and let
$$\tau_\perp(n) = \#\{\, 0 \le i < \tau(n) - 1 \mid \gcd(d_i, d_{i+1}) = 1 \,\}$$
denote the number of consecutive divisor pairs that are coprime (with $\tau_\perp(0) = \tau_\perp(1) = 0$). For each integer $k \ge 0$, define
$$g(k) = \max \{\, \tau_\perp(n) \mid n \text{ is squarefree and } \omega(n) = k \,\},$$
where $\omega(n)$ is the number of distinct prime factors of $n$.

**Theorem (Erdős–Simonovits; see [Er81h, p. 173]).** There exists a constant $c > 0$ such that
$$(\sqrt{2} + o(1))^k < g(k) < (2 - c)^k.$$

In Lean 4 (`Challenge.lean` and `Solution.lean`), this is stated verbatim from upstream `FormalConjectures/ErdosProblems/1100.lean`:

```lean
theorem erdos_1100.variants.erdos_simonovits :
    (∀ r : ℝ, 0 ≤ r → r < Real.sqrt 2 → ∀ᶠ k : ℕ in atTop, r ^ k < (g k : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, (g k : ℝ) < (2 - c) ^ k
```

## 2. Background and Significance

The function $\tau_\perp(n)$ was introduced by Erdős and Hall [ErHa78] as part of a study of unconventional divisor-counting problems. Because any squarefree integer $n$ with $k$ prime factors has $2^k$ divisors, the trivial upper bound is $g(k) < 2^k$. On the other hand, $g(k) \ge k$ is easy (for instance, consecutive powers or small primes give at least linear growth), and Erdős [Er81h, p. 173] asked whether $g(k)$ grows faster than any polynomial in $k$—in fact, Erdős and Simonovits established exponential growth on both sides, $(\sqrt{2} + o(1))^k < g(k) < (2 - c)^k$ for some $c > 0$.

Later, Erdős and Tenenbaum [ErTe89] investigated $\tau_\perp(n)$ in greater depth, improving the upper bound on $g(k)$ and analyzing the typical and maximal orders of $\tau_\perp(n)$. Erdős Problem #1100 collects these results and open questions concerning the exact growth rate of $g(k)$ and $\tau_\perp(n)$.

## 3. Scope and Limitations

- **Formalized target:** This repository formalizes **only** the theorem `Erdos1100.erdos_1100.variants.erdos_simonovits` from `FormalConjectures/ErdosProblems/1100.lean`.
- **Not included:** The open main conjecture of Erdős Problem #1100 and the other variants in `1100.lean` (`eq_omega`, `erdos_hall`, `erdos_tenenbaum_g`, `erdos_tenenbaum_max`) are outside the scope of this repository.
- **Effective constants:** The proof establishes the lower bound $(\sqrt{2})^k \le g(k)$ for all $k \ge 2$ and the upper bound $g(k) < (19/10)^k$ (corresponding to $c = 1/10$) for all sufficiently large $k$; no attempt is made to optimize the upper-bound constant $c$.
- **Review status:** Mechanically checked in Lean 4 (`v4.36.0`) with zero `sorry`s in `Solution.lean` and only standard axioms; no independent human mathematical peer review is claimed.

## 4. Proof Overview

The proof in `Solution.lean` is self-contained over Mathlib and splits cleanly into two parts:

1. **Lower bound ($(\sqrt{2})^k \le g(k)$ for all $k \ge 2$):**
   - **Close primes from Euler's divergence:** Using Mathlib's `Nat.Primes.not_summable_one_div` ($\sum_p 1/p = \infty$), we prove that for every $N \ge 1$ there exist primes $N < p < q$ satisfying $q N < p (N + 1)$.
   - **Doubling recurrence $2 g(k) \le g(k + 2)$:** Given a squarefree witness $n$ with $\omega(n) = k$ and primes $n < p < q$ with $q n < p (n + 1)$, multiplying $n$ by $pq$ preserves every consecutive coprime divisor pair $(d_i, d_{i+1})$ of $n$ (in the range $< p$) and creates a disjoint set of consecutive coprime divisor pairs $(q d_i, p d_{i+1})$ of $npq$ (in the range $\ge q$). Thus $\tau_\perp(npq) \ge 2 \tau_\perp(n)$, yielding $g(k + 2) \ge 2 g(k)$.
   - **Base cases and induction:** Explicit witnesses $n = 6$ ($\tau_\perp(6) \ge 2 \implies g(2) \ge 2$) and $n = 30$ ($\tau_\perp(30) \ge 4 \implies g(3) \ge 4$) combine with the recurrence to give $(\sqrt{2})^k \le g(k)$ for all $k \ge 2$, whence $r^k < g(k)$ eventually for any $0 \le r < \sqrt{2}$.

2. **Upper bound ($g(k) < (19/10)^k$ eventually, i.e., $c = 1/10$):**
   - **Three injective prime-factor partitions:** For any squarefree $n$ with $\omega(n) = k$ and any index $i$ with $\gcd(d_i, d_{i+1}) = 1$, the product $d_i d_{i+1}$ divides $n$, and the prime-factor sets $A_i = \operatorname{pf}(d_i)$, $B_i = \operatorname{pf}(d_{i+1})$, and $U_i = \operatorname{pf}(n / (d_i d_{i+1}))$ partition $\operatorname{pf}(n)$. All three maps $i \mapsto A_i$, $i \mapsto B_i$, and $i \mapsto U_i$ are injective (for $U_i$, because $i < j$ implies $d_i d_{i+1} < d_j d_{j+1}$).
   - **Pigeonhole + binomial tail bound:** Since $|A_i| + |B_i| + |U_i| = k$, at least one of the three sets has cardinality $\le \lfloor k/3 \rfloor$, giving
     $$\tau_\perp(n) \le 3 \sum_{T \subseteq \operatorname{pf}(n),\, |T| \le \lfloor k/3 \rfloor} 1.$$
     Applying the weighted subset sum $\sum_{T \subseteq P} (1/2)^{|T|} = (3/2)^k$ yields $\tau_\perp(n) \le 3 \cdot 2^{\lfloor k/3 \rfloor} (3/2)^k$.
   - **Exponential comparison:** Because $27/4 = 6.75 < 6.859 = (19/10)^3$, we obtain $(g(k) : \mathbb{R}) < (19/10)^k$ for all sufficiently large $k$.

## 5. Formalization Contributions

- Formalizes the auxiliary prime-gap lemma `exists_close_primes` directly from Mathlib's `Nat.Primes.not_summable_one_div` without invoking the Prime Number Theorem.
- Develops a clean structural API for consecutive divisors `Nat.nth (· ∣ n)` under multiplication by a pair of large close primes (`tauPerp_mul_close_primes`, `two_mul_g_le_g_add_two`).
- Establishes the three-way prime-factor partition injection and elementary binomial-tail upper bound (`tauPerp_le_three_mul_small_subsets`, `g_lt_nineteen_tenths_pow_eventually`) in Lean 4 without external dependencies beyond Mathlib.

## 6. Relationship to Prior Work

- **Upstream statement:** Adapted from `google-deepmind/formal-conjectures`, file `FormalConjectures/ErdosProblems/1100.lean` (commit `132b443e49d2bd610a6479894f0ce7ac29a8964d`).
- **Related Palomar Registry entries on `1100.lean`:**
  - `PALOMAR-2026-12-04-000050` formalizes `Erdos1100.erdos_1100.variants.eq_omega`.
  - `PALOMAR-2026-12-14-000011` formalizes `Erdos1100.erdos_1100.variants.erdos_hall`, `Erdos1100.erdos_1100.variants.erdos_tenenbaum_g`, and `Erdos1100.erdos_1100.variants.erdos_tenenbaum_max`.
  - Neither entry covers `Erdos1100.erdos_1100.variants.erdos_simonovits`.

## 7. Upstream Alignment

| Target Declaration | Upstream File | Upstream Commit | Alignment Status |
|---|---|---|---|
| `Erdos1100.erdos_1100.variants.erdos_simonovits` | `FormalConjectures/ErdosProblems/1100.lean` | `132b443e49d2bd610a6479894f0ce7ac29a8964d` | `EXACT` |

`Challenge.lean` reproduces the upstream definitions (`Erdos1100.tauPerp`, `Erdos1100.g`) and theorem signature verbatim, with the proof replaced by `sorry` for comparator verification. `Solution.lean` defines the same declarations with a complete proof.

## 8. Verification

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **`sorry` count in `Solution.lean`:** `0`
- **Axioms used by `Erdos1100.erdos_1100.variants.erdos_simonovits`:** `propext`, `Classical.choice`, `Quot.sound` only
- **Comparator configuration (`comparator.json`):** Checks `Erdos1100.erdos_1100.variants.erdos_simonovits` between `Challenge` and `Solution` under `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`.
- **CI Preflight:** Configured with `.github/workflows/palomar-preflight.yml` running the official Palomar Submission preflight workflow.

## 9. Reproduction

```bash
git clone https://github.com/dumbjack/erdos-1100-simonovits-bounds-lean.git
cd erdos-1100-simonovits-bounds-lean
lake exe cache get
lake build Challenge Solution
```

To check the axioms of the proved theorem directly:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos1100.erdos_1100.variants.erdos_simonovits
EOF
```

## 10. Authorship and AI Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- **[Er81h]** P. Erdős, *Some problems and results on additive and multiplicative number theory*, Analytic Number Theory (Philadelphia, Pa., 1980), Lecture Notes in Math., vol. 899, Springer, 1981, pp. 171–182 (p. 173). [PDF](https://www.renyi.hu/~p_erdos/1981-33.pdf)
- **[ErHa78]** P. Erdős and R. R. Hall, *On some unconventional problems on the divisors of integers*, J. Austral. Math. Soc. Ser. A 25 (1978), 479–485. [PDF](https://www.renyi.hu/~p_erdos/1978-26.pdf)
- **[ErTe89]** P. Erdős and G. Tenenbaum, *Sur les fonctions arithmétiques liées aux diviseurs consécutifs*, J. Number Theory 31 (1989), 285–311. [PDF](https://www.renyi.hu/~p_erdos/1989-37.pdf)
- **Erdős Problems #1100:** https://www.erdosproblems.com/1100
- **Upstream formal statement:** https://github.com/google-deepmind/formal-conjectures/blob/132b443e49d2bd610a6479894f0ce7ac29a8964d/FormalConjectures/ErdosProblems/1100.lean

Licensed under the [Apache License 2.0](LICENSE).
