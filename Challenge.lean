module

public import Mathlib

/-!
# Erdős Problem 1100: Erdős–Simonovits Exponential Bounds for Consecutive Coprime Divisors

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/132b443e49d2bd610a6479894f0ce7ac29a8964d/FormalConjectures/ErdosProblems/1100.lean
-/

@[expose] public section

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

/-- $g(k)$ is the maximum of $\tau_\perp(n)$ over the squarefree $n$ with $\omega(n)=k$. The set of
values is nonempty (take $n$ a product of $k$ distinct primes) and bounded by $2^k$, because
$\tau_\perp(n)<\tau(n)=2^k$, so `sSup` is a true maximum. -/
noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}

/--
Erdős and Simonovits (see [Er81h, p. 173]) proved
$$(2^{1/2}+o(1))^k < g(k) < (2-c)^k$$
for some constant $c>0$. We write the lower bound as: every fixed $0\leq r<\sqrt2$ satisfies
$r^k<g(k)$ for all large $k$, and the upper bound for all large $k$.
-/
theorem erdos_1100.variants.erdos_simonovits :
    (∀ r : ℝ, 0 ≤ r → r < Real.sqrt 2 → ∀ᶠ k : ℕ in atTop, r ^ k < (g k : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, (g k : ℝ) < (2 - c) ^ k := by
  sorry

end Erdos1100
