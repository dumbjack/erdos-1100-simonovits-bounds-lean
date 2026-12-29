module

public import Mathlib

/-!
# Erdős Problem 1100: Erdős–Simonovits Exponential Bounds for Consecutive Coprime Divisors

This module proves `Erdos1100.erdos_1100.variants.erdos_simonovits`, establishing the
two-sided exponential bounds
$$(\sqrt{2} + o(1))^k < g(k) < (2 - c)^k$$
for the maximum count $g(k)$ of coprime consecutive divisor pairs among squarefree integers
with $k$ distinct prime factors.

## Proof Overview

1. **Lower bound** ($g(k) \ge (\sqrt{2})^k$ for all $k \ge 2$):
   - From Euler's divergence of $\sum_p 1/p$ (`Nat.Primes.not_summable_one_div`), for any
     $N \ge 1$ there exist primes $N < p < q$ with $q N < p (N + 1)$.
   - Multiplying a squarefree witness $n$ by such a pair $(p, q)$ preserves every consecutive
     coprime pair $(d_i, d_{i+1})$ of $n$ (in the block $< p$) and creates a disjoint copy
     $(q d_i, p d_{i+1})$ of consecutive coprime divisors of $n p q$ (in the block $\ge q$),
     yielding $g(k + 2) \ge 2 g(k)$.
   - Together with the concrete base cases $n = 6$ ($g(2) \ge 2$) and $n = 30$ ($g(3) \ge 4$),
     induction gives $(\sqrt{2})^k \le g(k)$ for every $k \ge 2$.

2. **Upper bound** ($g(k) < (19/10)^k$ for all sufficiently large $k$):
   - For any squarefree $n$ with $\omega(n) = k$ and any consecutive coprime divisor pair
     $(d_i, d_{i+1})$, the quotient $u_i = n / (d_i d_{i+1})$ is a divisor of $n$ whose prime
     factors partition $n$'s $k$ prime factors together with those of $d_i$ and $d_{i+1}$.
   - All three maps $i \mapsto \operatorname{pf}(d_i)$, $i \mapsto \operatorname{pf}(d_{i+1})$,
     and $i \mapsto \operatorname{pf}(u_i)$ are injective (for $u_i$, because $i < j$ implies
     $d_i d_{i+1} < d_j d_{j+1}$).
   - Since $|A_i| + |B_i| + |U_i| = k$, at least one of the three subsets has size $\le \lfloor k/3 \rfloor$,
     giving $\tau_\perp(n) \le 3 \sum_{j \le \lfloor k/3 \rfloor} \binom{k}{j}$.
   - Evaluating the binomial identity $\sum_{T \subseteq P} (1/2)^{|T|} = (3/2)^k$ bounds this by
     $3 \cdot 2^{\lfloor k/3 \rfloor} (3/2)^k \le \frac{27}{4} (27/4)^{\lfloor k/3 \rfloor}$,
     which is strictly less than $(19/10)^k$ for all sufficiently large $k$ since
     $27/4 = 6.75 < 6.859 = (19/10)^3$.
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

/-! ### Part 1: Divisor enumeration and basic properties of `tauPerp` and `g` -/

private lemma divisors_set_finite {n : ℕ} (hn : 0 < n) : (Set.ofPred (· ∣ n)).Finite :=
  (Set.finite_Iic n).subset fun _ hd => Nat.le_of_dvd hn hd

private lemma divisors_toFinset_card {n : ℕ} (hn : 0 < n) :
    (divisors_set_finite hn).toFinset.card = n.divisors.card := by
  congr 1
  ext d
  simp [hn.ne']

private lemma nth_dvd_mem {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    Nat.nth (· ∣ n) i ∣ n :=
  Nat.nth_mem_of_lt_card (divisors_set_finite hn) (by rwa [divisors_toFinset_card hn])

private lemma nth_dvd_pos {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    0 < Nat.nth (· ∣ n) i :=
  Nat.pos_of_dvd_of_pos (nth_dvd_mem hn hi) hn

private lemma nth_dvd_le {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n.divisors.card) :
    Nat.nth (· ∣ n) i ≤ n :=
  Nat.le_of_dvd hn (nth_dvd_mem hn hi)

private lemma nth_dvd_strictMono {n : ℕ} (hn : 0 < n) {i j : ℕ}
    (hij : i < j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j :=
  Nat.nth_lt_nth_of_lt_card (divisors_set_finite hn) hij (by rwa [divisors_toFinset_card hn])

private lemma nth_dvd_mono {n : ℕ} (hn : 0 < n) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i ≤ Nat.nth (· ∣ n) j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (nth_dvd_strictMono hn hlt hj).le

private lemma nth_dvd_consecutive {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : i + 1 < n.divisors.card) {d : ℕ} (hd : d ∣ n)
    (hlt : Nat.nth (· ∣ n) i < d) :
    Nat.nth (· ∣ n) (i + 1) ≤ d := by
  have hf := divisors_set_finite hn
  have hc : Nat.count (· ∣ n) d < hf.toFinset.card := Nat.count_lt_card hf hd
  have hlt_c : i < Nat.count (· ∣ n) d := by
    by_contra hle
    push Not at hle
    have hmono : Nat.nth (· ∣ n) (Nat.count (· ∣ n) d) ≤ Nat.nth (· ∣ n) i := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]
      · exact (Nat.nth_lt_nth_of_lt_card hf h (by rw [divisors_toFinset_card hn]; omega)).le
    rw [Nat.nth_count (p := (· ∣ n)) hd] at hmono
    omega
  have hle_succ : i + 1 ≤ Nat.count (· ∣ n) d := hlt_c
  have hmono : Nat.nth (· ∣ n) (i + 1) ≤ Nat.nth (· ∣ n) (Nat.count (· ∣ n) d) := by
    rcases eq_or_lt_of_le hle_succ with h | h
    · rw [h]
    · exact (Nat.nth_lt_nth_of_lt_card hf h hc).le
  rwa [Nat.nth_count (p := (· ∣ n)) hd] at hmono

private lemma exists_index_of_consecutive_dvd {n : ℕ} (hn : 0 < n) {d₁ d₂ : ℕ}
    (h1 : d₁ ∣ n) (h2 : d₂ ∣ n) (hlt : d₁ < d₂)
    (hcons : ∀ d, d ∣ n → d₁ < d → d₂ ≤ d) :
    ∃ i : Fin (n.divisors.card - 1),
      Nat.nth (· ∣ n) i = d₁ ∧ Nat.nth (· ∣ n) ((i : ℕ) + 1) = d₂ := by
  have hf := divisors_set_finite hn
  set i := Nat.count (· ∣ n) d₁ with hi_def
  set j := Nat.count (· ∣ n) d₂ with hj_def
  have hi_lt : i < n.divisors.card := by
    rw [← divisors_toFinset_card hn]; exact Nat.count_lt_card hf h1
  have hj_lt : j < n.divisors.card := by
    rw [← divisors_toFinset_card hn]; exact Nat.count_lt_card hf h2
  have hij : i < j := Nat.count_strict_mono h1 hlt
  have hi1_lt : i + 1 < n.divisors.card := by omega
  have hnth_i : Nat.nth (· ∣ n) i = d₁ := Nat.nth_count h1
  have hnth_i1_dvd : Nat.nth (· ∣ n) (i + 1) ∣ n := nth_dvd_mem hn hi1_lt
  have hnth_i1_gt : d₁ < Nat.nth (· ∣ n) (i + 1) := by
    rw [← hnth_i]; exact nth_dvd_strictMono hn (Nat.lt_succ_self i) hi1_lt
  have hle1 : d₂ ≤ Nat.nth (· ∣ n) (i + 1) := hcons _ hnth_i1_dvd hnth_i1_gt
  have hle2 : Nat.nth (· ∣ n) (i + 1) ≤ d₂ := by
    have : Nat.nth (· ∣ n) (i + 1) ≤ Nat.nth (· ∣ n) j := nth_dvd_mono hn hij hj_lt
    rwa [hj_def, Nat.nth_count (p := (· ∣ n)) h2] at this
  exact ⟨⟨i, by omega⟩, hnth_i, le_antisymm hle2 hle1⟩

private lemma omega_eq_primeFactors_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList, ← List.card_toFinset]
  rfl

private lemma squarefree_divisors_card {n : ℕ} (hsq : Squarefree n) :
    n.divisors.card = 2 ^ ω n := by
  have hn : n ≠ 0 := hsq.ne_zero
  rw [omega_eq_primeFactors_card]
  have hcard : n.divisors.card = n.primeFactors.powerset.card := by
    refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn
    · intro d₁ hd₁ d₂ hd₂ hpf
      have h1_dvd := Nat.dvd_of_mem_divisors hd₁
      have h2_dvd := Nat.dvd_of_mem_divisors hd₂
      have h1_sq : Squarefree d₁ := hsq.squarefree_of_dvd h1_dvd
      have h2_sq : Squarefree d₂ := hsq.squarefree_of_dvd h2_dvd
      rw [← Nat.prod_primeFactors_of_squarefree h1_sq,
          ← Nat.prod_primeFactors_of_squarefree h2_sq, hpf]
    · intro s hs
      rw [Finset.mem_powerset] at hs
      refine ⟨∏ p ∈ s, p, ?_, ?_⟩
      · rw [Nat.mem_divisors]
        refine ⟨?_, hn⟩
        have hprod_dvd : (∏ p ∈ s, p) ∣ (∏ p ∈ n.primeFactors, p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hs
        rwa [Nat.prod_primeFactors_of_squarefree hsq] at hprod_dvd
      · exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))
  rw [hcard, Finset.card_powerset]

private lemma g_bddAbove (k : ℕ) :
    BddAbove {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t} := by
  refine ⟨2 ^ k, ?_⟩
  rintro t ⟨n, hsq, hω, rfl⟩
  calc tauPerp n
      ≤ (Finset.univ : Finset (Fin (n.divisors.card - 1))).card := Finset.card_filter_le _ _
    _ = n.divisors.card - 1 := by simp
    _ ≤ n.divisors.card := Nat.sub_le _ _
    _ = 2 ^ k := by rw [squarefree_divisors_card hsq, hω]

private lemma exists_squarefree_omega (k : ℕ) : ∃ n : ℕ, Squarefree n ∧ ω n = k := by
  let S : Finset ℕ := (Finset.range k).image (Nat.nth Nat.Prime)
  refine ⟨∏ p ∈ S, p, ?_, ?_⟩
  · have hprime_all : ∀ q ∈ S, Nat.Prime q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hsq_prod : ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) → Squarefree (∏ q ∈ T, q) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha_prime : Nat.Prime a := hT a (Finset.mem_insert_self a s)
        have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes ha_prime (hs_prime q hq)).mpr (fun h => ha (h ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩
    exact hsq_prod S hprime_all
  · rw [omega_eq_primeFactors_card]
    have hprime_all : ∀ q ∈ S, Nat.Prime q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hprime_all
    rw [hpf, Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
        Finset.card_range]

private lemma g_nonempty (k : ℕ) :
    {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}.Nonempty := by
  obtain ⟨n, hsq, hω⟩ := exists_squarefree_omega k
  exact ⟨tauPerp n, n, hsq, hω, rfl⟩

private lemma le_g_of_witness {k n : ℕ} (hsq : Squarefree n) (hω : ω n = k) :
    tauPerp n ≤ g k :=
  le_csSup (g_bddAbove k) ⟨n, hsq, hω, rfl⟩

private lemma g_le_of_bound {k B : ℕ}
    (hB : ∀ n : ℕ, Squarefree n → ω n = k → tauPerp n ≤ B) :
    g k ≤ B := by
  refine csSup_le (g_nonempty k) ?_
  rintro t ⟨n, hsq, hω, rfl⟩
  exact hB n hsq hω

/-! ### Part 2: Lower bound via close prime pairs and two-prime doubling -/

/-- For every $N \ge 1$, there exist primes $N < p < q$ with $q \cdot N < p \cdot (N + 1)$.
Proved by contradiction from the divergence of $\sum_p 1/p$. -/
private lemma exists_close_primes {N : ℕ} (hN : 1 ≤ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < q ∧ q * N < p * (N + 1) := by
  by_contra h
  push Not at h
  -- Find an index `m₀` where `N < Nat.nth Nat.Prime m₀`
  obtain ⟨p₀, hp₀_gt, hp₀_prime⟩ := Nat.exists_infinite_primes (N + 1)
  set m₀ := Nat.count Nat.Prime p₀
  have hm₀_gt : N < Nat.nth Nat.Prime m₀ := by
    rw [Nat.nth_count hp₀_prime]; omega
  -- Every consecutive pair starting from `m₀` grows by at least `(N + 1) / N`
  have hstep : ∀ j : ℕ,
      (((N : ℝ) + 1) / (N : ℝ)) ^ j * (Nat.nth Nat.Prime m₀ : ℝ) ≤
        (Nat.nth Nat.Prime (m₀ + j) : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpm : (Nat.nth Nat.Prime (m₀ + j)).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m₀ + j)
      have hqm : (Nat.nth Nat.Prime (m₀ + j + 1)).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m₀ + j + 1)
      have hlt : Nat.nth Nat.Prime (m₀ + j) < Nat.nth Nat.Prime (m₀ + j + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
      have hgtN : N < Nat.nth Nat.Prime (m₀ + j) :=
        lt_of_lt_of_le hm₀_gt
          (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right m₀ j))
      have hmul_nat :
          Nat.nth Nat.Prime (m₀ + j) * (N + 1) ≤ Nat.nth Nat.Prime (m₀ + j + 1) * N :=
        h _ _ hpm hqm hgtN hlt
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hmul_real :
          ((N : ℝ) + 1) / (N : ℝ) * (Nat.nth Nat.Prime (m₀ + j) : ℝ) ≤
            (Nat.nth Nat.Prime (m₀ + j + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
        have : ((Nat.nth Nat.Prime (m₀ + j) * (N + 1) : ℕ) : ℝ) ≤
            ((Nat.nth Nat.Prime (m₀ + j + 1) * N : ℕ) : ℝ) := by exact_mod_cast hmul_nat
        push_cast at this
        linarith
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hmul_real
  -- Hence `∑ 1 / p_{m₀ + j}` is dominated by a convergent geometric series
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hratio_lt : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hgeom : Summable (fun j : ℕ =>
      (1 / (Nat.nth Nat.Prime m₀ : ℝ)) * ((N : ℝ) / ((N : ℝ) + 1)) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left _
  have hsum_shift : Summable (fun j : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime (m₀ + j) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hgeom
    have hp₀_pos : (0 : ℝ) < Nat.nth Nat.Prime m₀ := by
      exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m₀).pos
    have hpj_pos : (0 : ℝ) < Nat.nth Nat.Prime (m₀ + j) := by
      exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m₀ + j)).pos
    have hstep_j := hstep j
    have hinv : (1 : ℝ) / (Nat.nth Nat.Prime (m₀ + j) : ℝ) ≤
        1 / ((((N : ℝ) + 1) / (N : ℝ)) ^ j * (Nat.nth Nat.Prime m₀ : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hstep_j
    refine hinv.trans_eq ?_
    rw [one_div, mul_inv, ← inv_pow, inv_div, ← one_div]
    ring
  have hsum_shift' : Summable (fun j : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime (j + m₀) : ℝ)) := by
    simpa [Nat.add_comm] using hsum_shift
  have hsum_all : Summable (fun m : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime m : ℝ)) :=
    (summable_nat_add_iff m₀).mp hsum_shift'
  -- Transfer to `Nat.Primes` via the bijection `m ↦ ⟨Nat.nth Nat.Prime m, ...⟩`
  let e : ℕ ≃ Nat.Primes :=
    Equiv.ofBijective
      (fun m => ⟨Nat.nth Nat.Prime m, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m⟩)
      ⟨fun a b hab => Nat.nth_injective Nat.infinite_setOfPred_prime (congr_arg Subtype.val hab),
       fun p => ⟨Nat.count Nat.Prime p.1, Subtype.ext (Nat.nth_count p.2)⟩⟩
  have hsum_primes : Summable (fun p : Nat.Primes => (1 / p : ℝ)) := by
    rw [← e.summable_iff]
    exact hsum_all
  exact Nat.Primes.not_summable_one_div hsum_primes

/-- Multiplying a squarefree integer `n` by two close primes `n < p < q` with
`q * n < p * (n + 1)` at least doubles `tauPerp`. -/
private lemma tauPerp_mul_close_primes {n p q : ℕ}
    (hsq : Squarefree n) (hp : p.Prime) (hq : q.Prime)
    (hnp : n < p) (hpq : p < q) (hclose : q * n < p * (n + 1)) :
    2 * tauPerp n ≤ tauPerp (n * p * q) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have hnpq_pos : 0 < n * p * q := Nat.mul_pos (Nat.mul_pos hn_pos hp.pos) hq.pos
  have hp_ndvd_n : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn_pos hnp
  have hq_ndvd_n : ¬ q ∣ n := Nat.not_dvd_of_pos_of_lt hn_pos (hnp.trans hpq)
  have hpq_ne : p ≠ q := hpq.ne
  have hcop_np : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_n).symm
  have hcop_nq : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hq_ndvd_n).symm
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq_ne
  -- Any divisor of `n * p * q` factors as `a * b` with `a ∣ n` and `b ∈ {1, p, q, p * q}`
  have hdvd_split : ∀ w, w ∣ n * p * q →
      ∃ a, a ∣ n ∧ (w = a ∨ w = p * a ∨ w = q * a ∨ w = p * q * a) := by
    intro w hw
    have hw' : w ∣ n * (p * q) := by rwa [mul_assoc] at hw
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hw'
    have hb' : b = 1 ∨ b = p ∨ b = q ∨ b = p * q := by
      obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := Nat.dvd_mul.mp hb
      rcases (Nat.dvd_prime hp).mp hb₁ with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb₂ with rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hb' with rfl | rfl | rfl | rfl
    · exact ⟨a, ha, Or.inl (by ring)⟩
    · exact ⟨a, ha, Or.inr (Or.inl (by ring))⟩
    · exact ⟨a, ha, Or.inr (Or.inr (Or.inl (by ring)))⟩
    · exact ⟨a, ha, Or.inr (Or.inr (Or.inr (by ring)))⟩
  -- Let `S` be the coprime consecutive pairs of `n`, and `T` those of `n * p * q`
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  let T := Finset.univ.filter fun j : Fin ((n * p * q).divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n * p * q) j) (Nat.nth (· ∣ n * p * q) ((j : ℕ) + 1))
  -- Map 1: `i ↦ j` with `d_j = d_i` and `d_{j+1} = d_{i+1}` (lower block `< p`)
  have hmap1 : ∀ i ∈ S, ∃ j ∈ T, Nat.nth (· ∣ n * p * q) j = Nat.nth (· ∣ n) i := by
    intro i hi
    have hcop_i : Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1)) :=
      (Finset.mem_filter.mp hi).2
    have hi_lt : (i : ℕ) < n.divisors.card := by omega
    have hi1_lt : (i : ℕ) + 1 < n.divisors.card := by omega
    have hd1 : Nat.nth (· ∣ n) i ∣ n := nth_dvd_mem hn_pos hi_lt
    have hd2 : Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n := nth_dvd_mem hn_pos hi1_lt
    have hlt : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) ((i : ℕ) + 1) :=
      nth_dvd_strictMono hn_pos (Nat.lt_succ_self _) hi1_lt
    have hd1_le : Nat.nth (· ∣ n) i ≤ n := nth_dvd_le hn_pos hi_lt
    have hd2_le : Nat.nth (· ∣ n) ((i : ℕ) + 1) ≤ n := nth_dvd_le hn_pos hi1_lt
    obtain ⟨j, hj1, hj2⟩ := exists_index_of_consecutive_dvd hnpq_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 p) q)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 p) q)
      hlt (fun w hw hw_gt => by
        obtain ⟨a, ha, rfl | rfl | rfl | rfl⟩ := hdvd_split w hw
        · exact nth_dvd_consecutive hn_pos hi1_lt ha hw_gt
        · have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha hn_pos
          nlinarith
        · have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha hn_pos
          nlinarith
        · have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha hn_pos
          have hpqa : p ≤ p * q * a := by
            calc p = p * 1 * 1 := by ring
              _ ≤ p * q * a := Nat.mul_le_mul (Nat.mul_le_mul_left p hq.pos) ha_pos
          omega)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj1⟩
    rw [hj1, hj2]
    exact hcop_i
  -- Map 2: `i ↦ j` with `d_j = q * d_i` and `d_{j+1} = p * d_{i+1}` (interleaved block `≥ q`)
  have hmap2 : ∀ i ∈ S, ∃ j ∈ T, Nat.nth (· ∣ n * p * q) j = q * Nat.nth (· ∣ n) i := by
    intro i hi
    have hcop_i : Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1)) :=
      (Finset.mem_filter.mp hi).2
    have hi_lt : (i : ℕ) < n.divisors.card := by omega
    have hi1_lt : (i : ℕ) + 1 < n.divisors.card := by omega
    have hd1 : Nat.nth (· ∣ n) i ∣ n := nth_dvd_mem hn_pos hi_lt
    have hd2 : Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n := nth_dvd_mem hn_pos hi1_lt
    have hd1_pos : 0 < Nat.nth (· ∣ n) i := nth_dvd_pos hn_pos hi_lt
    have hlt : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) ((i : ℕ) + 1) :=
      nth_dvd_strictMono hn_pos (Nat.lt_succ_self _) hi1_lt
    have hd1_le : Nat.nth (· ∣ n) i ≤ n := nth_dvd_le hn_pos hi_lt
    have hd2_le : Nat.nth (· ∣ n) ((i : ℕ) + 1) ≤ n := nth_dvd_le hn_pos hi1_lt
    have hq_lt_p : q * Nat.nth (· ∣ n) i < p * Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
      have h1 : q * Nat.nth (· ∣ n) i * n < p * Nat.nth (· ∣ n) ((i : ℕ) + 1) * n := by
        calc q * Nat.nth (· ∣ n) i * n
            = (q * n) * Nat.nth (· ∣ n) i := by ring
          _ < (p * (n + 1)) * Nat.nth (· ∣ n) i := Nat.mul_lt_mul_of_pos_right hclose hd1_pos
          _ = p * (n * Nat.nth (· ∣ n) i + Nat.nth (· ∣ n) i) := by ring
          _ ≤ p * (n * Nat.nth (· ∣ n) i + n) := by nlinarith
          _ = p * (Nat.nth (· ∣ n) i + 1) * n := by ring
          _ ≤ p * Nat.nth (· ∣ n) ((i : ℕ) + 1) * n := by
              exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left p hlt)
      exact Nat.lt_of_mul_lt_mul_right h1
    have hqd1_dvd : q * Nat.nth (· ∣ n) i ∣ n * p * q := by
      rw [mul_comm q]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left hd1 p) dvd_rfl
    have hpd2_dvd : p * Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n * p * q := by
      rw [mul_comm p]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hd2 dvd_rfl) q
    obtain ⟨j, hj1, hj2⟩ := exists_index_of_consecutive_dvd hnpq_pos
      hqd1_dvd hpd2_dvd hq_lt_p (fun w hw hw_gt => by
        obtain ⟨a, ha, rfl | rfl | rfl | rfl⟩ := hdvd_split w hw
        · have hw_le : w ≤ n := Nat.le_of_dvd hn_pos ha
          nlinarith
        · by_cases ha_le : a ≤ Nat.nth (· ∣ n) i
          · nlinarith
          · have hge := nth_dvd_consecutive hn_pos hi1_lt ha (by omega)
            nlinarith
        · by_cases ha_le : a ≤ Nat.nth (· ∣ n) i
          · nlinarith
          · have hge := nth_dvd_consecutive hn_pos hi1_lt ha (by omega)
            nlinarith
        · have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha hn_pos
          have hqa : Nat.nth (· ∣ n) ((i : ℕ) + 1) ≤ q * a := by nlinarith
          have hpqa : p * Nat.nth (· ∣ n) ((i : ℕ) + 1) ≤ p * q * a := by
            calc p * Nat.nth (· ∣ n) ((i : ℕ) + 1)
                ≤ p * (q * a) := Nat.mul_le_mul_left p hqa
              _ = p * q * a := by ring
          exact hpqa)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj1⟩
    rw [hj1, hj2]
    have hcop_q_d2 : Nat.Coprime q (Nat.nth (· ∣ n) ((i : ℕ) + 1)) :=
      (hcop_nq.coprime_dvd_left hd2).symm
    have hcop_d1_p : Nat.Coprime (Nat.nth (· ∣ n) i) p :=
      hcop_np.coprime_dvd_left hd1
    exact (hcop_pq.symm.mul_right hcop_q_d2).mul_left (hcop_d1_p.mul_right hcop_i)
  -- Split `T` into `T₁ = {j ∈ T | d_j ≤ n}` and `T₂ = {j ∈ T | n < d_j}`
  let T₁ := T.filter fun j : Fin ((n * p * q).divisors.card - 1) => Nat.nth (· ∣ n * p * q) j ≤ n
  let T₂ := T.filter fun j : Fin ((n * p * q).divisors.card - 1) => n < Nat.nth (· ∣ n * p * q) j
  have hT_disj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  have hT_sub : T₁ ∪ T₂ ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hS_le_T1 : S.card ≤ T₁.card := by
    classical
    let f₁ : Fin (n.divisors.card - 1) → Fin ((n * p * q).divisors.card - 1) :=
      fun i => if hi : i ∈ S then (hmap1 i hi).choose else ⟨0, by
        have h2 : 2 ≤ (n * p * q).divisors.card := by
          have : {1, p} ⊆ (n * p * q).divisors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hxp
            · rw [hx1]; exact Nat.one_mem_divisors.mpr hnpq_pos.ne'
            · rw [hxp]; exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left p n) q, hnpq_pos.ne'⟩
          have hcard := Finset.card_le_card this
          rw [Finset.card_pair (Ne.symm hp.ne_one)] at hcard
          exact hcard
        omega⟩
    refine Finset.card_le_card_of_injOn f₁ ?_ ?_
    · intro i hi
      have hi' : i ∈ S := Finset.mem_coe.mp hi
      simp only [f₁, hi', ↓reduceDIte]
      have hspec := (hmap1 i hi').choose_spec
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hspec.1, ?_⟩)
      rw [hspec.2]
      exact nth_dvd_le hn_pos (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' : i₁ ∈ S := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ S := Finset.mem_coe.mp hi₂
      simp only [f₁, hi₁', hi₂', ↓reduceDIte] at heq
      have h1 := (hmap1 i₁ hi₁').choose_spec.2
      have h2 := (hmap1 i₂ hi₂').choose_spec.2
      rw [heq] at h1
      have hval : Nat.nth (· ∣ n) i₁ = Nat.nth (· ∣ n) i₂ := h1.symm.trans h2
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact absurd hval (ne_of_lt (nth_dvd_strictMono hn_pos hlt (by omega)))
      · exact absurd hval.symm (ne_of_lt (nth_dvd_strictMono hn_pos hlt (by omega)))
  have hS_le_T2 : S.card ≤ T₂.card := by
    classical
    let f₂ : Fin (n.divisors.card - 1) → Fin ((n * p * q).divisors.card - 1) :=
      fun i => if hi : i ∈ S then (hmap2 i hi).choose else ⟨0, by
        have h2 : 2 ≤ (n * p * q).divisors.card := by
          have : {1, p} ⊆ (n * p * q).divisors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hxp
            · rw [hx1]; exact Nat.one_mem_divisors.mpr hnpq_pos.ne'
            · rw [hxp]; exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left p n) q, hnpq_pos.ne'⟩
          have hcard := Finset.card_le_card this
          rw [Finset.card_pair (Ne.symm hp.ne_one)] at hcard
          exact hcard
        omega⟩
    refine Finset.card_le_card_of_injOn f₂ ?_ ?_
    · intro i hi
      have hi' : i ∈ S := Finset.mem_coe.mp hi
      simp only [f₂, hi', ↓reduceDIte]
      have hspec := (hmap2 i hi').choose_spec
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hspec.1, ?_⟩)
      rw [hspec.2]
      have hd_pos : 1 ≤ Nat.nth (· ∣ n) i := nth_dvd_pos hn_pos (by omega)
      nlinarith
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' : i₁ ∈ S := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ S := Finset.mem_coe.mp hi₂
      simp only [f₂, hi₁', hi₂', ↓reduceDIte] at heq
      have h1 := (hmap2 i₁ hi₁').choose_spec.2
      have h2 := (hmap2 i₂ hi₂').choose_spec.2
      rw [heq] at h1
      have hval : Nat.nth (· ∣ n) i₁ = Nat.nth (· ∣ n) i₂ :=
        Nat.eq_of_mul_eq_mul_left hq.pos (h1.symm.trans h2)
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact absurd hval (ne_of_lt (nth_dvd_strictMono hn_pos hlt (by omega)))
      · exact absurd hval.symm (ne_of_lt (nth_dvd_strictMono hn_pos hlt (by omega)))
  have hT_card : T₁.card + T₂.card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hT_disj]
    exact Finset.card_le_card hT_sub
  show 2 * S.card ≤ T.card
  omega

/-- Recurrence $g(k + 2) \ge 2 \cdot g(k)$ for all $k$. -/
private lemma two_mul_g_le_g_add_two (k : ℕ) : 2 * g k ≤ g (k + 2) := by
  -- Since `{t | ...}` is nonempty and bounded above in `ℕ`, `g k` is attained by some witness `n`.
  have hmem : g k ∈ {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t} :=
    Nat.sSup_mem (g_nonempty k) (g_bddAbove k)
  obtain ⟨n, hsq, hω, htau⟩ := hmem
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨p, q, hp, hq, hnp, hpq, hclose⟩ := exists_close_primes hn_pos
  have hp_ndvd : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn_pos hnp
  have hq_ndvd : ¬ q ∣ n := Nat.not_dvd_of_pos_of_lt hn_pos (hnp.trans hpq)
  have hcop_np : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hcop_nq : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hq_ndvd).symm
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hsq_npq : Squarefree (n * p * q) := by
    have hsq_np : Squarefree (n * p) :=
      (Nat.squarefree_mul hcop_np).mpr ⟨hsq, hp.squarefree⟩
    exact (Nat.squarefree_mul (hcop_nq.mul_left hcop_pq)).mpr ⟨hsq_np, hq.squarefree⟩
  have hω_npq : ω (n * p * q) = k + 2 := by
    rw [omega_eq_primeFactors_card, Nat.primeFactors_mul (mul_ne_zero hsq.ne_zero hp.ne_zero) hq.ne_zero,
        Nat.primeFactors_mul hsq.ne_zero hp.ne_zero, hp.primeFactors, hq.primeFactors]
    have hp_not_mem : p ∉ n.primeFactors := fun h => hp_ndvd (Nat.dvd_of_mem_primeFactors h)
    have hq_not_mem : q ∉ n.primeFactors ∪ {p} := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨fun h => hq_ndvd (Nat.dvd_of_mem_primeFactors h), hpq.ne'⟩
    rw [Finset.union_comm (n.primeFactors ∪ {p}) {q}, Finset.singleton_union,
        Finset.card_insert_of_notMem hq_not_mem,
        Finset.union_comm n.primeFactors {p}, Finset.singleton_union,
        Finset.card_insert_of_notMem hp_not_mem, ← omega_eq_primeFactors_card, hω]
  calc 2 * g k
      = 2 * tauPerp n := by rw [htau]
    _ ≤ tauPerp (n * p * q) := tauPerp_mul_close_primes hsq hp hq hnp hpq hclose
    _ ≤ g (k + 2) := le_g_of_witness hsq_npq hω_npq

/-- Concrete base case: `2 ≤ g 2`, witnessed by `n = 6` (coprime pairs `(1, 2)` and `(2, 3)`). -/
private lemma two_le_g_two : 2 ≤ g 2 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hsq : Squarefree 6 := by
    have h6eq : (6 : ℕ) = 2 * 3 := by decide
    rw [h6eq]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨hp2.squarefree, hp3.squarefree⟩
  have hω : ω 6 = 2 := by
    rw [omega_eq_primeFactors_card]
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      have h6eq : (6 : ℕ) = 2 * 3 := by decide
      rw [h6eq, Nat.primeFactors_mul (by decide) (by decide), hp2.primeFactors, hp3.primeFactors]
      rfl
    rw [hpf]; decide
  refine le_trans ?_ (le_g_of_witness hsq hω)
  have h6 : 0 < (6 : ℕ) := by decide
  -- Witness two consecutive coprime divisor pairs: `(1, 2)` and `(2, 3)`
  obtain ⟨i₁, hi₁_1, hi₁_2⟩ := exists_index_of_consecutive_dvd h6
    (by decide : 1 ∣ 6) (by decide : 2 ∣ 6) (by decide)
    (fun d hd hlt => by omega)
  obtain ⟨i₂, hi₂_1, hi₂_2⟩ := exists_index_of_consecutive_dvd h6
    (by decide : 2 ∣ 6) (by decide : 3 ∣ 6) (by decide)
    (fun d hd hlt => by omega)
  have hne : i₁ ≠ i₂ := fun h => by rw [h] at hi₁_1; omega
  have hsub : {i₁, i₂} ⊆ Finset.univ.filter fun i : Fin ((6 : ℕ).divisors.card - 1) ↦
      Nat.Coprime (Nat.nth (· ∣ 6) i) (Nat.nth (· ∣ 6) ((i : ℕ) + 1)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl
    · rw [hi₁_1, hi₁_2]; decide
    · rw [hi₂_1, hi₂_2]; decide
  calc 2 = ({i₁, i₂} : Finset _).card := (Finset.card_pair hne).symm
    _ ≤ tauPerp 6 := Finset.card_le_card hsub

/-- Concrete base case: `4 ≤ g 3`, witnessed by `n = 30` (coprime pairs `(1, 2)`, `(2, 3)`, `(3, 5)`, `(5, 6)`). -/
private lemma four_le_g_three : 4 ≤ g 3 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hsq : Squarefree 30 := by
    have h30eq : (30 : ℕ) = 2 * 3 * 5 := by decide
    rw [h30eq]
    have hsq6 : Squarefree (2 * 3) :=
      (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨hp2.squarefree, hp3.squarefree⟩
    exact (Nat.squarefree_mul (by decide : Nat.Coprime (2 * 3) 5)).mpr ⟨hsq6, hp5.squarefree⟩
  have hω : ω 30 = 3 := by
    rw [omega_eq_primeFactors_card]
    have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
      have h30eq : (30 : ℕ) = 2 * 3 * 5 := by decide
      rw [h30eq, Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_mul (by decide) (by decide),
          hp2.primeFactors, hp3.primeFactors, hp5.primeFactors]
      ext x; simp
    rw [hpf]; decide
  refine le_trans ?_ (le_g_of_witness hsq hω)
  have h30 : 0 < (30 : ℕ) := by decide
  obtain ⟨i₁, hi₁_1, hi₁_2⟩ := exists_index_of_consecutive_dvd h30
    (by decide : 1 ∣ 30) (by decide : 2 ∣ 30) (by decide) (fun d _ hlt => by omega)
  obtain ⟨i₂, hi₂_1, hi₂_2⟩ := exists_index_of_consecutive_dvd h30
    (by decide : 2 ∣ 30) (by decide : 3 ∣ 30) (by decide) (fun d _ hlt => by omega)
  obtain ⟨i₃, hi₃_1, hi₃_2⟩ := exists_index_of_consecutive_dvd h30
    (by decide : 3 ∣ 30) (by decide : 5 ∣ 30) (by decide) (fun d hd hlt => by
      have hle : d ≤ 30 := Nat.le_of_dvd h30 hd
      interval_cases d <;> simp_all)
  obtain ⟨i₄, hi₄_1, hi₄_2⟩ := exists_index_of_consecutive_dvd h30
    (by decide : 5 ∣ 30) (by decide : 6 ∣ 30) (by decide) (fun d _ hlt => by omega)
  have hsub : ({i₁, i₂, i₃, i₄} : Finset _) ⊆ Finset.univ.filter
      fun i : Fin ((30 : ℕ).divisors.card - 1) ↦
        Nat.Coprime (Nat.nth (· ∣ 30) i) (Nat.nth (· ∣ 30) ((i : ℕ) + 1)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hi₁_1, hi₁_2]; decide
    · rw [hi₂_1, hi₂_2]; decide
    · rw [hi₃_1, hi₃_2]; decide
    · rw [hi₄_1, hi₄_2]; decide
  have hcard4 : ({i₁, i₂, i₃, i₄} : Finset _).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro h; rw [h] at hi₃_1; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at hi₂_1; omega, fun h => by rw [h] at hi₂_1; omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at hi₁_1; omega,
             fun h => by rw [h] at hi₁_1; omega,
             fun h => by rw [h] at hi₁_1; omega⟩
  calc 4 = ({i₁, i₂, i₃, i₄} : Finset _).card := hcard4.symm
    _ ≤ tauPerp 30 := Finset.card_le_card hsub

/-- For every $k \ge 2$, $(\sqrt{2})^k \le g(k)$. -/
private lemma sqrt_two_pow_le_g (k : ℕ) (hk : 2 ≤ k) :
    (Real.sqrt 2) ^ k ≤ (g k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => omega
    | 2 =>
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact_mod_cast two_le_g_two
    | 3 =>
      have h3 : (Real.sqrt 2) ^ 3 ≤ 4 := by
        have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hlt : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_iff]; norm_num
        calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hsq]
          _ ≤ 2 * 2 := by linarith
          _ = 4 := by norm_num
      exact h3.trans (by exact_mod_cast four_le_g_three)
    | m + 4 =>
      have ihm : (Real.sqrt 2) ^ (m + 2) ≤ (g (m + 2) : ℝ) := ih (m + 2) (by omega) (by omega)
      have hrec : (2 : ℝ) * (g (m + 2) : ℝ) ≤ (g (m + 4) : ℝ) := by
        exact_mod_cast two_mul_g_le_g_add_two (m + 2)
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2) ^ (m + 4)
          = (Real.sqrt 2) ^ 2 * (Real.sqrt 2) ^ (m + 2) := by ring
        _ = 2 * (Real.sqrt 2) ^ (m + 2) := by rw [hsq]
        _ ≤ 2 * (g (m + 2) : ℝ) := by linarith
        _ ≤ (g (m + 4) : ℝ) := hrec

/-! ### Part 3: Upper bound via three-way prime-factor injection -/

/-- For every squarefree $n$ with $\omega(n) = k$,
$\tau_\perp(n) \le 3 \cdot 2^{\lfloor k/3 \rfloor} (3/2)^k$. -/
private lemma tauPerp_le_three_mul_chernoff {n k : ℕ} (hsq : Squarefree n) (hω : ω n = k) :
    (tauPerp n : ℝ) ≤ 3 * (2 : ℝ) ^ (k / 3) * (3 / 2 : ℝ) ^ k := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  let Small := n.primeFactors.powerset.filter fun T : Finset ℕ => T.card ≤ k / 3
  -- Define the three prime-factor maps `A`, `B`, `U` on `Fin (n.divisors.card - 1)`
  let A : Fin (n.divisors.card - 1) → Finset ℕ := fun i => (Nat.nth (· ∣ n) i).primeFactors
  let B : Fin (n.divisors.card - 1) → Finset ℕ := fun i => (Nat.nth (· ∣ n) ((i : ℕ) + 1)).primeFactors
  let U : Fin (n.divisors.card - 1) → Finset ℕ :=
    fun i => (n / (Nat.nth (· ∣ n) i * Nat.nth (· ∣ n) ((i : ℕ) + 1))).primeFactors
  -- Helper: for any `i ∈ S`, `A i`, `B i`, `U i` partition `n.primeFactors`
  have hpart : ∀ i ∈ S, (A i).card + (B i).card + (U i).card = k := by
    intro i hi
    have hcop : Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1)) :=
      (Finset.mem_filter.mp hi).2
    have hi_lt : (i : ℕ) < n.divisors.card := by omega
    have hi1_lt : (i : ℕ) + 1 < n.divisors.card := by omega
    have hd1 : Nat.nth (· ∣ n) i ∣ n := nth_dvd_mem hn_pos hi_lt
    have hd2 : Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n := nth_dvd_mem hn_pos hi1_lt
    have hd12 : Nat.nth (· ∣ n) i * Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n :=
      hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    set d₁ := Nat.nth (· ∣ n) i
    set d₂ := Nat.nth (· ∣ n) ((i : ℕ) + 1)
    set u := n / (d₁ * d₂)
    have hmul : d₁ * d₂ * u = n := Nat.mul_div_cancel' hd12
    have hd1_ne : d₁ ≠ 0 := (nth_dvd_pos hn_pos hi_lt).ne'
    have hd2_ne : d₂ ≠ 0 := (nth_dvd_pos hn_pos hi1_lt).ne'
    have hu_ne : u ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn_pos.ne' hmul.symm
    have hsq' : Squarefree (d₁ * d₂ * u) := hmul.symm ▸ hsq
    have hcop_12_u : Nat.Coprime (d₁ * d₂) u :=
      Nat.coprime_of_squarefree_mul hsq'
    have hcop_1_u : Nat.Coprime d₁ u := Nat.Coprime.coprime_dvd_left (dvd_mul_right d₁ d₂) hcop_12_u
    have hcop_2_u : Nat.Coprime d₂ u := Nat.Coprime.coprime_dvd_left (dvd_mul_left d₂ d₁) hcop_12_u
    have hdisj_AB : Disjoint d₁.primeFactors d₂.primeFactors := hcop.disjoint_primeFactors
    have hdisj_AB_U : Disjoint (d₁.primeFactors ∪ d₂.primeFactors) u.primeFactors :=
      Finset.disjoint_union_left.mpr ⟨hcop_1_u.disjoint_primeFactors, hcop_2_u.disjoint_primeFactors⟩
    have hunion : d₁.primeFactors ∪ d₂.primeFactors ∪ u.primeFactors = n.primeFactors := by
      rw [← Nat.primeFactors_mul hd1_ne hd2_ne, ← Nat.primeFactors_mul (mul_ne_zero hd1_ne hd2_ne) hu_ne,
          hmul]
    calc d₁.primeFactors.card + d₂.primeFactors.card + u.primeFactors.card
        = (d₁.primeFactors ∪ d₂.primeFactors).card + u.primeFactors.card := by
          rw [Finset.card_union_of_disjoint hdisj_AB]
      _ = (d₁.primeFactors ∪ d₂.primeFactors ∪ u.primeFactors).card := by
          rw [Finset.card_union_of_disjoint hdisj_AB_U]
      _ = n.primeFactors.card := by rw [hunion]
      _ = k := by rw [← omega_eq_primeFactors_card, hω]
  -- Split `S` into `S_A`, `S_B`, `S_U`
  let S_A := S.filter fun i => (A i).card ≤ k / 3
  let S_B := S.filter fun i => (B i).card ≤ k / 3
  let S_U := S.filter fun i => (U i).card ≤ k / 3
  have hS_cover : S ⊆ S_A ∪ S_B ∪ S_U := by
    intro i hi
    have hsum := hpart i hi
    simp only [Finset.mem_union, S_A, S_B, S_U, Finset.mem_filter]
    by_cases hA : (A i).card ≤ k / 3
    · exact Or.inl (Or.inl ⟨hi, hA⟩)
    · by_cases hB : (B i).card ≤ k / 3
      · exact Or.inl (Or.inr ⟨hi, hB⟩)
      · exact Or.inr ⟨hi, by omega⟩
  -- Injectivity of `A`, `B`, `U` on `S_A`, `S_B`, `S_U` into `Small`
  have hcard_SA : S_A.card ≤ Small.card := by
    refine Finset.card_le_card_of_injOn A ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (Finset.mem_filter.mp hi).2⟩
      exact Nat.primeFactors_mono (nth_dvd_mem hn_pos (by omega)) hsq.ne_zero
    · intro i₁ _ i₂ _ heq
      have h1_dvd := nth_dvd_mem hn_pos (i := i₁) (by omega)
      have h2_dvd := nth_dvd_mem hn_pos (i := i₂) (by omega)
      have hval : Nat.nth (· ∣ n) i₁ = Nat.nth (· ∣ n) i₂ := by
        dsimp only [A] at heq
        rw [← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd h1_dvd),
            ← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd h2_dvd), heq]
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact absurd hval (ne_of_lt (nth_dvd_strictMono hn_pos hlt (by omega)))
      · exact absurd hval.symm (ne_of_lt (nth_dvd_strictMono hn_pos hlt (by omega)))
  have hcard_SB : S_B.card ≤ Small.card := by
    refine Finset.card_le_card_of_injOn B ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (Finset.mem_filter.mp hi).2⟩
      exact Nat.primeFactors_mono (nth_dvd_mem hn_pos (by omega)) hsq.ne_zero
    · intro i₁ _ i₂ _ heq
      have h1_dvd := nth_dvd_mem hn_pos (i := (i₁ : ℕ) + 1) (by omega)
      have h2_dvd := nth_dvd_mem hn_pos (i := (i₂ : ℕ) + 1) (by omega)
      have hval : Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) = Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) := by
        dsimp only [B] at heq
        rw [← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd h1_dvd),
            ← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd h2_dvd), heq]
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact absurd hval (ne_of_lt (nth_dvd_strictMono hn_pos (Nat.add_lt_add_right hlt 1) (by omega)))
      · exact absurd hval.symm (ne_of_lt (nth_dvd_strictMono hn_pos (Nat.add_lt_add_right hlt 1) (by omega)))
  have hcard_SU : S_U.card ≤ Small.card := by
    refine Finset.card_le_card_of_injOn U ?_ ?_
    · intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hcop := (Finset.mem_filter.mp hiS).2
      have hd12 : Nat.nth (· ∣ n) i * Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd (nth_dvd_mem hn_pos (by omega)) (nth_dvd_mem hn_pos (by omega))
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (Finset.mem_filter.mp hi).2⟩
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd12) hsq.ne_zero
    · intro i₁ hi₁ i₂ hi₂ heq
      have hcop₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
      have hcop₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
      have hd12_1 : Nat.nth (· ∣ n) i₁ * Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) ∣ n :=
        hcop₁.mul_dvd_of_dvd_of_dvd (nth_dvd_mem hn_pos (by omega)) (nth_dvd_mem hn_pos (by omega))
      have hd12_2 : Nat.nth (· ∣ n) i₂ * Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) ∣ n :=
        hcop₂.mul_dvd_of_dvd_of_dvd (nth_dvd_mem hn_pos (by omega)) (nth_dvd_mem hn_pos (by omega))
      have hu_eq :
          n / (Nat.nth (· ∣ n) i₁ * Nat.nth (· ∣ n) ((i₁ : ℕ) + 1)) =
          n / (Nat.nth (· ∣ n) i₂ * Nat.nth (· ∣ n) ((i₂ : ℕ) + 1)) := by
        dsimp only [U] at heq
        rw [← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd12_1)),
            ← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd12_2)),
            heq]
      have hu_pos : 0 < n / (Nat.nth (· ∣ n) i₁ * Nat.nth (· ∣ n) ((i₁ : ℕ) + 1)) :=
        Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd12_1) hn_pos
      have hprod_eq :
          Nat.nth (· ∣ n) i₁ * Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) =
          Nat.nth (· ∣ n) i₂ * Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) := by
        have h1 := Nat.mul_div_cancel' hd12_1
        have h2 := Nat.mul_div_cancel' hd12_2
        rw [← hu_eq] at h2
        exact Nat.eq_of_mul_eq_mul_right hu_pos (h1.trans h2.symm)
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have ha : Nat.nth (· ∣ n) i₁ < Nat.nth (· ∣ n) i₂ :=
          nth_dvd_strictMono hn_pos hlt (by omega)
        have hb : Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) < Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) :=
          nth_dvd_strictMono hn_pos (Nat.add_lt_add_right hlt 1) (by omega)
        have hb_pos : 0 < Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) := nth_dvd_pos hn_pos (by omega)
        have ha_pos : 0 < Nat.nth (· ∣ n) i₁ := nth_dvd_pos hn_pos (by omega)
        have : Nat.nth (· ∣ n) i₁ * Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) <
            Nat.nth (· ∣ n) i₂ * Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt ha hb
        omega
      · have ha : Nat.nth (· ∣ n) i₂ < Nat.nth (· ∣ n) i₁ :=
          nth_dvd_strictMono hn_pos hlt (by omega)
        have hb : Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) < Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) :=
          nth_dvd_strictMono hn_pos (Nat.add_lt_add_right hlt 1) (by omega)
        have : Nat.nth (· ∣ n) i₂ * Nat.nth (· ∣ n) ((i₂ : ℕ) + 1) <
            Nat.nth (· ∣ n) i₁ * Nat.nth (· ∣ n) ((i₁ : ℕ) + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt ha hb
        omega
  have hS_le_3Small : S.card ≤ 3 * Small.card := by
    calc S.card
        ≤ (S_A ∪ S_B ∪ S_U).card := Finset.card_le_card hS_cover
      _ ≤ (S_A ∪ S_B).card + S_U.card := Finset.card_union_le _ _
      _ ≤ S_A.card + S_B.card + S_U.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 * Small.card := by omega
  -- Chernoff bound on `Small.card` using `(1 / 2) ^ |T|`
  have hchernoff : (Small.card : ℝ) * (1 / 2 : ℝ) ^ (k / 3) ≤ (3 / 2 : ℝ) ^ k := by
    calc (Small.card : ℝ) * (1 / 2 : ℝ) ^ (k / 3)
        = ∑ _T ∈ Small, (1 / 2 : ℝ) ^ (k / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ Small, (1 / 2 : ℝ) ^ T.card := by
          refine Finset.sum_le_sum fun T hT => ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hT).2
      _ ≤ ∑ T ∈ n.primeFactors.powerset, (1 / 2 : ℝ) ^ T.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.range (n.primeFactors.card + 1),
            (n.primeFactors.card.choose j : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_powerset_apply_card]
          congr 1; ext j; rw [nsmul_eq_mul]
      _ = (1 / 2 + 1 : ℝ) ^ n.primeFactors.card := by
          rw [add_pow]
          congr 1; ext j; ring
      _ = (3 / 2 : ℝ) ^ k := by
          rw [← omega_eq_primeFactors_card, hω]; norm_num
  have hSmall_le : (Small.card : ℝ) ≤ (2 : ℝ) ^ (k / 3) * (3 / 2 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k / 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hchernoff (show (0 : ℝ) ≤ (2 : ℝ) ^ (k / 3) by positivity)
    have hcancel : (2 : ℝ) ^ (k / 3) * ((Small.card : ℝ) * (1 / 2 : ℝ) ^ (k / 3)) = (Small.card : ℝ) := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    linarith
  have hS_real : (tauPerp n : ℝ) ≤ 3 * (Small.card : ℝ) := by exact_mod_cast hS_le_3Small
  linarith

private lemma g_upper_eventually :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, (g k : ℝ) < (2 - c) ^ k := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  -- For `k = 3 * q + r` with `r < 3`, compare `3 * 2^q * (3/2)^k` against `(19/10)^k`.
  -- Since `27 / 4 = 6.75 < 6.859 = (19 / 10)^3`, the ratio `(6750 / 6859)^q → 0`.
  have htend : Tendsto (fun q : ℕ => ((6750 : ℝ) / 6859) ^ q) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ q : ℕ in atTop, ((6750 : ℝ) / 6859) ^ q < 4 / 27 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨Q, hQ⟩ := hev
  refine ⟨3 * Q, fun k hk => ?_⟩
  have hg_le : (g k : ℝ) ≤ 3 * (2 : ℝ) ^ (k / 3) * (3 / 2 : ℝ) ^ k := by
    have hmem : g k ∈ {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t} :=
      Nat.sSup_mem (g_nonempty k) (g_bddAbove k)
    obtain ⟨n, hsq, hω, htau⟩ := hmem
    rw [← htau]
    exact tauPerp_le_three_mul_chernoff hsq hω
  set q := k / 3
  set r := k % 3
  have hk_eq : k = 3 * q + r := (Nat.div_add_mod k 3).symm
  have hr_le : r ≤ 2 := by omega
  have hq_ge : Q ≤ q := by omega
  have hratio := hQ q hq_ge
  have hpow_lhs : 3 * (2 : ℝ) ^ q * (3 / 2 : ℝ) ^ k ≤ (27 / 4 : ℝ) * (27 / 4 : ℝ) ^ q := by
    rw [hk_eq, pow_add, pow_mul]
    have h1 : (2 : ℝ) ^ q * ((3 / 2 : ℝ) ^ 3) ^ q = (27 / 4 : ℝ) ^ q := by
      rw [← mul_pow]; norm_num
    have h2 : (3 / 2 : ℝ) ^ r ≤ (3 / 2 : ℝ) ^ 2 :=
      pow_le_pow_right₀ (by norm_num) hr_le
    calc 3 * (2 : ℝ) ^ q * (((3 / 2 : ℝ) ^ 3) ^ q * (3 / 2 : ℝ) ^ r)
        = 3 * (3 / 2 : ℝ) ^ r * ((2 : ℝ) ^ q * ((3 / 2 : ℝ) ^ 3) ^ q) := by ring
      _ = 3 * (3 / 2 : ℝ) ^ r * (27 / 4 : ℝ) ^ q := by rw [h1]
      _ ≤ 3 * (3 / 2 : ℝ) ^ 2 * (27 / 4 : ℝ) ^ q := by
          gcongr
      _ = (27 / 4 : ℝ) * (27 / 4 : ℝ) ^ q := by ring
  have hpow_rhs : ((6859 : ℝ) / 1000) ^ q ≤ (2 - (1 : ℝ) / 10) ^ k := by
    rw [hk_eq, pow_add, pow_mul]
    have hbase : (2 - (1 : ℝ) / 10) ^ 3 = 6859 / 1000 := by norm_num
    have hr1 : (1 : ℝ) ≤ (2 - (1 : ℝ) / 10) ^ r := one_le_pow₀ (by norm_num)
    rw [hbase]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 6859 / 1000 by norm_num) q]
  have hstrict : (27 / 4 : ℝ) * (27 / 4 : ℝ) ^ q < ((6859 : ℝ) / 1000) ^ q := by
    have hpos : (0 : ℝ) < ((6859 : ℝ) / 1000) ^ q := by positivity
    have hdiv : ((27 / 4 : ℝ) / (6859 / 1000)) ^ q = ((6750 : ℝ) / 6859) ^ q := by
      congr 1; norm_num
    rw [← div_lt_one hpos, mul_div_assoc, ← div_pow, hdiv]
    linarith
  exact lt_of_le_of_lt (hg_le.trans hpow_lhs) (hstrict.trans_le hpow_rhs)

/-! ### Part 4: Main theorem -/

/--
Erdős and Simonovits (see [Er81h, p. 173]) proved
$$(2^{1/2}+o(1))^k < g(k) < (2-c)^k$$
for some constant $c>0$. We write the lower bound as: every fixed $0\leq r<\sqrt2$ satisfies
$r^k<g(k)$ for all large $k$, and the upper bound for all large $k$.
-/
theorem erdos_1100.variants.erdos_simonovits :
    (∀ r : ℝ, 0 ≤ r → r < Real.sqrt 2 → ∀ᶠ k : ℕ in atTop, r ^ k < (g k : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, (g k : ℝ) < (2 - c) ^ k := by
  refine ⟨?_, g_upper_eventually⟩
  intro r hr hlt
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk => ?_⟩
  have hpow : r ^ k < (Real.sqrt 2) ^ k := pow_lt_pow_left₀ hlt hr (by omega)
  exact hpow.trans_le (sqrt_two_pow_le_g k hk)

end Erdos1100
