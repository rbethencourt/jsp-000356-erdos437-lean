# JSP-000356 / Erdős Problem #437 — Complete Lean 4 Formalization

A complete, zero-`sorry`, zero-warning Lean 4 (`v4.35.0-rc2` + Mathlib `v4.35.0-rc2`) formalization of **Erdős Problem #437 (`JSP-000356`)**, posed by Paul Erdős and Ronald Graham (*Old and new problems and results in combinatorial number theory*, 1980) and resolved via Bui–Pratt–Zaharescu (2024) and Tao (2024).

- **Lean formalization author:** Ryan Bethencourt (`@rbethencourt`), developed with **Open Recursion Lean (Gen 11)** AI assistance under human direction and independent multi-kernel verification.
- **Mathematical solvers:** Hung M. Bui, Kyle Pratt, Alexandru Zaharescu (2024), and Terence Tao (2024) *(no mathematical solver claim is made by the formalization author)*.

## Target Theorem (`Erdos437.erdos_437`)

Matching `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/437.lean` word-for-word:

```lean
def squarePartialProducts (a : List ℕ) : ℕ :=
  ((Finset.range a.length).filter fun i ↦ IsSquare (a.take (i + 1)).prod).card

noncomputable def L (x : ℕ) : ℕ :=
  sSup {m | ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ Finset.Icc 1 x) ∧
    squarePartialProducts a = m}

theorem erdos_437 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 - ε) < L x
```

## Proof Architecture (Elementary Smooth-Number + `𝔽₂`-Powerset Pigeonhole)

Rather than invoking heavy analytic machinery or hyperelliptic curve estimates, we give a completely self-contained elementary proof establishing `L x > x ^ (1 - ε)` for every `ε > 0` and all sufficiently large `x`:

1. **Prime-Product Set (`injOn_prod_primesLE`):** Given `ε > 0`, fix an integer `r ≥ 2` with `1 / r < ε / 2`. For large `x`, let `B = ⌊x ^ (1 / r)⌋₊` and `P = Nat.primesLE B` (`|P| = t = π(B)`). Consider all `r`-fold products of distinct primes in `P`. By unique prime factorization, these `t.choose r` products are distinct, lie in `[1, x]`, and have all prime factors in `P`.
2. **`𝔽₂`-Powerset Pigeonhole (`exists_nonempty_square_prod_subset`):** In any finset `C` of `t + 1` nonzero `P`-smooth integers, mapping each subset `U ⊆ C` to its mod-2 prime-exponent vector in `P → ZMod 2` sends `2^(t + 1)` subsets into `2^t` vectors. Two distinct subsets share the same parity vector, so their symmetric difference `U ⊆ C` is nonempty and has `IsSquare (∏ n ∈ U, n)`.
3. **Inductive Block Concatenation (`exists_square_prefix_sublist`):** By induction on `q = ⌊(t.choose r) / (t + 1)⌋`, partitioning the sorted `r`-prime-product list into `q` disjoint blocks of size `t + 1` and concatenating the extracted square-product subsets yields a strictly increasing list `a` in `[1, x]` with `IsSquare a.prod` and `q ≤ squarePartialProducts a`, proving `q ≤ L x` (`L_ge_choose_div`).
4. **Chebyshev Lower Bound & Asymptotics (`primeCounting_ge_div_four_log`, `choose_div_ge_pow`):** Using `2^B ≤ (B + 1) * lcmUpto B` and `ψ(B) ≤ π(B) log B`, we obtain `π(B) ≥ B / (4 log B)` for `B ≥ 32`, yielding `L x ≥ C_r * x ^ ((r - 1) / r) / (log x) ^ (r - 1) - 1 > x ^ (1 - ε)` for all sufficiently large `x`.

## Reproduction & Verification

```bash
# 1. Clean build
lake build

# 2. Axiom audit
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos437.erdos_437
EOF
# Expected output:
# 'Erdos437.erdos_437' depends on axioms: [propext, Classical.choice, Quot.sound]

# 3. Multi-kernel paranoid comparator verification
lake comparator --inadvisably-no-sandbox --paranoid
```
