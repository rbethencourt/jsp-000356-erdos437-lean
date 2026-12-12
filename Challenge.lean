module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Formal Statement: JSP-000356 / Erdős Problem #437 (Erdős–Graham 1980)

Self-contained Mathlib-only formal statement matching
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/437.lean`.
-/

@[expose] public section

open Filter Real

namespace Erdos437

/-- The number of partial products $a_1, a_1a_2, \ldots, a_1\cdots a_k$ of a finite sequence
`a = [a₁, …, a_k]` which are squares. -/
def squarePartialProducts (a : List ℕ) : ℕ :=
  ((Finset.range a.length).filter fun i ↦ IsSquare (a.take (i + 1)).prod).card

/-- `L x` is the maximal number of square partial products of a sequence
$1\leq a_1<\cdots<a_k\leq x$. -/
noncomputable def L (x : ℕ) : ℕ :=
  sSup {m | ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ Finset.Icc 1 x) ∧
    squarePartialProducts a = m}

/--
Erdős Problem #437 (`JSP-000356`, Erdős–Graham 1980):
Let $1\leq a_1<\cdots<a_k\leq x$. For any $\varepsilon > 0$, for all sufficiently large $x$,
there exists a sequence $1\leq a_1<\cdots<a_k\leq x$ with more than $x^{1-\varepsilon}$ square
partial products.
-/
theorem erdos_437 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 - ε) < L x := by
  sorry

end Erdos437
