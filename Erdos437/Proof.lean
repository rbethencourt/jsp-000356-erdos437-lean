module

public import Erdos437.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Proof of JSP-000356 / Erdős Problem #437

We prove `Erdos437.erdos_437`: for every `ε > 0`, for all sufficiently large `x : ℕ`,
`(x : ℝ) ^ (1 - ε) < L x`.

## Proof Overview (Elementary Smooth-Number + `𝔽₂`-Powerset Pigeonhole)

Given `ε > 0`, fix an integer `r ≥ 2` with `1 / r < ε / 2`. For large `x`, let
`B = ⌊x ^ (1 / r)⌋₊` and let `P = Nat.primesLE B` be the finset of primes `≤ B` with
cardinality `t = π(B)`.

1. **Prime-product set `S`:** Consider all products `∏ p ∈ T, p` of `r`-element subsets `T ⊆ P`.
   By unique prime factorization, these `t.choose r` products are distinct, lie in `[1, x]`, and
   have all prime factors in `P`.
2. **`𝔽₂`-powerset pigeonhole:** In any finset `C` of `t + 1` nonzero integers whose prime factors
   all lie in `P`, the map `U ↦ (p ↦ ∑ n ∈ U, (n.factorization p : ZMod 2))` sends `2^(t + 1)`
   subsets of `C` into `2^t` parity vectors over `P`. Hence two distinct subsets share the same
   parity vector, and their symmetric difference `U ⊆ C` is nonempty with `IsSquare (∏ n ∈ U, n)`.
3. **Inductive block concatenation:** Partitioning the sorted list of `S` into
   `q = ⌊(t.choose r) / (t + 1)⌋` disjoint consecutive blocks of size `t + 1` and concatenating the
   selected square-product subsets yields a strictly increasing list `a` in `[1, x]` with at least
   `q` square partial products, giving `q ≤ L x`.
4. **Chebyshev lower bound and asymptotics:** By Chebyshev's bound
   `2^B ≤ (B + 1) * lcmUpto B` and `ψ(B) ≤ π(B) log B`, we have `t ≥ B / (4 log B)` for large `B`,
   so `q ≥ c_r * x^(1 - 1/r) / (log x)^(r - 1) - 1 > x^(1 - ε)` for all sufficiently large `x`.
-/

@[expose] public section

open Filter Real Finset Nat
open scoped Classical

namespace Erdos437

section Pigeonhole

/-- If every prime factor of `N ≠ 0` occurs with even exponent, then `N` is a square. -/
private lemma isSquare_of_even_factorization {N : ℕ} (hN : N ≠ 0)
    (heven : ∀ p : ℕ, Even (N.factorization p)) : IsSquare N := by
  refine ⟨∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2), ?_⟩
  have h1 : (∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)) *
      (∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)) =
      ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    obtain ⟨k, hk⟩ := heven p
    have h2 : N.factorization p / 2 + N.factorization p / 2 = N.factorization p := by omega
    rw [h2]
  rw [h1]
  exact (Nat.prod_factorization_pow_eq_self hN).symm

/-- Symmetric difference sum in `ZMod 2` equals the sum of the two sums. -/
private lemma sum_symmDiff_zmod2 {α : Type*} [DecidableEq α] (U₁ U₂ : Finset α)
    (f : α → ZMod 2) :
    ∑ x ∈ symmDiff U₁ U₂, f x = (∑ x ∈ U₁, f x) + (∑ x ∈ U₂, f x) := by
  have hdisj_sd : Disjoint (U₁ \ U₂) (U₂ \ U₁) := disjoint_sdiff_sdiff
  have hsd : symmDiff U₁ U₂ = (U₁ \ U₂) ∪ (U₂ \ U₁) := by
    ext x
    simp [Finset.mem_symmDiff, Finset.mem_sdiff]
  have h1 : ∑ x ∈ U₁, f x = (∑ x ∈ U₁ \ U₂, f x) + (∑ x ∈ U₁ ∩ U₂, f x) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter U₁ U₂), Finset.sdiff_union_inter]
  have h2 : ∑ x ∈ U₂, f x = (∑ x ∈ U₂ \ U₁, f x) + (∑ x ∈ U₁ ∩ U₂, f x) := by
    rw [Finset.inter_comm, ← Finset.sum_union (disjoint_sdiff_inter U₂ U₁), Finset.sdiff_union_inter]
  rw [hsd, Finset.sum_union hdisj_sd, h1, h2]
  have hcancel : ∀ z : ZMod 2, z + z = 0 := fun z => by
    fin_cases z <;> decide
  calc (∑ x ∈ U₁ \ U₂, f x) + ∑ x ∈ U₂ \ U₁, f x
      = (∑ x ∈ U₁ \ U₂, f x) + ∑ x ∈ U₂ \ U₁, f x + ((∑ x ∈ U₁ ∩ U₂, f x) + ∑ x ∈ U₁ ∩ U₂, f x) := by
          rw [hcancel, add_zero]
    _ = (∑ x ∈ U₁ \ U₂, f x) + ∑ x ∈ U₁ ∩ U₂, f x + ((∑ x ∈ U₂ \ U₁, f x) + ∑ x ∈ U₁ ∩ U₂, f x) := by
          ring

/-- `𝔽₂`-powerset pigeonhole: any finset `C` of more than `P.card` nonzero integers whose prime
factors all lie in `P` contains a nonempty subset whose product is a square. -/
private lemma exists_nonempty_square_prod_subset (P C : Finset ℕ)
    (hcard : P.card < C.card)
    (hC : ∀ n ∈ C, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P) :
    ∃ U : Finset ℕ, U ⊆ C ∧ U.Nonempty ∧ IsSquare (∏ n ∈ U, n) := by
  let parityVec : Finset ℕ → (P → ZMod 2) :=
    fun U p => ∑ n ∈ U, (n.factorization p.1 : ZMod 2)
  have hdom : Fintype.card (P → ZMod 2) < C.powerset.card := by
    rw [Finset.card_powerset, Fintype.card_fun, Fintype.card_coe, ZMod.card]
    exact Nat.pow_lt_pow_right (by norm_num) hcard
  have hmaps : ∀ U ∈ C.powerset, parityVec U ∈ (Finset.univ : Finset (P → ZMod 2)) :=
    fun _ _ => Finset.mem_univ _
  obtain ⟨U₁, hU₁, U₂, hU₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simpa [Finset.card_univ] using hdom) hmaps
  rw [Finset.mem_powerset] at hU₁ hU₂
  let U : Finset ℕ := symmDiff U₁ U₂
  have hUsub : U ⊆ C := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hU₁ h
    · exact hU₂ h
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  refine ⟨U, hUsub, hUne, ?_⟩
  have hprod_ne : (∏ n ∈ U, n) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro n hn
    exact (hC n (hUsub hn)).1
  refine isSquare_of_even_factorization hprod_ne ?_
  intro p
  have hfact : (∏ n ∈ U, n).factorization p = ∑ n ∈ U, n.factorization p := by
    rw [Nat.factorization_prod (fun n hn => (hC n (hUsub hn)).1)]
    simp [Finsupp.finsetSum_apply]
  rw [hfact]
  by_cases hp : p ∈ P
  · have hzero : (∑ n ∈ U, (n.factorization p : ZMod 2)) = 0 := by
      have h1 := congr_fun heq ⟨p, hp⟩
      dsimp only [parityVec] at h1
      rw [sum_symmDiff_zmod2, h1]
      have hcancel : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
      exact hcancel _
    rw [← Nat.cast_sum] at hzero
    rw [ZMod.natCast_eq_zero_iff] at hzero
    exact even_iff_two_dvd.mpr hzero
  · have hsum0 : ∑ n ∈ U, n.factorization p = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      by_contra hnz
      have hmem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors_of_ne_zero (hC n (hUsub hn)).1 |>.mpr
          ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz),
           (Nat.Prime.dvd_iff_one_le_factorization
             (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
             (hC n (hUsub hn)).1).mpr (Nat.pos_of_ne_zero hnz)⟩
      exact hp ((hC n (hUsub hn)).2 p hmem)
    rw [hsum0]
    exact ⟨0, rfl⟩

end Pigeonhole

section BlockConcat

/-- A sorted finset of naturals is strictly increasing (`Pairwise (· < ·)`). -/
private lemma pairwise_lt_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this
    omega
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

/-- Helper: `squarePartialProducts (a₁ ++ a₂) ≥ squarePartialProducts a₁ + 1` whenever `a₂` is
nonempty and `(a₁ ++ a₂).prod` is a square. -/
private lemma squarePartialProducts_append_ge_succ (a₁ a₂ : List ℕ)
    (ha₂ : a₂ ≠ []) (hsq : IsSquare (a₁ ++ a₂).prod) :
    squarePartialProducts a₁ + 1 ≤ squarePartialProducts (a₁ ++ a₂) := by
  unfold squarePartialProducts
  set S₁ := (Finset.range a₁.length).filter (fun i => IsSquare (a₁.take (i + 1)).prod)
  set S₂ := (Finset.range (a₁ ++ a₂).length).filter (fun i => IsSquare ((a₁ ++ a₂).take (i + 1)).prod)
  set idx := a₁.length + a₂.length - 1
  have ha₂_pos : 0 < a₂.length := List.length_pos_of_ne_nil ha₂
  have hsub : insert idx S₁ ⊆ S₂ := by
    intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by simp [idx]; omega, ?_⟩
      have hlen : idx + 1 = (a₁ ++ a₂).length := by simp [idx]; omega
      rw [hlen, List.take_length]
      exact hsq
    · rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by simp; omega, ?_⟩
      have htake : (a₁ ++ a₂).take (i + 1) = a₁.take (i + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      rw [htake]
      exact hi.2
  have hnotmem : idx ∉ S₁ := by
    intro h
    rw [Finset.mem_filter, Finset.mem_range] at h
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem] at hcard
  omega

/-- Inductive block-concatenation lemma: from a strictly increasing list `s` of at least
`q * (P.card + 1)` elements in `[1, x]` with all prime factors in `P`, we extract a strictly
increasing sublist `a` whose full product is a square and which has at least `q` square partial
products. -/
private lemma exists_square_prefix_sublist (P : Finset ℕ) (x : ℕ) :
    ∀ (q : ℕ) (s : List ℕ),
      s.Pairwise (· < ·) →
      (∀ n ∈ s, n ∈ Finset.Icc 1 x ∧ ∀ p ∈ n.primeFactors, p ∈ P) →
      q * (P.card + 1) ≤ s.length →
      ∃ a : List ℕ,
        a.Pairwise (· < ·) ∧
        (∀ n ∈ a, n ∈ s) ∧
        IsSquare a.prod ∧
        q ≤ squarePartialProducts a := by
  intro q
  induction q with
  | zero =>
    intro s _ _ _
    exact ⟨[], List.Pairwise.nil, by simp, ⟨1, rfl⟩, Nat.zero_le _⟩
  | succ q ih =>
    intro s hs hprop hlen
    set k := q * (P.card + 1)
    set s₁ := s.take k
    set s₂ := s.drop k
    have hsplit : s₁ ++ s₂ = s := List.take_append_drop k s
    have hpw_split : (s₁ ++ s₂).Pairwise (· < ·) := by rwa [hsplit]
    rw [List.pairwise_append] at hpw_split
    obtain ⟨hs₁, hs₂, hlt₁₂⟩ := hpw_split
    have hs₁_len : s₁.length = k := List.length_take_of_le (by
      have : k ≤ (q + 1) * (P.card + 1) := by
        simp only [k]; nlinarith
      exact this.trans hlen)
    have hs₂_len : P.card + 1 ≤ s₂.length := by
      have htot : s₁.length + s₂.length = s.length := by
        rw [← List.length_append, hsplit]
      have : (q + 1) * (P.card + 1) = k + (P.card + 1) := by simp only [k]; ring
      omega
    have hprop₁ : ∀ n ∈ s₁, n ∈ Finset.Icc 1 x ∧ ∀ p ∈ n.primeFactors, p ∈ P :=
      fun n hn => hprop n (hsplit ▸ List.mem_append_left s₂ hn)
    obtain ⟨a₁, ha₁_pw, ha₁_mem, ha₁_sq, ha₁_cnt⟩ := ih s₁ hs₁ hprop₁ (le_of_eq hs₁_len.symm)
    -- Apply F₂-powerset pigeonhole to s₂.toFinset
    have hs₂_nodup : s₂.Nodup := hs₂.imp fun h => _root_.ne_of_lt h
    let C : Finset ℕ := s₂.toFinset
    have hC_card : P.card < C.card := by
      rw [List.toFinset_card_of_nodup hs₂_nodup]
      omega
    have hC_prop : ∀ n ∈ C, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
      intro n hn
      have hn' : n ∈ s₂ := List.mem_toFinset.mp hn
      have h := hprop n (hsplit ▸ List.mem_append_right s₁ hn')
      exact ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, h.2⟩
    obtain ⟨U, hUsub, hUne, hUsq⟩ := exists_nonempty_square_prod_subset P C hC_card hC_prop
    let a₂ : List ℕ := U.sort (· ≤ ·)
    have ha₂_pw : a₂.Pairwise (· < ·) := pairwise_lt_sort U
    have ha₂_mem : ∀ n ∈ a₂, n ∈ s₂ := by
      intro n hn
      have hnU : n ∈ U := (Finset.mem_sort (· ≤ ·)).mp hn
      exact List.mem_toFinset.mp (hUsub hnU)
    have ha₂_ne : a₂ ≠ [] := by
      intro hemp
      obtain ⟨u, hu⟩ := hUne
      have : u ∈ a₂ := (Finset.mem_sort (· ≤ ·)).mpr hu
      rw [hemp] at this
      exact nomatch this
    have ha₂_prod : a₂.prod = ∏ n ∈ U, n := by
      have h1 : (a₂ : Multiset ℕ) = U.val := Finset.sort_eq U (· ≤ ·)
      rw [← Multiset.prod_coe, h1]
      exact Finset.prod_val U
    have ha₂_sq : IsSquare a₂.prod := ha₂_prod ▸ hUsq
    refine ⟨a₁ ++ a₂, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨ha₁_pw, ha₂_pw, fun u hu v hv => hlt₁₂ u (ha₁_mem u hu) v (ha₂_mem v hv)⟩
    · intro n hn
      rw [List.mem_append] at hn
      rcases hn with h | h
      · exact hsplit ▸ List.mem_append_left s₂ (ha₁_mem n h)
      · exact hsplit ▸ List.mem_append_right s₁ (ha₂_mem n h)
    · rw [List.prod_append]
      exact ha₁_sq.mul ha₂_sq
    · have hstep := squarePartialProducts_append_ge_succ a₁ a₂ ha₂_ne
        (by rw [List.prod_append]; exact ha₁_sq.mul ha₂_sq)
      omega

end BlockConcat

section SmoothConstruction

/-- Every list strictly increasing in `Finset.Icc 1 x` has at most `x` square partial products,
so the set defining `L x` is bounded above. -/
private lemma bddAbove_L_set (x : ℕ) :
    BddAbove {m | ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ Finset.Icc 1 x) ∧
      squarePartialProducts a = m} := by
  refine ⟨x, ?_⟩
  rintro m ⟨a, ha_pw, ha_mem, rfl⟩
  have h1 : squarePartialProducts a ≤ a.length := by
    unfold squarePartialProducts
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hnd : a.Nodup := ha_pw.imp fun h => _root_.ne_of_lt h
  have h2 : a.length ≤ x := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : a.toFinset ⊆ Finset.Icc 1 x := fun n hn => ha_mem n (List.mem_toFinset.mp hn)
    exact (Finset.card_le_card hsub).trans (by simp)
  exact h1.trans h2

/-- The product map `T ↦ ∏ p ∈ T, p` is injective on `r`-subsets of `Nat.primesLE B`. -/
private lemma injOn_prod_primesLE (B r : ℕ) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) ((Nat.primesLE B).powersetCard r : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
  ext q
  constructor
  · intro hq
    have hqp : q.Prime := Nat.prime_of_mem_primesLE (hT₁.1 hq)
    have hdvd : q ∣ ∏ p ∈ T₂, p := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem _ hq
    obtain ⟨p, hpT₂, hqp_dvd⟩ := hqp.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have hpp : p.Prime := Nat.prime_of_mem_primesLE (hT₂.1 hpT₂)
    have hq_eq_p : q = p := (hpp.eq_one_or_self_of_dvd q hqp_dvd).resolve_left hqp.ne_one
    exact hq_eq_p ▸ hpT₂
  · intro hq
    have hqp : q.Prime := Nat.prime_of_mem_primesLE (hT₂.1 hq)
    have hdvd : q ∣ ∏ p ∈ T₁, p := by
      rw [heq]
      exact Finset.dvd_prod_of_mem _ hq
    obtain ⟨p, hpT₁, hqp_dvd⟩ := hqp.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have hpp : p.Prime := Nat.prime_of_mem_primesLE (hT₁.1 hpT₁)
    have hq_eq_p : q = p := (hpp.eq_one_or_self_of_dvd q hqp_dvd).resolve_left hqp.ne_one
    exact hq_eq_p ▸ hpT₁

/-- Main combinatorial lower bound: whenever `B ^ r ≤ x`, we have
`((Nat.primeCounting B).choose r) / (Nat.primeCounting B + 1) ≤ L x`. -/
private lemma L_ge_choose_div (x B r : ℕ) (hBr : B ^ r ≤ x) :
    ((Nat.primeCounting B).choose r) / (Nat.primeCounting B + 1) ≤ L x := by
  let P := Nat.primesLE B
  let S := (P.powersetCard r).image (fun T => ∏ p ∈ T, p)
  have hScard : S.card = (Nat.primeCounting B).choose r := by
    rw [Finset.card_image_of_injOn (injOn_prod_primesLE B r), Finset.card_powersetCard,
      Nat.primesLE_card_eq_primeCounting]
  let s := S.sort (· ≤ ·)
  have hs_pw : s.Pairwise (· < ·) := pairwise_lt_sort S
  have hs_len : s.length = (Nat.primeCounting B).choose r := by
    rw [Finset.length_sort, hScard]
  have hs_prop : ∀ n ∈ s, n ∈ Finset.Icc 1 x ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
    intro n hn
    have hnS : n ∈ S := (Finset.mem_sort (· ≤ ·)).mp hn
    rw [Finset.mem_image] at hnS
    obtain ⟨T, hT, rfl⟩ := hnS
    rw [Finset.mem_powersetCard] at hT
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Nat.prime_of_mem_primesLE (hT.1 hp)).ne_zero)
    · calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, B := by
            gcongr with p hp
            exact Nat.le_of_mem_primesLE (hT.1 hp)
        _ = B ^ T.card := Finset.prod_const B
        _ = B ^ r := by rw [hT.2]
        _ ≤ x := hBr
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ ∏ q ∈ T, q := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hqT, hpq⟩ := hpp.prime.dvd_finsetProd_iff _ |>.mp hdvd
      have hqp : q.Prime := Nat.prime_of_mem_primesLE (hT.1 hqT)
      have hp_eq_q : p = q := (hqp.eq_one_or_self_of_dvd p hpq).resolve_left hpp.ne_one
      exact hp_eq_q ▸ hT.1 hqT
  set q := ((Nat.primeCounting B).choose r) / (Nat.primeCounting B + 1)
  have hq_le : q * (P.card + 1) ≤ s.length := by
    rw [hs_len, Nat.primesLE_card_eq_primeCounting]
    exact Nat.div_mul_le_self _ _
  obtain ⟨a, ha_pw, ha_mem, _, ha_cnt⟩ :=
    exists_square_prefix_sublist P x q s hs_pw hs_prop hq_le
  have hmem_L : squarePartialProducts a ∈
      {m | ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ Finset.Icc 1 x) ∧
        squarePartialProducts a = m} :=
    ⟨a, ha_pw, fun n hn => (hs_prop n (ha_mem n hn)).1, rfl⟩
  exact ha_cnt.trans (le_csSup (bddAbove_L_set x) hmem_L)

end SmoothConstruction

section ChebyshevAndAsymptotics

/-- Elementary Chebyshev lower bound: for all `B ≥ 32`, `B / (4 * log B) ≤ π(B)`. -/
private lemma primeCounting_ge_div_four_log (B : ℕ) (hB : 32 ≤ B) :
    (B : ℝ) / (4 * Real.log B) ≤ (Nat.primeCounting B : ℝ) := by
  have hBpos : (0 : ℝ) < B := by positivity
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [div_le_iff₀ (by positivity)]
  -- From 2^B ≤ (B + 1) * lcmUpto B, take logs
  have hcheb : (2 : ℝ) ^ B ≤ ((B : ℝ) + 1) * (Nat.lcmUpto B : ℝ) := by
    exact_mod_cast Chebyshev.two_pow_le_mul_lcmUpto B
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto B : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos B
  have hlog_ineq : (B : ℝ) * Real.log 2 ≤ Real.log ((B : ℝ) + 1) + Chebyshev.psi B := by
    have h1 := Real.log_le_log (by positivity) hcheb
    rw [Real.log_pow, Real.log_mul (by positivity) hlcm_pos.ne', ← Chebyshev.psi_eq_log_lcmUpto] at h1
    exact h1
  have hpsi : Chebyshev.psi B ≤ (Nat.primeCounting B : ℝ) * Real.log B :=
    Chebyshev.psi_le_primeCounting_mul_log B
  -- Bound log (B + 1) ≤ log 16 + (B + 1) / 16 - 1
  have hlogB1 : Real.log ((B : ℝ) + 1) ≤ 4 * Real.log 2 + ((B : ℝ) + 1) / 16 - 1 := by
    have h1 : Real.log (((B : ℝ) + 1) / 16) ≤ ((B : ℝ) + 1) / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB32 : (32 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  nlinarith

/-- Lower bound on `((t.choose r : ℝ) / (t + 1))` for `2 * r ≤ t`. -/
private lemma choose_div_ge_pow (t r : ℕ) (hr : 2 ≤ r) (ht : 2 * r ≤ t) :
    (t : ℝ) ^ (r - 1) / ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) ≤
      ((t.choose r : ℝ) / ((t : ℝ) + 1)) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hrfact_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  -- t.choose r * r! = t.descFactorial r ≥ (t - r + 1)^r ≥ (t/2)^r
  have hdesc : (t - r) ^ r ≤ t.descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (t - r) ^ r = ∏ _i ∈ Finset.range r, (t - r) := by simp [Finset.prod_const]
      _ ≤ ∏ i ∈ Finset.range r, (t - i) := by
          gcongr with i hi
          rw [Finset.mem_range] at hi
          omega
  have hchoose_mul : (t - r : ℝ) ^ r ≤ (t.choose r : ℝ) * (r.factorial : ℝ) := by
    have h1 : t.choose r * r.factorial = t.descFactorial r := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : (t - r) ^ r ≤ t.choose r * r.factorial := h1 ▸ hdesc
    have h3 : ((t - r : ℕ) : ℝ) = (t : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    rw [← h3]
    exact_mod_cast h2
  have hhalf : (t : ℝ) / 2 ≤ (t : ℝ) - (r : ℝ) := by
    have : (2 * r : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hpow_half : ((t : ℝ) / 2) ^ r ≤ (t.choose r : ℝ) * (r.factorial : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hhalf r).trans hchoose_mul
  have ht1 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsplit : (t : ℝ) ^ r = (t : ℝ) ^ (r - 1) * (t : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2pow : (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ r * 2 := by rw [pow_succ]
  rw [div_pow] at hpow_half
  have hmul : (t : ℝ) ^ r ≤ (2 : ℝ) ^ r * ((t.choose r : ℝ) * (r.factorial : ℝ)) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hpow_half
  calc (t : ℝ) ^ (r - 1) * ((t : ℝ) + 1)
      ≤ (t : ℝ) ^ (r - 1) * (2 * (t : ℝ)) := by gcongr
    _ = 2 * (t : ℝ) ^ r := by rw [hsplit]; ring
    _ ≤ 2 * ((2 : ℝ) ^ r * ((t.choose r : ℝ) * (r.factorial : ℝ))) := by gcongr
    _ = (t.choose r : ℝ) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by rw [h2pow]; ring

/--
Erdős Problem #437 (`JSP-000356`, Erdős–Graham 1980):
Let $1\leq a_1<\cdots<a_k\leq x$. For any $\varepsilon > 0$, for all sufficiently large $x$,
there exists a sequence $1\leq a_1<\cdots<a_k\leq x$ with more than $x^{1-\varepsilon}$ square
partial products.
-/
theorem erdos_437 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 - ε) < L x := by
  intro ε hε
  -- Choose fixed integer r ≥ 2 with 1 / r < ε / 2
  set r : ℕ := max 2 (Nat.ceil (2 / ε) + 1)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hinv_lt : (1 : ℝ) / (r : ℝ) < ε / 2 := by
    have h1 : 2 / ε < (r : ℝ) := by
      have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have hrge : (Nat.ceil (2 / ε) + 1 : ℕ) ≤ r := le_max_right _ _
      have hrge' : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hrge
      linarith
    rw [div_lt_div_iff₀ hr_pos (by norm_num)]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hδ_pos : 0 < ε - 1 / (r : ℝ) := by linarith
  have hexp_pos : 0 < (r - 1 : ℝ) / (r : ℝ) := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    positivity
  -- Constant C_r > 0 from the combinatorial bound
  set C : ℝ := 1 / ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ) * (8 : ℝ) ^ (r - 1))
  have hC_pos : 0 < C := by positivity
  -- Asymptotic ingredients via isLittleO_log_rpow_rpow_atTop
  have hlo1 : (fun x : ℝ => (Real.log x) ^ ((r - 1 : ℕ) : ℝ)) =o[atTop]
      (fun x : ℝ => x ^ (ε - 1 / (r : ℝ))) :=
    isLittleO_log_rpow_rpow_atTop ((r - 1 : ℕ) : ℝ) hδ_pos
  have hlo2 : (fun x : ℝ => (Real.log x) ^ ((r - 1 : ℕ) : ℝ)) =o[atTop]
      (fun x : ℝ => x ^ (((r : ℝ) - 1) / (r : ℝ))) :=
    isLittleO_log_rpow_rpow_atTop ((r - 1 : ℕ) : ℝ) hexp_pos
  have hlo3 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / (r : ℝ))) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hev1 : ∀ᶠ x : ℕ in atTop,
      (Real.log (x : ℝ)) ^ (r - 1) ≤ (C / 2) * (x : ℝ) ^ (ε - 1 / (r : ℝ)) := by
    have h := tendsto_natCast_atTop_atTop.eventually (hlo1.bound (show (0 : ℝ) < C / 2 by positivity))
    filter_upwards [h, eventually_ge_atTop 2] with x hx _hx2
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ x) _),
      Real.rpow_natCast] at hx
    exact (le_abs_self _).trans hx
  have hev2 : ∀ᶠ x : ℕ in atTop,
      (Real.log (x : ℝ)) ^ (r - 1) ≤ (C / 3) * (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
    have h := tendsto_natCast_atTop_atTop.eventually (hlo2.bound (show (0 : ℝ) < C / 3 by positivity))
    filter_upwards [h, eventually_ge_atTop 2] with x hx _hx2
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ x) _),
      Real.rpow_natCast] at hx
    exact (le_abs_self _).trans hx
  have hev3 : ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) ≤ (1 / (16 * (r : ℝ))) * (x : ℝ) ^ (1 / (r : ℝ)) := by
    have h := tendsto_natCast_atTop_atTop.eventually
      (hlo3.bound (show (0 : ℝ) < 1 / (16 * (r : ℝ)) by positivity))
    filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
    have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
    have hlog_nn : 0 ≤ Real.log (x : ℝ) := (Real.log_pos hx1).le
    simp only [Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ x) _)] at hx
    exact hx
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop (33 ^ r)] with x hx1 hx2 hx3 hxbig
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : 1 ≤ 33 ^ r := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 0 < x)
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by
    have : 33 ^ 2 ≤ 33 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
    exact_mod_cast (by omega : 1 < x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
  -- Set B = ⌊x^(1/r)⌋₊
  set B : ℕ := Nat.floor ((x : ℝ) ^ (1 / (r : ℝ)))
  have hxr_ge33 : (33 : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) := by
    have h33 : ((33 : ℝ) ^ r) ≤ (x : ℝ) := by exact_mod_cast hxbig
    calc (33 : ℝ) = ((33 : ℝ) ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ = ((33 : ℝ) ^ r) ^ (1 / (r : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (x : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (by positivity) h33 (by positivity)
  have hB32 : 32 ≤ B := by
    have : 33 ≤ B := Nat.le_floor hxr_ge33
    omega
  have hBr : B ^ r ≤ x := by
    have hBle : (B : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) := Nat.floor_le (by positivity)
    have hpow : (B : ℝ) ^ r ≤ ((x : ℝ) ^ (1 / (r : ℝ))) ^ r :=
      pow_le_pow_left₀ (by positivity) hBle r
    rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / (r : ℝ))) r, ← Real.rpow_mul hx_pos.le,
      one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hpow
    exact_mod_cast hpow
  have hB_half : (x : ℝ) ^ (1 / (r : ℝ)) / 2 ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / (r : ℝ)))
    linarith
  have hB_le_x : (B : ℝ) ≤ (x : ℝ) := by
    have h1 : B ≤ B ^ r := Nat.le_self_pow (by omega) B
    exact_mod_cast h1.trans hBr
  have hlogB_le : Real.log (B : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hB_le_x
  have hlogB_pos : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  -- Lower bound on t = π(B)
  set t : ℕ := Nat.primeCounting B
  have ht_ge : (x : ℝ) ^ (1 / (r : ℝ)) / (8 * Real.log (x : ℝ)) ≤ (t : ℝ) := by
    have hcheb := primeCounting_ge_div_four_log B hB32
    calc (x : ℝ) ^ (1 / (r : ℝ)) / (8 * Real.log (x : ℝ))
        = ((x : ℝ) ^ (1 / (r : ℝ)) / 2) / (4 * Real.log (x : ℝ)) := by ring
      _ ≤ (B : ℝ) / (4 * Real.log (x : ℝ)) := by gcongr
      _ ≤ (B : ℝ) / (4 * Real.log (B : ℝ)) := by gcongr
      _ ≤ (t : ℝ) := hcheb
  have ht_2r : 2 * r ≤ t := by
    have h1 : (2 * r : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) / (8 * Real.log (x : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 * r : ℝ) * (8 * Real.log (x : ℝ)) = (16 * (r : ℝ)) * Real.log (x : ℝ) := by ring
      rw [this]
      have hx3' := mul_le_mul_of_nonneg_left hx3 (show (0 : ℝ) ≤ 16 * (r : ℝ) by positivity)
      calc (16 * (r : ℝ)) * Real.log (x : ℝ)
          ≤ (16 * (r : ℝ)) * (1 / (16 * (r : ℝ)) * (x : ℝ) ^ (1 / (r : ℝ))) := hx3'
        _ = (x : ℝ) ^ (1 / (r : ℝ)) := by field_simp
    exact_mod_cast h1.trans ht_ge
  -- Combine combinatorial bound + choose bound + Chebyshev bound
  have hL_nat : (t.choose r) / (t + 1) ≤ L x := L_ge_choose_div x B r hBr
  have hdiv_real : (t.choose r : ℝ) / ((t : ℝ) + 1) - 1 ≤ (((t.choose r) / (t + 1) : ℕ) : ℝ) := by
    have hmod := Nat.div_add_mod (t.choose r) (t + 1)
    have hlt : t.choose r % (t + 1) < t + 1 := Nat.mod_lt _ (Nat.succ_pos t)
    have h1 : (t.choose r : ℝ) < (((t.choose r) / (t + 1) : ℕ) : ℝ) * ((t : ℝ) + 1) + ((t : ℝ) + 1) := by
      have hnat : t.choose r < (t + 1) * (t.choose r / (t + 1)) + (t + 1) := by omega
      have hcast : (t.choose r : ℝ) < (((t + 1) * (t.choose r / (t + 1)) + (t + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have h2 : (t.choose r : ℝ) / ((t : ℝ) + 1) < (((t.choose r) / (t + 1) : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hL_real : (t : ℝ) ^ (r - 1) / ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) - 1 ≤ (L x : ℝ) := by
    have h1 := choose_div_ge_pow t r hr2 ht_2r
    have h2 : (((t.choose r) / (t + 1) : ℕ) : ℝ) ≤ (L x : ℝ) := by exact_mod_cast hL_nat
    linarith
  -- Substitute t ≥ x^(1/r) / (8 log x)
  have hmain_ge : C * (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) / (Real.log (x : ℝ)) ^ (r - 1) - 1 ≤
      (L x : ℝ) := by
    have hpow_t : ((x : ℝ) ^ (1 / (r : ℝ)) / (8 * Real.log (x : ℝ))) ^ (r - 1) ≤ (t : ℝ) ^ (r - 1) :=
      pow_le_pow_left₀ (by positivity) ht_ge (r - 1)
    have hxr_pow : ((x : ℝ) ^ (1 / (r : ℝ))) ^ (r - 1) = (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / (r : ℝ))) (r - 1), ← Real.rpow_mul hx_pos.le]
      congr 1
      have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
      rw [hsub]
      ring
    have heq_lhs : C * (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) / (Real.log (x : ℝ)) ^ (r - 1) =
        (((x : ℝ) ^ (1 / (r : ℝ)) / (8 * Real.log (x : ℝ))) ^ (r - 1)) /
          ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by
      rw [div_pow, mul_pow, hxr_pow]
      simp only [C]
      field_simp
    have hstep : C * (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) / (Real.log (x : ℝ)) ^ (r - 1) ≤
        (t : ℝ) ^ (r - 1) / ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by
      rw [heq_lhs]
      gcongr
    linarith
  -- Finally, show C * x^((r-1)/r) / (log x)^(r-1) > 1 + x^(1 - ε)
  set Q : ℝ := C * (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) / (Real.log (x : ℝ)) ^ (r - 1)
  have hQ_ge_3 : 3 ≤ Q := by
    simp only [Q]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hQ_ge_2x : 2 * (x : ℝ) ^ (1 - ε) ≤ Q := by
    simp only [Q]
    rw [le_div_iff₀ (by positivity)]
    have hpow_mul : (x : ℝ) ^ (1 - ε) * (x : ℝ) ^ (ε - 1 / (r : ℝ)) =
        (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ 2 * (x : ℝ) ^ (1 - ε) by positivity)
    calc 2 * (x : ℝ) ^ (1 - ε) * (Real.log (x : ℝ)) ^ (r - 1)
        ≤ 2 * (x : ℝ) ^ (1 - ε) * (C / 2 * (x : ℝ) ^ (ε - 1 / (r : ℝ))) := hmul
      _ = C * ((x : ℝ) ^ (1 - ε) * (x : ℝ) ^ (ε - 1 / (r : ℝ))) := by ring
      _ = C * (x : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by rw [hpow_mul]
  linarith

end ChebyshevAndAsymptotics

end Erdos437
