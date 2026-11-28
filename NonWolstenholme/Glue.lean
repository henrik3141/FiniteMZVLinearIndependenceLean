/-
Elementary glue: the signed sum over the interval as a product of two matrices, the passage
from `p`-adic norms of a nonzero rational to the size of its numerator, and the archimedean term.
-/
import NonWolstenholme.Basic

open Finset

namespace NonWolstenholme

theorem card_nodes (m h : ℕ) : (nodes m h).card = Int.natAbs ((h : ℤ) - 2 * m) := by
  unfold nodes; split_ifs with h1 <;> simp <;> omega

/-- `Gram m h = U * V` with inner dimension the number of nodes. -/
theorem gram_eq_mul {F : Type*} [Field F] (m h : ℕ) :
    Gram m h = (Matrix.of fun (i : Idx m) (n : nodes m h) =>
        (sgn m h : F) * Ef (i.1 + 1) (i.2 + 1) ((n : ℕ) : F))
      * (Matrix.of fun (n : nodes m h) (j : Idx m) => Of (j.1 + 1) (j.2 + 1) ((n : ℕ) : F)) := by
  ext i j
  simp only [Gram, Matrix.mul_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_coe_sort (nodes m h) (fun n : ℕ => Ef (i.1 + 1) (i.2 + 1) (n : F) * Of (j.1 + 1) (j.2 + 1) (n : F))).symm

/-- If `‖Δ‖_p ≤ p^{-d_p}` on a set `S` of primes and `‖Δ‖_p ≤ p^{b_p}` for all primes,
with `b_p = 0` outside `T`, then `∑_S d_p log p ≤ log |Δ| + ∑_T b_p log p`. -/
theorem log_bound (Δ : ℚ) (hΔ : Δ ≠ 0) (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d b : ℕ → ℕ)
    (hd : ∀ p ∈ S, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (-(d p : ℤ)))
    (hb : ∀ p, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (b p))
    (hbT : ∀ p, p.Prime → p ∉ T → b p = 0) :
    ∑ p ∈ S, (d p : ℝ) * Real.log p ≤ Real.log |(Δ : ℝ)| + ∑ p ∈ T, (b p : ℝ) * Real.log p := by
  set N := Δ.num.natAbs with hN
  set D := Δ.den with hD
  have hN0 : N ≠ 0 := by simp [N, Rat.num_ne_zero.mpr hΔ]
  have hD0 : D ≠ 0 := Δ.den_nz
  have habs : Real.log |(Δ : ℝ)| = Real.log N - Real.log D := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs,
      Real.log_div (by simpa [abs_eq_zero] using Rat.num_ne_zero.mpr hΔ) (by simp)]
  have hv : ∀ p, padicValRat p Δ = (multiplicity p N : ℤ) - multiplicity p D := fun p => rfl
  have hS' : ∀ p ∈ S, d p ≤ N.factorization p := by
    intro p hp
    have hpp := hS p hp
    have h := hd p hp ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_ne_zero hΔ,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hpp.one_lt), hv] at h
    rw [Nat.factorization_def _ hpp]
    omega
  have hT' : ∀ p, p.Prime → D.factorization p ≤ b p := by
    intro p hpp
    have h := hb p ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_ne_zero hΔ, ← zpow_natCast,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hpp.one_lt), hv] at h
    rw [Nat.factorization_def _ hpp]
    by_cases hpD : p ∣ D
    · have hpN : ¬ p ∣ N := fun hpN =>
        (Nat.Prime.coprime_iff_not_dvd hpp).1 (Nat.Coprime.coprime_dvd_left hpN Δ.reduced) hpD
      rw [multiplicity_eq_zero_of_not_dvd hpN] at h
      omega
    · rw [multiplicity_eq_zero_of_not_dvd hpD]; omega
  have hlogN : Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hlogD : Real.log D = ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h1 : ∑ p ∈ S, (d p : ℝ) * Real.log p ≤ Real.log N := by
    calc ∑ p ∈ S, (d p : ℝ) * Real.log p
        ≤ ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum; intro p hp
          have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hS p hp).one_lt.le)
          gcongr; exact hS' p hp
      _ ≤ ∑ p ∈ S ∪ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg subset_union_left
          intro p _ _; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
      _ = Real.log N := by
          rw [hlogN]; symm
          apply sum_subset subset_union_right
          intro p _ hp
          have : N.factorization p = 0 :=
            Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
          simp [this]
  have h2 : Real.log D ≤ ∑ p ∈ T, (b p : ℝ) * Real.log p := by
    rw [hlogD]
    calc ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p
        ≤ ∑ p ∈ D.primeFactors, (b p : ℝ) * Real.log p := by
          apply sum_le_sum; intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpp.one_lt.le)
          gcongr; exact hT' p hpp
      _ ≤ ∑ p ∈ T, (b p : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            by_contra hpT
            have h0 := hbT p hpp hpT
            have h3 := hT' p hpp
            have h4 : 0 < D.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hpp hD0 (Nat.dvd_of_mem_primeFactors hp)
            omega
          · intro p _ _; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  rw [habs]; linarith

/-- The archimedean term is `o(m²)`. -/
theorem arch_small : ∀ᶠ m : ℕ in Filter.atTop,
    Real.log ((((2 * m : ℕ) : ℝ) ^ (2 * m)) * (64000 * m) ^ (2 * m)) ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (1 / 1280000 : ℝ) * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 1280000),
      Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith)] at hx
    exact hx
  have h2 : Filter.Tendsto (fun m : ℕ => (64000 : ℝ) * m) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h3 : Real.log (2 * (m:ℝ)) ≤ Real.log (64000 * m) :=
    Real.log_le_log (by positivity) (by linarith)
  push_cast
  nlinarith

end NonWolstenholme
