/-
Elementary facts used in the assembly of the proof.
-/
import LinIndep.Asymptotics

open Finset

namespace LinIndep

open NonWolstenholme

/-- The product formula as an inequality: lower bounds `L_p` for the valuations at the primes of
`T`, and integrality at all other primes, give `∑_T L_p log p ≤ log |Δ|`. -/
theorem log_ge (Δ : ℚ) (hΔ : Δ ≠ 0) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (L : ℕ → ℤ)
    (hL : ∀ p ∈ T, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (-(L p)))
    (hout : ∀ p, p.Prime → p ∉ T → ∀ _ : Fact p.Prime, padicNorm p Δ ≤ 1) :
    ∑ p ∈ T, (L p : ℝ) * Real.log p ≤ Real.log |(Δ : ℝ)| := by
  set N := Δ.num.natAbs with hN
  set D := Δ.den with hD
  have habs : Real.log |(Δ : ℝ)| = Real.log N - Real.log D := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs,
      Real.log_div (by simpa [abs_eq_zero] using Rat.num_ne_zero.mpr hΔ) (by simp)]
  have hv : ∀ p, p.Prime → padicValRat p Δ = (N.factorization p : ℤ) - D.factorization p := by
    intro p hp
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    rfl
  have hval : ∀ p, p.Prime → ∀ z : ℤ, padicNorm p Δ ≤ (p : ℚ) ^ (-z) → z ≤ padicValRat p Δ := by
    intro p hp z h
    rw [padicNorm.eq_zpow_of_ne_zero hΔ,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.one_lt)] at h
    omega
  set S := T ∪ N.primeFactors ∪ D.primeFactors with hS
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · rcases mem_union.1 hp with hp | hp
      · exact hT p hp
      · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hlog : ∀ n : ℕ, n.primeFactors ⊆ S →
      Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
    intro n hn
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    apply sum_subset hn
    intro p _ hp
    have : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    simp [this]
  have hlogN := hlog N (fun p hp => mem_union_left _ (mem_union_right _ hp))
  have hlogD := hlog D (fun p hp => mem_union_right _ hp)
  calc ∑ p ∈ T, (L p : ℝ) * Real.log p
      ≤ ∑ p ∈ T, ((padicValRat p Δ : ℤ) : ℝ) * Real.log p := by
        apply sum_le_sum
        intro p hp
        have hpp := hT p hp
        have := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hpp.one_lt.le)
        have h1 : (L p : ℝ) ≤ ((padicValRat p Δ : ℤ) : ℝ) := by
          exact_mod_cast hval p hpp (L p) (hL p hp ⟨hpp⟩)
        exact mul_le_mul_of_nonneg_right h1 this
    _ ≤ ∑ p ∈ S, ((padicValRat p Δ : ℤ) : ℝ) * Real.log p := by
        apply sum_le_sum_of_subset_of_nonneg (fun p hp => mem_union_left _ (mem_union_left _ hp))
        intro p hpS hpT
        have hpp := hSp p hpS
        have h0 : (0 : ℤ) ≤ padicValRat p Δ :=
          hval p hpp 0 (by simpa using hout p hpp hpT ⟨hpp⟩)
        exact mul_nonneg (by exact_mod_cast h0) (Real.log_natCast_nonneg p)
    _ = Real.log N - Real.log D := by
        rw [hlogN, hlogD, ← sum_sub_distrib]
        refine sum_congr rfl fun p hp => ?_
        rw [hv p (hSp p hp)]
        push_cast
        ring
    _ = Real.log |(Δ : ℝ)| := habs.symm

/-- `L3` is monotone in the size of the minor. -/
theorem L3_mono (m p n n' : ℕ) (h : n ≤ n') : L3 m p n ≤ L3 m p n' := by
  unfold L3
  have : (n : ℤ) ≤ n' := by exact_mod_cast h
  omega

/-- For `p > 4m+1` there are no collisions and no samples. -/
theorem L3_nonneg (m p n : ℕ) (h : 4 * m + 1 < p) : 0 ≤ L3 m p n := by
  have hc : collCard m p = 0 := by
    unfold collCard
    rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha
    rw [mem_Icc] at ha
    omega
  have hS4 : (Sset m p 4).card = 0 := by
    unfold Sset
    rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha
    rw [mem_Icc] at ha
    omega
  have hS3 : (Sset m p 3).card = 0 := by
    unfold Sset
    rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha
    rw [mem_Icc] at ha
    omega
  unfold L3
  rw [hc, hS4, hS3]
  simp

/-- Bernoulli numbers `B_{p-3}`, `B_{p-5}` are `p`-integral, and the cast to `ZMod p` of a
`p`-integral rational vanishes iff `p` divides its numerator. -/
theorem cast_eq_zero_iff (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ∈ Zp p) :
    ((x : ℚ) : ZMod p) = 0 ↔ (p : ℤ) ∣ x.num := by
  have hd := den_ne_zero_of_mem p hx
  rw [Rat.cast_def, div_eq_zero_iff, or_iff_left hd, ZMod.intCast_zmod_eq_zero_iff_dvd]

end LinIndep
