/-
First assertion of the Main Theorem of *There are infinitely many non-Wolstenholme and non-Wieferich primes*:
there are infinitely many primes `p` that do not divide the numerator of `B_{p-3}`.
-/
import NonWolstenholme.Reduction
import NonWolstenholme.Interval
import NonWolstenholme.Sixth
import NonWolstenholme.RankVal
import NonWolstenholme.Interp
import NonWolstenholme.Asymp
import NonWolstenholme.Glue

open Finset

namespace NonWolstenholme

/-- At a Wolstenholme prime `p > 6m+1` the reduction of `K_m` is the signed interval sum. -/
theorem red_Kz_of_W (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpm : 6 * m + 1 < p) (hW : IsW p) :
    (Kz (p := p) m).map (red p) = Gram m (p / 6) := by
  rw [Kz_map_red m hpm, K_mod_p m p hpm, sixth_vanish p (by omega) hW]
  simp

/-- The rank bound at a Wolstenholme prime, as a bound for the `p`-adic norm. -/
theorem padicNorm_det_Kq_W (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpm : 6 * m + 1 < p)
    (hW : IsW p) :
    padicNorm p (Kq m).det ≤
      (p : ℚ) ^ ((Int.natAbs (((p / 6 : ℕ) : ℤ) - 2 * m) : ℤ) - (m * 2 : ℕ)) := by
  rw [det_Kq_eq m hpm]
  have h := padicNorm_det_le_of_red p (Kz m) _ _
    ((red_Kz_of_W m p hm hpm hW).trans (gram_eq_mul m (p / 6)))
  simpa [Fintype.card_coe, card_nodes, Fintype.card_prod] using h

/-- The determinant is nonzero when `q = 24m+1` is a Wolstenholme prime. -/
theorem det_Kq_ne_zero (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (hm : 1 ≤ m) (hW : IsW q) :
    (Kq m).det ≠ 0 := by
  have hpm : 6 * m + 1 < q := by omega
  rw [det_Kq_eq (p := q) m hpm]
  intro h0
  have h1 := red_det_Kz (p := q) m hpm
  rw [K_mod_p m q hpm, sixth_vanish q (by omega) hW,
    show q / 6 = 4 * m by omega] at h1
  have h2 : (Kz (p := q) m).det = 0 := Subtype.ext h0
  apply det_gram_ne_zero m q hq
  simpa [h2] using h1.symm

theorem denBound_eq_zero (m p : ℕ) (hp : 6 * m + 1 < p) : denBound m p = 0 := by
  unfold denBound
  rw [if_neg (show ¬ p ≤ 2 * m by omega)]
  simp only [mul_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_Icc]
  right
  intro a ha
  omega

/-- **Main Theorem A.** There are infinitely many primes `p` with `p ∤ num(B_{p-3})`. -/
theorem infinite_nonWolstenholme : {p : ℕ | p.Prime ∧ ¬ IsW p}.Infinite := by
  intro hfin
  obtain ⟨P0, hP0⟩ := hfin.bddAbove
  have hWall : ∀ p, p.Prime → P0 < p → IsW p := fun p hp hlt => by
    by_contra h
    exact absurd (hP0 ⟨hp, h⟩) (not_le.2 hlt)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((lower_sum (1 / 20) (by norm_num)).and ((upper_sum (1 / 20) (by norm_num)).and arch_small))
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 24) (a := 1) isUnit_one (24 * (M + P0 + 2))
  have hq24 : q % 24 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' q 1 24).1 (by simpa using hqmod)
    simpa using this
  set m := q / 24 with hmdef
  have hq : q = 24 * m + 1 := by omega
  have hmM : M ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmP : P0 < 6 * m + 1 := by omega
  obtain ⟨hL, hU, hA⟩ := hM m hmM
  have : Fact q.Prime := ⟨hqp⟩
  set Δ := (Kq m).det
  have hΔ : Δ ≠ 0 := det_Kq_ne_zero m q hq (by omega) (hWall q hqp (by omega))
  set S := (Ioo (6 * m + 1) (24 * m)).filter Nat.Prime
  set T := (Iic (6 * m + 1)).filter Nat.Prime
  set d : ℕ → ℕ := fun p => ((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m|).toNat
  have hdS : ∀ p ∈ S, ((d p : ℕ) : ℤ) = (2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| := by
    intro p hp
    simp only [S, mem_filter, mem_Ioo] at hp
    have : |((p / 6 : ℕ) : ℤ) - 2 * m| ≤ 2 * m := by
      rw [abs_le]; constructor <;> omega
    simp only [d]
    omega
  have key := log_bound Δ hΔ S T (fun p hp => (mem_filter.1 hp).2) d (denBound m)
    (fun p hp _ => by
      have hp' := mem_filter.1 hp
      have h := padicNorm_det_Kq_W m p (by omega) (by simp at hp'; omega)
        (hWall p hp'.2 (by simp at hp'; omega))
      convert h using 2
      have := hdS p hp
      rw [Int.natCast_natAbs]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith)
    (fun p _ => padicNorm_det_Kq_le m p hm2)
    (fun p hpp hpT => denBound_eq_zero m p (by
      by_contra h
      exact hpT (mem_filter.2 ⟨mem_Iic.2 (by omega), hpp⟩)))
  have hLd : ∑ p ∈ S, (d p : ℝ) * Real.log p =
      ∑ p ∈ S, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p := by
    refine sum_congr rfl fun p hp => ?_
    rw [← hdS p hp]; push_cast; ring
  have harch : Real.log |(Δ : ℝ)| ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hA
    have := abs_det_Kq_le m (by omega)
    have h' : ((|Δ| : ℚ) : ℝ) ≤ ((((2 * m : ℕ) : ℚ) ^ (2 * m) * (64000 * m) ^ (2 * m) : ℚ) : ℝ) :=
      by exact_mod_cast this
    simpa using h'
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  linarith [hLd ▸ key]

end NonWolstenholme
