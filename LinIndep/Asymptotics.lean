/-
The sum over the primes of the lower bounds for the valuations: by the prime number theorem it is at
least `m²/24` for large `m`.
-/
import LinIndep.Defs
import NonWolstenholme.Asymp

open Finset

namespace LinIndep

open NonWolstenholme

/-- The lower bound used at the prime `p`. -/
noncomputable def lowBd (m p N0 : ℕ) : ℤ :=
  if p ≤ m then -((10 * m * Nat.log p (4 * m + 1) + 2 * m * padicValNat p N0 : ℕ) : ℤ)
  else L3 m p (2 * m - 6)

namespace AsymptoticsAux

open Real Filter Topology Chebyshev

/-! ### Bounds for the cardinalities in `L3` -/

lemma collCard_le (m p : ℕ) : collCard m p ≤ m + 1 - (p - m) := by
  unfold collCard
  calc _ ≤ (Icc (p - m) m).card := by
        apply card_le_card; intro a; simp only [mem_filter, mem_Icc]; omega
    _ = _ := by simp

lemma Sset_le_one (m p d : ℕ) : (Sset m p d).card ≤ m - p / d := by
  unfold Sset
  calc _ ≤ (Ioc (p / d) m).card := by
        apply card_le_card; intro a; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    _ = _ := by simp

lemma Sset_le_two (m p d : ℕ) : (Sset m p d).card ≤ p - m - 1 - p / d := by
  unfold Sset
  calc _ ≤ (Ioc (p / d) (p - m - 1)).card := by
        apply card_le_card; intro a; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    _ = _ := by simp

lemma Nset_le_one (m p : ℕ) : (Nset m p).card ≤ p / 3 - p / 4 := by
  unfold Nset
  calc _ ≤ (Ioc (p / 4) (p / 3)).card := card_filter_le _ _
    _ = _ := by simp

lemma Nset_le_two (m p : ℕ) : (Nset m p).card ≤ p / 3 - m := by
  unfold Nset
  calc _ ≤ (Ioc m (p / 3)).card := by
        apply card_le_card; intro a; simp only [mem_filter, mem_Ioc]; omega
    _ = _ := by simp

/-! ### The pointwise lower bound for `L3` at `m < p ≤ 24m` -/

lemma collCard_le' (m p : ℕ) (h : m < p) : collCard m p + p ≤ 2 * m + 1 ∨ collCard m p = 0 := by
  have := collCard_le m p; omega

lemma Sset_le_one' (m p d : ℕ) : (Sset m p d).card + p / d ≤ m ∨ (Sset m p d).card = 0 := by
  have := Sset_le_one m p d; omega

lemma Sset_le_two' (m p d : ℕ) :
    (Sset m p d).card + p / d + m + 1 ≤ p ∨ (Sset m p d).card = 0 := by
  have := Sset_le_two m p d; omega

lemma Nset_le_one' (m p : ℕ) : (Nset m p).card + p / 4 ≤ p / 3 ∨ (Nset m p).card = 0 := by
  have := Nset_le_one m p; omega

lemma Nset_le_two' (m p : ℕ) : (Nset m p).card + m ≤ p / 3 ∨ (Nset m p).card = 0 := by
  have := Nset_le_two m p; omega

lemma core (m p q3 q4 c a4 a3 a : ℕ) (M R1 R2 R3 R4 R5 : ℤ) (h1 : m < p) (h2 : p ≤ 24 * m)
    (hq4 : 4 * q4 ≤ p) (hq4' : p < 4 * q4 + 4) (hq3 : 3 * q3 ≤ p) (hq3' : p < 3 * q3 + 3)
    (hc : c + p ≤ 2 * m + 1 ∨ c = 0)
    (h41 : a4 + q4 ≤ m ∨ a4 = 0) (h42 : a4 + q4 + m + 1 ≤ p ∨ a4 = 0)
    (h31 : a3 + q3 ≤ m ∨ a3 = 0) (h32 : a3 + q3 + m + 1 ≤ p ∨ a3 = 0)
    (hn1 : a + q4 ≤ q3 ∨ a = 0) (hn2 : a + m ≤ q3 ∨ a = 0)
    (hM : 2 * (m : ℤ) - 6 - 2 * c - a4 - a3 - a ≤ M)
    (r1 : 4 * (m : ℤ) - 3 * p ≤ R1) (r1' : 0 ≤ R1) (r2 : 3 * (m : ℤ) - 2 * p ≤ R2) (r2' : 0 ≤ R2)
    (r3 : 2 * (m : ℤ) - p ≤ R3) (r3' : 0 ≤ R3) (r4 : 3 * (m : ℤ) - p ≤ R4) (r4' : 0 ≤ R4)
    (r5 : 4 * (m : ℤ) - p ≤ R5) (r5' : 0 ≤ R5) :
    (24 * (m : ℤ) - p) - 21 * R1 - 20 * R2 - 12 * R3 - 24 * R4 - 18 * R5 - 240
      ≤ 12 * (-11 * (c : ℤ) - 6 * a4 - 4 * a3 + M) := by
  rcases le_or_gt (3 * p) (4 * m) with g1 | g1
  · omega
  rcases le_or_gt (2 * p) (3 * m) with g2 | g2
  · omega
  rcases le_or_gt p (2 * m) with g3 | g3
  · omega
  rcases le_or_gt p (3 * m) with g4 | g4
  · omega
  rcases le_or_gt p (4 * m) with g5 | g5
  · omega
  · omega

lemma L3_ge (m p : ℕ) (h1 : m < p) (h2 : p ≤ 24 * m) :
    ((24 * m : ℤ) - p) - 21 * max ((4 * m : ℤ) - 3 * p) 0 - 20 * max ((3 * m : ℤ) - 2 * p) 0
      - 12 * max ((2 * m : ℤ) - p) 0 - 24 * max ((3 * m : ℤ) - p) 0
      - 18 * max ((4 * m : ℤ) - p) 0 - 240
      ≤ 12 * L3 m p (2 * m - 6) := by
  have hq4 : 4 * (p / 4) ≤ p := Nat.mul_div_le p 4
  have hq4' : p < 4 * (p / 4) + 4 := by omega
  have hq3 : 3 * (p / 3) ≤ p := Nat.mul_div_le p 3
  have hq3' : p < 3 * (p / 3) + 3 := by omega
  have hc := collCard_le' m p h1
  have h41 := Sset_le_one' m p 4
  have h42 := Sset_le_two' m p 4
  have h31 := Sset_le_one' m p 3
  have h32 := Sset_le_two' m p 3
  have hn1 := Nset_le_one' m p
  have hn2 := Nset_le_two' m p
  unfold L3
  generalize collCard m p = c at *
  generalize (Sset m p 4).card = a4 at *
  generalize (Sset m p 3).card = a3 at *
  generalize (Nset m p).card = a at *
  generalize p / 4 = q4 at *
  generalize p / 3 = q3 at *
  have hM : 2 * (m : ℤ) - 6 - 2 * c - a4 - a3 - a
      ≤ max (0 : ℤ) (((2 * m - 6 : ℕ) : ℤ) - 2 * (c : ℤ) - a4 - a3 - a) :=
    le_trans (by omega) (le_max_right _ _)
  have key := core m p q3 q4 c a4 a3 a _ _ _ _ _ _ h1 h2 hq4 hq4' hq3 hq3' hc h41 h42 h31 h32
    hn1 hn2 hM (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
    (le_max_left _ _) (le_max_right _ _)
  linarith

lemma L3_ge_real (m p : ℕ) (h1 : m < p) (h2 : p ≤ 24 * m) :
    (1 / 12) * max ((24 : ℝ) * m - p) 0 - (21 / 4) * max ((4 / 3 : ℝ) * m - p) 0
      - (10 / 3) * max ((3 / 2 : ℝ) * m - p) 0 - max ((2 : ℝ) * m - p) 0
      - 2 * max ((3 : ℝ) * m - p) 0 - (3 / 2) * max ((4 : ℝ) * m - p) 0 - 20
      ≤ (L3 m p (2 * m - 6) : ℝ) := by
  have h := L3_ge m p h1 h2
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  have e1 : max ((4 : ℝ) * m - 3 * p) 0 = 3 * max ((4 / 3 : ℝ) * m - p) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]; congr 1 <;> ring
  have e2 : max ((3 : ℝ) * m - 2 * p) 0 = 2 * max ((3 / 2 : ℝ) * m - p) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
  have hp : (p : ℝ) ≤ 24 * m := by exact_mod_cast h2
  have e3 : max ((24 : ℝ) * m - p) 0 = 24 * m - p := max_eq_left (by linarith)
  rw [e1, e2] at h'
  rw [e3]
  linarith

/-! ### The primes `m < p ≤ 24m` -/

lemma large_part (m N0 : ℕ) :
    (1 / 12) * (primeRamp (24 * m) - primeRamp m - (24 * m - m) * θ m)
      - (21 / 4) * (primeRamp (4 / 3 * m) - primeRamp m - (4 / 3 * m - m) * θ m)
      - (10 / 3) * (primeRamp (3 / 2 * m) - primeRamp m - (3 / 2 * m - m) * θ m)
      - (primeRamp (2 * m) - primeRamp m - (2 * m - m) * θ m)
      - 2 * (primeRamp (3 * m) - primeRamp m - (3 * m - m) * θ m)
      - (3 / 2) * (primeRamp (4 * m) - primeRamp m - (4 * m - m) * θ m)
      - 20 * θ (24 * m)
      ≤ ∑ p ∈ ((Iic (24 * m)).filter Nat.Prime).filter (fun p => ¬ p ≤ m),
          (lowBd m p N0 : ℝ) * Real.log p := by
  have hset : ((Iic (24 * m)).filter Nat.Prime).filter (fun p => ¬ p ≤ m)
      = (Ioc m (24 * m)).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, by omega⟩
  rw [hset]
  have hpt : ∀ p ∈ (Ioc m (24 * m)).filter Nat.Prime,
      (1 / 12) * (max ((24 : ℝ) * m - p) 0 * Real.log p)
        - (21 / 4) * (max ((4 / 3 : ℝ) * m - p) 0 * Real.log p)
        - (10 / 3) * (max ((3 / 2 : ℝ) * m - p) 0 * Real.log p)
        - max ((2 : ℝ) * m - p) 0 * Real.log p
        - 2 * (max ((3 : ℝ) * m - p) 0 * Real.log p)
        - (3 / 2) * (max ((4 : ℝ) * m - p) 0 * Real.log p) - 20 * Real.log p
      ≤ (lowBd m p N0 : ℝ) * Real.log p := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have hl := Real.log_natCast_nonneg p
    have hb := L3_ge_real m p hp.1.1 hp.1.2
    rw [show lowBd m p N0 = L3 m p (2 * m - 6) by simp [lowBd, show ¬ p ≤ m by omega]]
    calc _ = ((1 / 12) * max ((24 : ℝ) * m - p) 0 - (21 / 4) * max ((4 / 3 : ℝ) * m - p) 0
          - (10 / 3) * max ((3 / 2 : ℝ) * m - p) 0 - max ((2 : ℝ) * m - p) 0
          - 2 * max ((3 : ℝ) * m - p) 0 - (3 / 2) * max ((4 : ℝ) * m - p) 0 - 20) * Real.log p := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hl
  have hsum := sum_le_sum hpt
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e24 := asymp_sum_max_eq m (24 * m) ((24 : ℝ) * m) (by linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e43 := asymp_sum_max_eq m (24 * m) ((4 / 3 : ℝ) * m) (by linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e32 := asymp_sum_max_eq m (24 * m) ((3 / 2 : ℝ) * m) (by linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e2 := asymp_sum_max_eq m (24 * m) ((2 : ℝ) * m) (by linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e3 := asymp_sum_max_eq m (24 * m) ((3 : ℝ) * m) (by linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e4 := asymp_sum_max_eq m (24 * m) ((4 : ℝ) * m) (by linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have hlog := asymp_sum_log_le_theta m (24 * m)
  push_cast at hlog
  linarith

/-! ### The primes `p ≤ m` -/

lemma padicValNat_eq_zero_of_lt {p N0 : ℕ} (hN0 : 0 < N0) (h : N0 < p) : padicValNat p N0 = 0 := by
  have hnd : ¬ p ∣ N0 := fun hd => by have := Nat.le_of_dvd hN0 hd; omega
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hnd

lemma small_part (m N0 : ℕ) (hN0 : 0 < N0) :
    -(10 * m * (θ m + (ψ (4 * m + 1) - θ (4 * m + 1)))
        + 2 * m * ∑ p ∈ range (N0 + 1), (padicValNat p N0 : ℝ) * Real.log p)
      ≤ ∑ p ∈ ((Iic (24 * m)).filter Nat.Prime).filter (fun p => p ≤ m),
          (lowBd m p N0 : ℝ) * Real.log p := by
  set B := ((Iic (24 * m)).filter Nat.Prime).filter (fun p => p ≤ m) with hB
  have e : ∀ p ∈ B, (lowBd m p N0 : ℝ) * Real.log p
      = -(10 * m * (Real.log p + ((Nat.log p (4 * m + 1) : ℝ) - 1) * Real.log p)
          + 2 * m * ((padicValNat p N0 : ℝ) * Real.log p)) := by
    intro p hp
    simp only [hB, mem_filter] at hp
    simp only [lowBd, hp.2, ↓reduceIte]
    push_cast; ring
  rw [sum_congr rfl e, sum_neg_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  apply neg_le_neg
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [theta_eq_sum_Icc, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [hB, mem_filter, mem_Iic, mem_Icc] at hp ⊢
        exact ⟨⟨by omega, hp.2⟩, hp.1.2⟩
      · intro p _ _; exact Real.log_natCast_nonneg p
    · have h1 : ψ (4 * (m : ℝ) + 1) - θ (4 * m + 1)
          = ∑ p ∈ Nat.primesLE (4 * m + 1), ((Nat.log p (4 * m + 1) : ℝ) - 1) * Real.log p := by
        have h3 := psi_eq_sum_mul_log_prime (4 * m + 1)
        have h2 := theta_eq_sum_primesLE_log (4 * m + 1)
        push_cast at h3 h2
        rw [h3, h2, ← sum_sub_distrib]
        apply sum_congr rfl; intro p _; ring
      rw [h1]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [hB, mem_filter, mem_Iic] at hp
        rw [Nat.mem_primesLE]; exact ⟨by omega, hp.1.2⟩
      · intro p hp _
        rw [Nat.mem_primesLE] at hp
        have : 1 ≤ Nat.log p (4 * m + 1) := Nat.log_pos hp.2.one_lt hp.1
        have : (1 : ℝ) ≤ Nat.log p (4 * m + 1) := by exact_mod_cast this
        exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ p ∈ B, (padicValNat p N0 : ℝ) * Real.log p
        = ∑ p ∈ B.filter (fun p => p ≤ N0), (padicValNat p N0 : ℝ) * Real.log p := by
          refine (sum_subset (filter_subset _ _) (fun p hp hnp => ?_)).symm
          have : ¬ p ≤ N0 := fun h => hnp (mem_filter.2 ⟨hp, h⟩)
          rw [padicValNat_eq_zero_of_lt hN0 (by omega)]; simp
      _ ≤ ∑ p ∈ range (N0 + 1), (padicValNat p N0 : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp; simp only [mem_filter, mem_range] at hp ⊢; omega
          · intro p _ _; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-! ### The limits -/

lemma lim_theta : Tendsto (fun m : ℕ => (m : ℝ) * θ m / (m : ℝ) ^ 2) atTop (𝓝 1) := by
  have h := asymp_theta_lin 1 0 one_pos
  simp only [one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h0 : (m : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h0 (pow_ne_zero 2 h0)]; ring

lemma lim_psi : Tendsto (fun m : ℕ => (m : ℝ) * (ψ (4 * m + 1) - θ (4 * m + 1)) / (m : ℝ) ^ 2)
    atTop (𝓝 0) := by
  have h := asymp_psi_sub_theta_lin 4 1 (by norm_num)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h0 : (m : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h0 (pow_ne_zero 2 h0)]; ring

lemma lim_const (K : ℝ) : Tendsto (fun m : ℕ => (m : ℝ) * K / (m : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) K
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h0 : (m : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h0 (pow_ne_zero 2 h0)]; ring

lemma lim_ramp (b : ℝ) (hb : 0 < b) :
    Tendsto (fun m : ℕ => (primeRamp (b * m) - primeRamp m - (b * m - m) * θ m) / (m : ℝ) ^ 2)
      atTop (𝓝 (b ^ 2 / 2 - 1 / 2 - (b - 1))) := by
  simpa only [one_mul, add_zero, one_pow, mul_one] using asymp_T_lin 1 0 b 0 one_pos hb

lemma lim_theta24 : Tendsto (fun m : ℕ => θ (24 * m) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := (asymp_theta_lin 24 0 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h0 : (m : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, mul_one, sq]

end AsymptoticsAux

open AsymptoticsAux Filter Topology Chebyshev in
theorem asymp_main (N0 : ℕ) (hN0 : 0 < N0) : ∀ᶠ m : ℕ in Filter.atTop,
    (1 / 24 : ℝ) * (m : ℝ) ^ 2
      ≤ ∑ p ∈ (Iic (24 * m)).filter Nat.Prime, (lowBd m p N0 : ℝ) * Real.log p := by
  set K : ℝ := ∑ p ∈ range (N0 + 1), (padicValNat p N0 : ℝ) * Real.log p with hK
  have h := ((((((((((lim_theta.const_mul (-10)).add (lim_psi.const_mul (-10))).sub
    ((lim_const K).const_mul 2)).add ((lim_ramp 24 (by norm_num)).const_mul (1 / 12))).sub
    ((lim_ramp (4 / 3) (by norm_num)).const_mul (21 / 4))).sub
    ((lim_ramp (3 / 2) (by norm_num)).const_mul (10 / 3))).sub (lim_ramp 2 (by norm_num))).sub
    ((lim_ramp 3 (by norm_num)).const_mul 2)).sub ((lim_ramp 4 (by norm_num)).const_mul (3 / 2))).sub
    (lim_theta24.const_mul 20))
  filter_upwards [(tendsto_order.1 h).1 (1 / 24) (by norm_num), eventually_ge_atTop 1]
    with m hm hm1
  have hm2 : (m : ℝ) ^ 2 ≠ 0 := by positivity
  have key := mul_lt_mul_of_pos_right hm (show (0 : ℝ) < (m : ℝ) ^ 2 by positivity)
  simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hm2] at key
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ m)]
  have hS1 := small_part m N0 hN0
  have hS2 := large_part m N0
  rw [← hK] at hS1
  linarith

end LinIndep
