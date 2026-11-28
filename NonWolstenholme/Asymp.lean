/-
The two sums over primes, evaluated with the prime number theorem.
-/
import NonWolstenholme.Bounds

open Finset Real
open Filter Topology Chebyshev Asymptotics

namespace NonWolstenholme

/-- `∑_{p ≤ X} (X - p) log p`. -/
noncomputable def primeRamp (X : ℝ) : ℝ := ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p

theorem primeRamp_nat (n : ℕ) : primeRamp n = ∑ j ∈ range n, θ (j : ℝ) := by
  induction n with
  | zero => simp [primeRamp, Finset.filter_singleton, Nat.not_prime_zero]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [primeRamp, Nat.floor_natCast, sum_filter]
    rw [sum_Icc_succ_top (by omega)]
    rw [theta_eq_sum_Icc, Nat.floor_natCast, sum_filter, ← sum_add_distrib]
    push_cast
    simp only [sub_self, zero_mul, ite_self, add_zero]
    apply sum_congr rfl; intro p _
    split_ifs <;> ring

theorem primeRamp_eq (X : ℝ) : primeRamp X = primeRamp ⌊X⌋₊ + (X - ⌊X⌋₊) * θ X := by
  simp only [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro p _; ring

theorem primeRamp_nat_tendsto : Tendsto (fun n : ℕ => primeRamp n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h1 : (fun j : ℕ => θ (j : ℝ) - j) =o[atTop] (fun j : ℕ => (j : ℝ)) :=
    isEquivalent_theta_id.isLittleO.comp_tendsto tendsto_natCast_atTop_atTop
  have hsum : ∀ n : ℕ, ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    intro n
    have := sum_range_id_mul_two n
    have h2 : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = (n * (n - 1) : ℕ) := by exact_mod_cast this
    push_cast at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn] at h2; push_cast at h2; linarith
  have hg : Tendsto (fun n : ℕ => ∑ i ∈ range n, (i : ℝ)) atTop atTop := by
    simp only [hsum]
    apply tendsto_atTop_mono (f := fun n : ℕ => ((n : ℝ) - 1) / 2)
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    · apply Tendsto.atTop_div_const (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (h1.sum_range (fun j => Nat.cast_nonneg j) hg).tendsto_div_nhds_zero
  have h3 : Tendsto (fun n : ℕ => (∑ i ∈ range n, (i : ℝ)) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    simp only [hsum]
    have : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
      ((tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const 2)
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := (h2.mul h3).add h3
  rw [zero_mul, zero_add] at h4
  apply h4.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < ∑ i ∈ range n, (i : ℝ) := by
    rw [hsum]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos _ (by norm_num); nlinarith
  rw [primeRamp_nat, sum_sub_distrib]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem primeRamp_tendsto : Tendsto (fun X : ℝ => primeRamp X / X ^ 2) atTop (𝓝 (1 / 2)) := by
  have hA := (primeRamp_nat_tendsto.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    ((tendsto_nat_floor_div_atTop (R := ℝ)).pow 2)
  rw [one_pow, mul_one] at hA
  -- error term (X - ⌊X⌋) θ X / X² → 0
  have hB : Tendsto (fun X : ℝ => (X - ⌊X⌋₊) * θ X / X ^ 2) atTop (𝓝 0) := by
    have hC : Tendsto (fun X : ℝ => Real.log 4 / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero' _ _ hC
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have := Nat.floor_le (show 0 ≤ X by linarith)
      have := theta_nonneg X
      apply div_nonneg (mul_nonneg (by linarith) this) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have h1 := Nat.floor_le (show 0 ≤ X by linarith)
      have h2 := Nat.lt_floor_add_one X
      have h3 := theta_nonneg X
      have h4 := theta_le_log4_mul_x (show 0 ≤ X by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (X - ⌊X⌋₊) * θ X ≤ θ X := by nlinarith
      nlinarith
  have := hA.add hB
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hfl : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hX)
  rw [primeRamp_eq X]
  simp only [Function.comp]
  have : X ≠ 0 := by positivity
  have : (⌊X⌋₊ : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_div (a b : ℝ) : Tendsto (fun m : ℕ => (a * m + b) / m) atTop (𝓝 a) := by
  have : Tendsto (fun m : ℕ => a + b / m) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_atTop (a b : ℝ) (ha : 0 < a) : Tendsto (fun m : ℕ => a * m + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem asymp_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => θ (a * m + b) / m) atTop (𝓝 a) := by
  have := (tendsto_theta_div_atTop.comp (asymp_lin_atTop a b ha)).mul (asymp_lin_div a b)
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

theorem asymp_psi_sub_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (ψ (a * m + b) - θ (a * m + b)) / m) atTop (𝓝 0) := by
  have := (isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp (asymp_lin_atTop a b ha)).mul
    (asymp_lin_div a b)
  rw [zero_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, Pi.sub_apply, id]
  field_simp

theorem primeRamp_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => primeRamp (a * m + b) / (m : ℝ) ^ 2) atTop (𝓝 (a ^ 2 / 2)) := by
  have := (primeRamp_tendsto.comp (asymp_lin_atTop a b ha)).mul ((asymp_lin_div a b).pow 2)
  rw [show 1 / 2 * a ^ 2 = a ^ 2 / 2 by ring] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

/-- The limit of `∑_{am+b < p ≤ cm+d} (cm+d-p) log p / m²`. -/
theorem asymp_T_lin (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (primeRamp (c * m + d) - primeRamp (a * m + b)
      - ((c * m + d) - (a * m + b)) * θ (a * m + b)) / (m : ℝ) ^ 2) atTop
      (𝓝 (c ^ 2 / 2 - a ^ 2 / 2 - (c - a) * a)) := by
  have := ((primeRamp_lin c d hc).sub (primeRamp_lin a b ha)).sub ((asymp_lin_div (c - a) (d - b)).mul (asymp_theta_lin a b ha))
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring


theorem asymp_sum_max_eq (L K : ℕ) (X : ℝ) (hL : (L : ℝ) ≤ X) (hK : ⌊X⌋₊ ≤ K) :
    ∑ p ∈ (Ioc L K).filter Nat.Prime, max (X - p) 0 * Real.log p
      = primeRamp X - primeRamp L - (X - L) * θ (L : ℝ) := by
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg L) hL
  have hLK : L ≤ ⌊X⌋₊ := Nat.le_floor hL
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ ⌊X⌋₊)]
  have h2 : ∑ p ∈ ((Ioc L K).filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊X⌋₊),
      max (X - p) 0 * Real.log p = 0 := by
    apply sum_eq_zero; intro p hp
    simp only [mem_filter, not_le] at hp
    have : X < p := (Nat.floor_lt hX0).1 hp.2
    rw [max_eq_right (by linarith), zero_mul]
  rw [h2, add_zero]
  have hset : ((Ioc L K).filter Nat.Prime).filter (fun p => p ≤ ⌊X⌋₊)
      = (Ioc L ⌊X⌋₊).filter Nat.Prime := by
    ext p; by_cases hp : p.Prime <;> simp [hp]
    omega
  rw [hset]
  have hsplit : primeRamp X = ∑ p ∈ (Icc 0 L).filter Nat.Prime, (X - p) * Real.log p
      + ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p := by
    rw [primeRamp, ← sum_filter_add_sum_filter_not _ (fun p => p ≤ L)]
    congr 2 <;> ext p <;> by_cases hp : p.Prime <;> simp [hp] <;> omega
  have hfirst : ∑ p ∈ (Icc 0 L).filter Nat.Prime, (X - p) * Real.log p
      = primeRamp L + (X - L) * θ (L : ℝ) := by
    rw [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, Nat.floor_natCast, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro p _; ring
  have hmax : ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, max (X - p) 0 * Real.log p
      = ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p := by
    apply sum_congr rfl; intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0).1 hp.1.2
    rw [max_eq_left (by linarith)]
  rw [hmax]; linarith

theorem asymp_sum_log_le_theta (L K : ℕ) :
    ∑ p ∈ (Ioc L K).filter Nat.Prime, Real.log p ≤ θ (K : ℝ) := by
  rw [theta_eq_sum_Icc, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p; by_cases hp : p.Prime <;> simp [hp]
  · intro p _ _; exact Real.log_natCast_nonneg p

theorem asymp_lower_pt (m p : ℕ) (h2 : p < 24 * m) :
    (1 / 6) * (max (((24 * m : ℕ) : ℝ) - p) 0 - 2 * max (((12 * m : ℕ) : ℝ) - p) 0) - 1 ≤
      (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) := by
  have hq1 : 6 * (p / 6) ≤ p := Nat.mul_div_le p 6
  have hq2 : p < 6 * (p / 6) + 6 := by omega
  generalize p / 6 = q at hq1 hq2 ⊢
  have r1 : (6 : ℝ) * q ≤ p := by exact_mod_cast hq1
  have r2 : (p : ℝ) < 6 * q + 6 := by exact_mod_cast hq2
  have r3 : (p : ℝ) < 24 * m := by exact_mod_cast h2
  rw [max_eq_left (by push_cast; linarith)]
  rcases le_or_gt q (2 * m) with hq | hq
  · rw [abs_of_nonpos (by omega)]
    rcases le_or_gt p (12 * m) with hp | hp
    · have : (p : ℝ) ≤ 12 * m := by exact_mod_cast hp
      rw [max_eq_left (by push_cast; linarith)]; push_cast; linarith
    · have : (12 * m : ℝ) < p := by exact_mod_cast hp
      rw [max_eq_right (by push_cast; linarith)]; push_cast; linarith
  · rw [abs_of_pos (by omega)]
    have : (12 * m : ℝ) < p := by
      have : 12 * m < p := by omega
      exact_mod_cast this
    rw [max_eq_right (by push_cast; linarith)]; push_cast; linarith

theorem asymp_den_pt (m p : ℕ) (h1 : 2 * m < p) (h2 : p ≤ 6 * m + 1) :
    (denBound m p : ℝ) ≤ max (((6 * m + 1 : ℕ) : ℝ) - p) 0
      + 5 * max ((12 / 5 : ℝ) * m - p) 0 + 6 := by
  have hc : ((Icc 1 m).filter (fun a => p ≤ 2 * m + a ∨ p ≤ 6 * a + 1)).card
      ≤ m + 1 - min (p - 2 * m) ((p + 4) / 6) := by
    calc _ ≤ (Icc (min (p - 2 * m) ((p + 4) / 6)) m).card := by
          apply card_le_card; intro a; simp only [mem_filter, mem_Icc]; omega
      _ = _ := by simp
  simp only [denBound, show ¬ p ≤ 2 * m by omega, ↓reduceIte]
  generalize ((Icc 1 m).filter (fun a => p ≤ 2 * m + a ∨ p ≤ 6 * a + 1)).card = c at hc ⊢
  have r2 : (p : ℝ) ≤ 6 * m + 1 := by exact_mod_cast h2
  rw [max_eq_left (by push_cast; linarith)]
  rcases le_or_gt (5 * p) (12 * m) with hp | hp
  · have h3 : 6 * c + 6 * p ≤ 18 * m + 7 := by omega
    have h4 : (6 * c + 6 * p : ℝ) ≤ 18 * m + 7 := by exact_mod_cast h3
    have hp' : (5 * p : ℝ) ≤ 12 * m := by exact_mod_cast hp
    rw [max_eq_left (by linarith)]; push_cast; linarith
  · have h3 : 6 * c + p ≤ 6 * m + 7 := by omega
    have h4 : (6 * c + p : ℝ) ≤ 6 * m + 7 := by exact_mod_cast h3
    have hp' : (12 * m : ℝ) < 5 * p := by exact_mod_cast hp
    rw [max_eq_right (by linarith)]; push_cast; linarith

/-- The forced numerator: `∑_{6m+1<p<24m} (2m - |⌊p/6⌋ - 2m|) log p ≥ (21 - ε) m²`. -/
theorem lower_sum (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in Filter.atTop,
    (21 - ε) * (m : ℝ) ^ 2 ≤ ∑ p ∈ (Ioo (6 * m + 1) (24 * m)).filter Nat.Prime,
      ((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) * Real.log p := by
  have h := (((asymp_T_lin 6 1 24 0 (by norm_num) (by norm_num)).const_mul (1 / 6)).sub
    ((asymp_T_lin 6 1 12 0 (by norm_num) (by norm_num)).const_mul (1 / 3))).sub
    ((asymp_theta_lin 24 0 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hval : (1 / 6 : ℝ) * ((24 : ℝ) ^ 2 / 2 - 6 ^ 2 / 2 - (24 - 6) * 6)
      - 1 / 3 * ((12 : ℝ) ^ 2 / 2 - 6 ^ 2 / 2 - (12 - 6) * 6) - 24 * 0 = 21 := by norm_num
  rw [hval] at h
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.1 h).1 (21 - ε) (by linarith), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set A := (Ioo (6 * m + 1) (24 * m)).filter Nat.Prime
  have hA : A = (Ioc (6 * m + 1) (24 * m)).filter Nat.Prime := by
    ext p; simp only [A, mem_filter, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      rintro rfl
      have := h3.eq_one_or_self_of_dvd 2 (Dvd.intro (12 * m) (by ring))
      omega
  have hstep : ∑ p ∈ A, ((1 / 6) * (max (((24 * m : ℕ) : ℝ) - p) 0
      - 2 * max (((12 * m : ℕ) : ℝ) - p) 0) - 1) * Real.log p
      ≤ ∑ p ∈ A, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p := by
    apply sum_le_sum; intro p hp
    simp only [A, mem_filter, mem_Ioo] at hp
    exact mul_le_mul_of_nonneg_right (asymp_lower_pt m p hp.1.2) (Real.log_natCast_nonneg p)
  have hexp : ∑ p ∈ A, ((1 / 6) * (max (((24 * m : ℕ) : ℝ) - p) 0
      - 2 * max (((12 * m : ℕ) : ℝ) - p) 0) - 1) * Real.log p
      = (1 / 6) * ∑ p ∈ A, max (((24 * m : ℕ) : ℝ) - p) 0 * Real.log p
        - (1 / 3) * ∑ p ∈ A, max (((12 * m : ℕ) : ℝ) - p) 0 * Real.log p
        - ∑ p ∈ A, Real.log p := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro p _; ring
  have e1 := asymp_sum_max_eq (6 * m + 1) (24 * m) ((24 * m : ℕ) : ℝ) (by push_cast; linarith [(show (1:ℝ) ≤ m by exact_mod_cast hm1)])
    (by rw [Nat.floor_natCast])
  have e2 := asymp_sum_max_eq (6 * m + 1) (24 * m) ((12 * m : ℕ) : ℝ) (by push_cast; linarith [(show (1:ℝ) ≤ m by exact_mod_cast hm1)])
    (by rw [Nat.floor_natCast]; omega)
  have e3 := asymp_sum_log_le_theta (6 * m + 1) (24 * m)
  rw [← hA] at e1 e2 e3
  rw [hexp, e1, e2] at hstep
  generalize (∑ p ∈ A, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p) = S
    at hstep ⊢
  push_cast at hstep e3
  have key := mul_le_mul_of_nonneg_right hm.le (sq_nonneg (m : ℝ))
  have hF : ((1 / 6) * ((primeRamp (24 * m) - primeRamp (6 * m + 1) - (24 * m - (6 * m + 1)) * θ (6 * m + 1)) / (m : ℝ) ^ 2)
      - 1 / 3 * ((primeRamp (12 * m) - primeRamp (6 * m + 1) - (12 * m - (6 * m + 1)) * θ (6 * m + 1)) / (m : ℝ) ^ 2)
      - θ (24 * m) / m * (1 / m)) * (m : ℝ) ^ 2
      = (1 / 6) * (primeRamp (24 * m) - primeRamp (6 * m + 1) - (24 * m - (6 * m + 1)) * θ (6 * m + 1))
      - 1 / 3 * (primeRamp (12 * m) - primeRamp (6 * m + 1) - (12 * m - (6 * m + 1)) * θ (6 * m + 1))
      - θ (24 * m) := by
    field_simp
  rw [hF] at key
  linarith

/-- The denominator: `∑_{p ≤ 6m+1} denBound m p · log p ≤ (102/5 + ε) m²`. -/
theorem upper_sum (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in Filter.atTop,
    ∑ p ∈ (Iic (6 * m + 1)).filter Nat.Prime, (denBound m p : ℝ) * Real.log p
      ≤ (102 / 5 + ε) * (m : ℝ) ^ 2 := by
  have h := ((((asymp_theta_lin 2 0 (by norm_num)).add (asymp_psi_sub_theta_lin 6 1 (by norm_num))).const_mul 6).add
    ((asymp_T_lin 2 0 6 1 (by norm_num) (by norm_num)).add
    ((asymp_T_lin 2 0 (12 / 5) 0 (by norm_num) (by norm_num)).const_mul 5))).add
    (((asymp_theta_lin 6 1 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat).const_mul 6)
  have hval : 6 * ((2 : ℝ) + 0) + (((6 : ℝ) ^ 2 / 2 - 2 ^ 2 / 2 - (6 - 2) * 2)
      + 5 * ((12 / 5 : ℝ) ^ 2 / 2 - 2 ^ 2 / 2 - (12 / 5 - 2) * 2)) + 6 * (6 * 0) = 102 / 5 := by
    norm_num
  rw [hval] at h
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.1 h).2 (102 / 5 + ε) (by linarith), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set B := (Iic (6 * m + 1)).filter Nat.Prime
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ 2 * m)]
  -- small primes
  have hB1 : ∑ p ∈ B.filter (fun p => p ≤ 2 * m), (denBound m p : ℝ) * Real.log p
      ≤ 6 * m * (θ ((2 * m : ℕ) : ℝ) + (ψ ((6 * m + 1 : ℕ) : ℝ) - θ ((6 * m + 1 : ℕ) : ℝ))) := by
    have e1 : ∀ p ∈ B.filter (fun p => p ≤ 2 * m), (denBound m p : ℝ) * Real.log p
        = 6 * m * (Real.log p + ((Nat.log p (6 * m + 1) : ℝ) - 1) * Real.log p) := by
      intro p hp; simp only [mem_filter] at hp; simp only [denBound, hp.2, ↓reduceIte]; push_cast; ring
    rw [sum_congr rfl e1, ← mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [theta_eq_sum_Icc, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p; by_cases hp : p.Prime <;> simp [B, hp]
      · intro p _ _; exact Real.log_natCast_nonneg p
    · rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log, ← sum_sub_distrib]
      have : ∑ p ∈ Nat.primesLE (6 * m + 1), ((Nat.log p (6 * m + 1) : ℝ) * Real.log p - Real.log p)
          = ∑ p ∈ Nat.primesLE (6 * m + 1), ((Nat.log p (6 * m + 1) : ℝ) - 1) * Real.log p := by
        apply sum_congr rfl; intro p _; ring
      rw [this]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [B, mem_filter, mem_Iic] at hp
        rw [Nat.mem_primesLE]; exact ⟨hp.1.1, hp.1.2⟩
      · intro p hp _
        rw [Nat.mem_primesLE] at hp
        have : 1 ≤ Nat.log p (6 * m + 1) := Nat.log_pos hp.2.one_lt hp.1
        have : (1 : ℝ) ≤ Nat.log p (6 * m + 1) := by exact_mod_cast this
        exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)
  -- large primes
  have hB2set : B.filter (fun p => ¬ p ≤ 2 * m) = (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime := by
    ext p; by_cases hp : p.Prime <;> simp [B, hp]
    omega
  have hB2 : ∑ p ∈ B.filter (fun p => ¬ p ≤ 2 * m), (denBound m p : ℝ) * Real.log p
      ≤ ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, max (((6 * m + 1 : ℕ) : ℝ) - p) 0 * Real.log p
        + 5 * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, max ((12 / 5 : ℝ) * m - p) 0 * Real.log p
        + 6 * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, Real.log p := by
    rw [hB2set, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum; intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have := mul_le_mul_of_nonneg_right (asymp_den_pt m p hp.1.1 hp.1.2) (Real.log_natCast_nonneg p)
    linarith
  have e1 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((6 * m + 1 : ℕ) : ℝ) (by push_cast; linarith)
    (by rw [Nat.floor_natCast])
  have e2 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((12 / 5 : ℝ) * m) (by push_cast; linarith)
    (Nat.floor_le_of_le (by push_cast; linarith))
  have e3 := asymp_sum_log_le_theta (2 * m) (6 * m + 1)
  rw [e1, e2] at hB2
  push_cast at hB1 hB2 e3
  have key := mul_le_mul_of_nonneg_right hm.le (sq_nonneg (m : ℝ))
  have hF : (6 * (θ (2 * m) / m + (ψ (6 * m + 1) - θ (6 * m + 1)) / m)
      + ((primeRamp (6 * m + 1) - primeRamp (2 * m) - (6 * m + 1 - 2 * m) * θ (2 * m)) / (m : ℝ) ^ 2
      + 5 * ((primeRamp (12 / 5 * m) - primeRamp (2 * m) - (12 / 5 * m - 2 * m) * θ (2 * m)) / (m : ℝ) ^ 2))
      + 6 * (θ (6 * m + 1) / m * (1 / m))) * (m : ℝ) ^ 2
      = 6 * m * (θ (2 * m) + (ψ (6 * m + 1) - θ (6 * m + 1)))
      + (primeRamp (6 * m + 1) - primeRamp (2 * m) - (6 * m + 1 - 2 * m) * θ (2 * m))
      + 5 * (primeRamp (12 / 5 * m) - primeRamp (2 * m) - (12 / 5 * m - 2 * m) * θ (2 * m))
      + 6 * θ (6 * m + 1) := by
    field_simp
    ring
  rw [hF] at key
  linarith

end NonWolstenholme
