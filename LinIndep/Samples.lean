/-
Valuations of the sample values `f_ξ(a - p/d)`, `g*_η(a - p/d)` and `f_ξ(n)`, `g*_η(n)`.
-/
import LinIndep.Defs

open Finset

namespace LinIndep.SamplesAux

open NonWolstenholme

variable {m p : ℕ} [hp : Fact p.Prime]

/-! ### Elementary membership facts in `ℤ_(p)` -/

lemma ofNat_mem (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ) ∈ Zp p := by
  exact_mod_cast natCast_mem (Zp p) n

lemma inv_int_mem (n : ℤ) (h : ¬ (p : ℤ) ∣ n) : ((n : ℚ))⁻¹ ∈ Zp p := by
  rw [mem_Zp_iff_padicNorm, inv_eq_one_div, padicNorm.div, padicNorm.one,
    (padicNorm.int_eq_one_iff n).2 h]
  norm_num

lemma inv_int_mem_of_lt (n : ℤ) (h0 : n ≠ 0) (h1 : -(p : ℤ) < n) (h2 : n < p) :
    ((n : ℚ))⁻¹ ∈ Zp p :=
  inv_int_mem n fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨h1, h2⟩))

lemma p_mul_inv_int_mem (n : ℤ) (h1 : -((p : ℤ) ^ 2) < n) (h2 : n < (p : ℤ) ^ 2) :
    (p : ℚ) * ((n : ℚ))⁻¹ ∈ Zp p := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_cases hd : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hk1 : -(p : ℤ) < k := by nlinarith
    have hk2 : k < p := by nlinarith
    have e : (p : ℚ) * ((((p : ℤ) * k : ℤ)) : ℚ)⁻¹ = ((k : ℚ))⁻¹ := by
      push_cast
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    rw [e]
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, inv_zero]
      exact zero_mem _
    · exact inv_int_mem_of_lt k hk0 hk1 hk2
  · exact mul_mem (natCast_mem _ _) (inv_int_mem n hd)

/-! ### `λ_b` and `μ_b` -/

lemma lam_mem (b : ℕ) (hb : m + b < p) : (lam m (b : ℤ) : ℚ) ∈ Zp p := by
  simp only [lam, Ring.inverse_eq_inv']
  refine sum_mem fun z hz => ?_
  simp only [poles, mem_erase, mem_Icc] at hz
  exact pow_mem (inv_int_mem_of_lt _ (by omega) (by omega) (by omega)) 2

lemma mu_mem (b : ℕ) (hb : m + b < p) : (mu m (b : ℤ) : ℚ) ∈ Zp p := by
  simp only [mu, Ring.inverse_eq_inv']
  refine mul_mem (neg_mem (ofNat_mem 2)) (sum_mem fun z hz => ?_)
  simp only [poles, mem_erase, mem_Icc] at hz
  exact pow_mem (inv_int_mem_of_lt _ (by omega) (by omega) (by omega)) 3

lemma two_p_le_sq : (2 : ℤ) * p ≤ (p : ℤ) ^ 2 := by
  have : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  nlinarith

lemma lam_p2_mem (hmp : m < p) (b : ℕ) (hbm : b ≤ m) :
    (lam m (b : ℤ) : ℚ) * (p : ℚ) ^ 2 ∈ Zp p := by
  simp only [lam, Ring.inverse_eq_inv', sum_mul]
  refine sum_mem fun z hz => ?_
  simp only [poles, mem_erase, mem_Icc] at hz
  have h2 := two_p_le_sq (p := p)
  rw [show ((((z - b : ℤ)) : ℚ))⁻¹ ^ 2 * (p : ℚ) ^ 2 = ((p : ℚ) * (((z - b : ℤ)) : ℚ)⁻¹) ^ 2 by
    ring]
  exact pow_mem (p_mul_inv_int_mem _ (by omega) (by omega)) 2

lemma mu_p3_mem (hmp : m < p) (b : ℕ) (hbm : b ≤ m) :
    (mu m (b : ℤ) : ℚ) * (p : ℚ) ^ 3 ∈ Zp p := by
  simp only [mu, Ring.inverse_eq_inv', mul_assoc, sum_mul]
  refine mul_mem (neg_mem (ofNat_mem 2)) (sum_mem fun z hz => ?_)
  simp only [poles, mem_erase, mem_Icc] at hz
  have h2 := two_p_le_sq (p := p)
  rw [show ((((z - b : ℤ)) : ℚ))⁻¹ ^ 3 * (p : ℚ) ^ 3 = ((p : ℚ) * (((z - b : ℤ)) : ℚ)⁻¹) ^ 3 by
    ring]
  exact pow_mem (p_mul_inv_int_mem _ (by omega) (by omega)) 3

/-! ### `E`, `O` and `H` from bounds on the inverses -/

lemma Ef_mem_of {t : ℚ} {b : ℕ} (h1 : (t + b)⁻¹ ∈ Zp p) (h2 : (t - b)⁻¹ ∈ Zp p) (r : ℕ) :
    Ef b r t ∈ Zp p := by
  rw [Ef]
  exact add_mem (pow_mem h1 _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem h2 _))

lemma Of_mem_of {t : ℚ} {b : ℕ} (h1 : (t + b)⁻¹ ∈ Zp p) (h2 : (t - b)⁻¹ ∈ Zp p) (r : ℕ) :
    Of b r t ∈ Zp p := by
  rw [Of]
  exact sub_mem (pow_mem h1 _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem h2 _))

lemma Hf_mem_of {t α : ℚ} (hα : α ∈ Zp p) {b s : ℕ} (hU : Uf m t ∈ Zp p)
    (hl : (lam m (b : ℤ) : ℚ) ∈ Zp p) (hm : (mu m (b : ℤ) : ℚ) ∈ Zp p)
    (hO : ∀ k, Of b k t ∈ Zp p) : Hf m α b s t ∈ Zp p := by
  rw [Hf]
  refine sub_mem (mul_mem (sub_mem (sub_mem hU hl) (mul_mem (ofNat_mem 15) hα)) (hO s)) ?_
  split_ifs
  · exact mul_mem hm (hO 1)
  · exact zero_mem _

/-! ### The point `t = a - p/d` -/

omit hp in
lemma shift_eq (a d : ℕ) (hd0 : (d : ℚ) ≠ 0) (u : ℤ) :
    (a : ℚ) - (p : ℚ) / d + u = ((((d : ℤ) * ((a : ℤ) + u) - p : ℤ)) : ℚ) / d := by
  push_cast
  field_simp
  ring

lemma inv_shift_mem (hp7 : 7 ≤ p) {d : ℕ} (hd : d = 3 ∨ d = 4) (a : ℕ) (u : ℤ)
    (h0 : (a : ℤ) + u ≠ 0) (h1 : -(p : ℤ) < a + u) (h2 : (a : ℤ) + u < p) :
    ((a : ℚ) - (p : ℚ) / d + u)⁻¹ ∈ Zp p := by
  have hd0 : (d : ℚ) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  rw [shift_eq a d hd0 u, inv_div, div_eq_mul_inv]
  refine mul_mem (natCast_mem _ _) (inv_int_mem _ fun h => ?_)
  have h' : (p : ℤ) ∣ (d : ℤ) * ((a : ℤ) + u) := by
    have := dvd_add h (dvd_refl (p : ℤ))
    rwa [sub_add_cancel] at this
  rcases Int.Prime.dvd_mul' hp.out h' with h3 | h3
  · have hdpos : (0 : ℤ) < d := by omega
    have := Int.le_of_dvd hdpos h3
    omega
  · exact h0 (Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨h1, h2⟩))

omit hp in
lemma inv_shift_self (d a : ℕ) : ((a : ℚ) - (p : ℚ) / d - a)⁻¹ = -((d : ℚ) / p) := by
  rw [show (a : ℚ) - (p : ℚ) / d - a = -((p : ℚ) / d) by ring, inv_neg, inv_div]

lemma shift_facts (hp7 : 7 ≤ p) {d : ℕ} (hd : d = 3 ∨ d = 4) {a : ℕ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hap : m + a < p) :
    (∀ b : ℕ, 1 ≤ b → b ≤ m → ((a : ℚ) - (p : ℚ) / d + b)⁻¹ ∈ Zp p) ∧
    (∀ b : ℕ, 1 ≤ b → b ≤ m → b ≠ a → ((a : ℚ) - (p : ℚ) / d - b)⁻¹ ∈ Zp p) ∧
    ((a : ℚ) - (p : ℚ) / d - a)⁻¹ = -((d : ℚ) / p) ∧
    Uf m ((a : ℚ) - (p : ℚ) / d) - (d : ℚ) ^ 2 / (p : ℚ) ^ 2 ∈ Zp p := by
  refine ⟨fun b hb1 hbm => ?_, fun b hb1 hbm hba => ?_, inv_shift_self d a, ?_⟩
  · have h := inv_shift_mem hp7 hd a (b : ℤ) (by omega) (by omega) (by omega)
    rwa [Int.cast_natCast] at h
  · have h := inv_shift_mem hp7 hd a (-(b : ℤ)) (by omega) (by omega) (by omega)
    rwa [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at h
  · have hmem : -(a : ℤ) ∈ poles m := by
      simp only [poles, mem_erase, mem_Icc]
      omega
    rw [Uf, ← add_sum_erase _ _ hmem]
    have e1 : ((a : ℚ) - (p : ℚ) / d + ((-(a : ℤ) : ℤ) : ℚ))⁻¹ ^ 2 = (d : ℚ) ^ 2 / (p : ℚ) ^ 2 := by
      rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, inv_shift_self]
      ring
    rw [e1, add_sub_cancel_left]
    refine sum_mem fun z hz => ?_
    simp only [poles, mem_erase, mem_Icc] at hz
    exact pow_mem (inv_shift_mem hp7 hd a z (by omega) (by omega) (by omega)) 2

/-! ### One term of `f_ξ` and of `g*_η` at `t = a - p/d` -/

lemma f_term {d a : ℕ} {t : ℚ}
    (hX : ∀ b : ℕ, 1 ≤ b → b ≤ m → (t + b)⁻¹ ∈ Zp p)
    (hY : ∀ b : ℕ, 1 ≤ b → b ≤ m → b ≠ a → (t - b)⁻¹ ∈ Zp p)
    (hYa : (t - a)⁻¹ = -((d : ℚ) / p))
    {b r : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) (hr : r = 1 ∨ r = 2) {c : ℚ} (hc : c ∈ Zp p) :
    c * Ef b r t * p - (if b = a ∧ r = 2 then c else 0) * (d : ℚ) ^ 2 / p ∈ Zp p := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpZ : (p : ℚ) ∈ Zp p := natCast_mem _ _
  have hdZ : (d : ℚ) ∈ Zp p := natCast_mem _ _
  have hXb := hX b hb1 hbm
  by_cases hba : b = a
  · rw [hba] at hXb ⊢
    rcases hr with rfl | rfl
    · rw [ite_eq_right (show ¬(a = a ∧ (1 : ℕ) = 2) by omega), Ef, hYa]
      have e : c * ((t + a)⁻¹ ^ 1 + (-1) ^ 1 * (-((d : ℚ) / p)) ^ 1) * p - 0 * (d : ℚ) ^ 2 / p
          = c * ((t + a)⁻¹ * p + d) := by
        field_simp
        ring
      rw [e]
      exact mul_mem hc (add_mem (mul_mem hXb hpZ) hdZ)
    · rw [ite_eq_left (show a = a ∧ (2 : ℕ) = 2 from ⟨rfl, rfl⟩), Ef, hYa]
      have e : c * ((t + a)⁻¹ ^ 2 + (-1) ^ 2 * (-((d : ℚ) / p)) ^ 2) * p - c * (d : ℚ) ^ 2 / p
          = c * ((t + a)⁻¹ ^ 2 * p) := by
        field_simp
        ring
      rw [e]
      exact mul_mem hc (mul_mem (pow_mem hXb 2) hpZ)
  · rw [ite_eq_right (fun h => hba h.1), zero_mul, zero_div, sub_zero]
    exact mul_mem (mul_mem hc (Ef_mem_of hXb (hY b hb1 hbm hba) r)) hpZ

lemma g_term (hmp : m < p) {d a : ℕ} (hap : m + a < p) {t α : ℚ} (hα : α ∈ Zp p)
    (hX : ∀ b : ℕ, 1 ≤ b → b ≤ m → (t + b)⁻¹ ∈ Zp p)
    (hY : ∀ b : ℕ, 1 ≤ b → b ≤ m → b ≠ a → (t - b)⁻¹ ∈ Zp p)
    (hYa : (t - a)⁻¹ = -((d : ℚ) / p))
    (hU : Uf m t - (d : ℚ) ^ 2 / (p : ℚ) ^ 2 ∈ Zp p)
    {b s : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) (hs : s = 1 ∨ s = 2) {c : ℚ} (hc : c ∈ Zp p) :
    c * Hf m α b s t * (p : ℚ) ^ 3 + (if b = a ∧ s = 2 then c else 0) * (d : ℚ) ^ 4 / p
      ∈ Zp p := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpZ : (p : ℚ) ∈ Zp p := natCast_mem _ _
  have hdZ : (d : ℚ) ∈ Zp p := natCast_mem _ _
  have h15 : (15 : ℚ) * α ∈ Zp p := mul_mem (ofNat_mem 15) hα
  have hXb := hX b hb1 hbm
  by_cases hba : b = a
  · rw [hba] at hXb ⊢
    have hl := lam_mem (p := p) a hap
    have hm := mu_mem (p := p) a hap
    obtain ⟨W, hW, hWe⟩ : ∃ W ∈ Zp p,
        Uf m t - (lam m (a : ℤ) : ℚ) - 15 * α = (d : ℚ) ^ 2 / (p : ℚ) ^ 2 + W :=
      ⟨_, sub_mem (sub_mem hU hl) h15, by ring⟩
    have hO1 : Of a 1 t = (t + a)⁻¹ - (d : ℚ) / p := by
      rw [Of, hYa]
      ring
    have hO2 : Of a 2 t = (t + a)⁻¹ ^ 2 - (d : ℚ) ^ 2 / (p : ℚ) ^ 2 := by
      rw [Of, hYa]
      ring
    rcases hs with rfl | rfl
    · rw [Hf, ite_eq_right (show ¬((1 : ℕ) = 2) by omega),
        ite_eq_right (show ¬(a = a ∧ (1 : ℕ) = 2) by omega), hWe, hO1]
      have e : c * (((d : ℚ) ^ 2 / (p : ℚ) ^ 2 + W) * ((t + a)⁻¹ - (d : ℚ) / p) - 0) * (p : ℚ) ^ 3
          + 0 * (d : ℚ) ^ 4 / p = c * (((d : ℚ) ^ 2 + W * (p : ℚ) ^ 2) * ((t + a)⁻¹ * p - d)) := by
        field_simp
        ring
      rw [e]
      exact mul_mem hc (mul_mem (add_mem (pow_mem hdZ 2) (mul_mem hW (pow_mem hpZ 2)))
        (sub_mem (mul_mem hXb hpZ) hdZ))
    · rw [Hf, ite_eq_left (show (2 : ℕ) = 2 from rfl),
        ite_eq_left (show a = a ∧ (2 : ℕ) = 2 from ⟨rfl, rfl⟩), hWe, hO1, hO2]
      have e : c * (((d : ℚ) ^ 2 / (p : ℚ) ^ 2 + W) * ((t + a)⁻¹ ^ 2 - (d : ℚ) ^ 2 / (p : ℚ) ^ 2)
            - (mu m (a : ℤ) : ℚ) * ((t + a)⁻¹ - (d : ℚ) / p)) * (p : ℚ) ^ 3 + c * (d : ℚ) ^ 4 / p
          = c * ((d : ℚ) ^ 2 * (t + a)⁻¹ ^ 2 * p + W * (p : ℚ) ^ 3 * (t + a)⁻¹ ^ 2
            - W * p * (d : ℚ) ^ 2 - (mu m (a : ℤ) : ℚ) * ((t + a)⁻¹ * p - d) * (p : ℚ) ^ 2) := by
        field_simp
        ring
      rw [e]
      refine mul_mem hc (sub_mem (sub_mem (add_mem ?_ ?_) ?_) ?_)
      · exact mul_mem (mul_mem (pow_mem hdZ 2) (pow_mem hXb 2)) hpZ
      · exact mul_mem (mul_mem hW (pow_mem hpZ 3)) (pow_mem hXb 2)
      · exact mul_mem (mul_mem hW hpZ) (pow_mem hdZ 2)
      · exact mul_mem (mul_mem hm (sub_mem (mul_mem hXb hpZ) hdZ)) (pow_mem hpZ 2)
  · rw [ite_eq_right (fun h => hba h.1), zero_mul, zero_div, add_zero]
    have hO : ∀ k, Of b k t ∈ Zp p := Of_mem_of hXb (hY b hb1 hbm hba)
    have hUp : Uf m t * (p : ℚ) ^ 2 ∈ Zp p := by
      have e : Uf m t * (p : ℚ) ^ 2
          = (Uf m t - (d : ℚ) ^ 2 / (p : ℚ) ^ 2) * (p : ℚ) ^ 2 + (d : ℚ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact add_mem (mul_mem hU (pow_mem hpZ 2)) (pow_mem hdZ 2)
    have hA : (Uf m t - (lam m (b : ℤ) : ℚ) - 15 * α) * (p : ℚ) ^ 2 ∈ Zp p := by
      rw [sub_mul, sub_mul]
      exact sub_mem (sub_mem hUp (lam_p2_mem hmp b hbm)) (mul_mem h15 (pow_mem hpZ 2))
    have hM := mu_p3_mem (p := p) hmp b hbm
    rw [Hf]
    have e : c * ((Uf m t - (lam m (b : ℤ) : ℚ) - 15 * α) * Of b s t
          - (if s = 2 then (mu m (b : ℤ) : ℚ) * Of b 1 t else 0)) * (p : ℚ) ^ 3
        = c * ((Uf m t - (lam m (b : ℤ) : ℚ) - 15 * α) * (p : ℚ) ^ 2) * Of b s t * p
          - c * (if s = 2 then (mu m (b : ℤ) : ℚ) * (p : ℚ) ^ 3 * Of b 1 t else 0) := by
      split_ifs <;> ring
    rw [e]
    refine sub_mem (mul_mem (mul_mem (mul_mem hc hA) (hO s)) hpZ) (mul_mem hc ?_)
    split_ifs
    · exact mul_mem hM (hO 1)
    · exact zero_mem _

/-! ### The sums -/

/-- The coefficient `ξ_{a,2}`, written as a sum over the index set. -/
noncomputable def selC (m : ℕ) (ξ : Idx m → ℚ) (a : ℕ) : ℚ :=
  ∑ i : Idx m, if (i.1 : ℕ) + 1 = a ∧ (i.2 : ℕ) + 1 = 2 then ξ i else 0

lemma selC_mem {ξ : Idx m → ℚ} (hξ : ∀ i, ξ i ∈ Zp p) (a : ℕ) : selC m ξ a ∈ Zp p := by
  rw [selC]
  refine sum_mem fun i _ => ?_
  split_ifs
  · exact hξ i
  · exact zero_mem _

lemma f_core (hp7 : 7 ≤ p) {ξ : Idx m → ℚ} (hξ : ∀ i, ξ i ∈ Zp p) {d : ℕ}
    (hd : d = 3 ∨ d = 4) {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (hap : m + a < p) :
    fE m ξ ((a : ℚ) - (p : ℚ) / d) * p - selC m ξ a * (d : ℚ) ^ 2 / p ∈ Zp p := by
  obtain ⟨hX, hY, hYa, -⟩ := shift_facts hp7 hd ha1 ham hap
  rw [fE, selC, sum_mul, sum_mul, sum_div, ← sum_sub_distrib]
  refine sum_mem fun i _ => f_term hX hY hYa (by omega) (by have := i.1.isLt; omega)
    (by have := i.2.isLt; omega) (hξ i)

lemma g_core (hp7 : 7 ≤ p) (hmp : m < p) {α : ℚ} (hα : α ∈ Zp p) {η : Idx m → ℚ}
    (hη : ∀ i, η i ∈ Zp p) {d : ℕ} (hd : d = 3 ∨ d = 4) {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hap : m + a < p) :
    gH m α η ((a : ℚ) - (p : ℚ) / d) * (p : ℚ) ^ 3 + selC m η a * (d : ℚ) ^ 4 / p ∈ Zp p := by
  obtain ⟨hX, hY, hYa, hU⟩ := shift_facts hp7 hd ha1 ham hap
  rw [gH, selC, sum_mul, sum_mul, sum_div, ← sum_add_distrib]
  refine sum_mem fun j _ => g_term hmp hap hα hX hY hYa hU (by omega)
    (by have := j.1.isLt; omega) (by have := j.2.isLt; omega) (hη j)

omit hp in
lemma mem_Sset {d a : ℕ} (ha : a ∈ Sset m p d) : 1 ≤ a ∧ a ≤ m ∧ m + a < p := by
  simp only [Sset, mem_filter, mem_Icc] at ha
  omega

end LinIndep.SamplesAux

namespace LinIndep

open NonWolstenholme SamplesAux

variable {m p : ℕ} [Fact p.Prime]

theorem sample_f (hp : 7 ≤ p) (hmp : m < p) (ξ : Idx m → ℚ) (hξ : InLamI m p ξ) (d : ℕ)
    (hd : d = 3 ∨ d = 4) (a : ℕ) (ha : a ∈ Sset m p d) :
    fE m ξ ((a : ℚ) - (p : ℚ) / d) * (p : ℚ) ^ 2 ∈ Zp p := by
  obtain ⟨ha1, ham, hap⟩ := mem_Sset ha
  have h := f_core hp hξ.1 hd ha1 ham hap
  have hS := selC_mem hξ.1 a
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  generalize selC m ξ a = S at h hS
  generalize fE m ξ ((a : ℚ) - (p : ℚ) / d) = F at h ⊢
  have e : F * (p : ℚ) ^ 2 = (F * p - S * (d : ℚ) ^ 2 / p) * p + S * (d : ℚ) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact add_mem (mul_mem h (natCast_mem _ _)) (mul_mem hS (pow_mem (natCast_mem _ _) 2))

theorem sample_g (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (η : Idx m → ℚ)
    (hη : InLamI m p η) (d : ℕ) (hd : d = 3 ∨ d = 4) (a : ℕ) (ha : a ∈ Sset m p d) :
    gH m α η ((a : ℚ) - (p : ℚ) / d) * (p : ℚ) ^ 4 ∈ Zp p := by
  obtain ⟨ha1, ham, hap⟩ := mem_Sset ha
  have h := g_core hp hmp hα hη.1 hd ha1 ham hap
  have hS := selC_mem hη.1 a
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  generalize selC m η a = S at h hS
  generalize gH m α η ((a : ℚ) - (p : ℚ) / d) = G at h ⊢
  have e : G * (p : ℚ) ^ 4 = (G * (p : ℚ) ^ 3 + S * (d : ℚ) ^ 4 / p) * p - S * (d : ℚ) ^ 4 := by
    field_simp
    ring
  rw [e]
  exact sub_mem (mul_mem h (natCast_mem _ _)) (mul_mem hS (pow_mem (natCast_mem _ _) 4))

theorem sample_f_pair (hp : 7 ≤ p) (hmp : m < p) (ξ : Idx m → ℚ) (hξ : InLamI m p ξ) (a : ℕ)
    (ha : a ∈ Sset m p 3) :
    (16 * fE m ξ ((a : ℚ) - (p : ℚ) / 3) - 9 * fE m ξ ((a : ℚ) - (p : ℚ) / 4)) * p ∈ Zp p := by
  obtain ⟨ha1, ham, hap⟩ := mem_Sset ha
  have h3 := f_core hp hξ.1 (d := 3) (Or.inl rfl) ha1 ham hap
  have h4 := f_core hp hξ.1 (d := 4) (Or.inr rfl) ha1 ham hap
  simp only [Nat.cast_ofNat] at h3 h4
  generalize selC m ξ a = S at h3 h4
  generalize fE m ξ ((a : ℚ) - (p : ℚ) / 3) = F3 at h3 ⊢
  generalize fE m ξ ((a : ℚ) - (p : ℚ) / 4) = F4 at h4 ⊢
  have e : (16 * F3 - 9 * F4) * p
      = 16 * (F3 * p - S * (3 : ℚ) ^ 2 / p) - 9 * (F4 * p - S * (4 : ℚ) ^ 2 / p) := by
    ring
  rw [e]
  exact sub_mem (mul_mem (ofNat_mem 16) h3) (mul_mem (ofNat_mem 9) h4)

theorem sample_g_pair (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (η : Idx m → ℚ)
    (hη : InLamI m p η) (a : ℕ) (ha : a ∈ Sset m p 3) :
    (256 * gH m α η ((a : ℚ) - (p : ℚ) / 3) - 81 * gH m α η ((a : ℚ) - (p : ℚ) / 4))
      * (p : ℚ) ^ 3 ∈ Zp p := by
  obtain ⟨ha1, ham, hap⟩ := mem_Sset ha
  have h3 := g_core hp hmp hα hη.1 (d := 3) (Or.inl rfl) ha1 ham hap
  have h4 := g_core hp hmp hα hη.1 (d := 4) (Or.inr rfl) ha1 ham hap
  simp only [Nat.cast_ofNat] at h3 h4
  generalize selC m η a = S at h3 h4
  generalize gH m α η ((a : ℚ) - (p : ℚ) / 3) = G3 at h3 ⊢
  generalize gH m α η ((a : ℚ) - (p : ℚ) / 4) = G4 at h4 ⊢
  have e : (256 * G3 - 81 * G4) * (p : ℚ) ^ 3
      = 256 * (G3 * (p : ℚ) ^ 3 + S * (3 : ℚ) ^ 4 / p)
        - 81 * (G4 * (p : ℚ) ^ 3 + S * (4 : ℚ) ^ 4 / p) := by
    ring
  rw [e]
  exact sub_mem (mul_mem (ofNat_mem 256) h3) (mul_mem (ofNat_mem 81) h4)

theorem sample_N (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLamI m p ξ) (hη : InLamI m p η) (n : ℕ) (hn : n ∈ Nset m p) :
    fE m ξ n ∈ Zp p ∧ gH m α η n ∈ Zp p := by
  simp only [Nset, mem_filter, mem_Ioc] at hn
  obtain ⟨⟨hn1, hn2⟩, hmn⟩ := hn
  have hinv : ∀ u : ℤ, u ≠ 0 → -(m : ℤ) ≤ u → u ≤ m → ((n : ℚ) + u)⁻¹ ∈ Zp p := by
    intro u hu0 hu1 hu2
    have e : (n : ℚ) + u = ((((n : ℤ) + u : ℤ)) : ℚ) := by push_cast; ring
    rw [e]
    exact inv_int_mem_of_lt _ (by omega) (by omega) (by omega)
  have hX : ∀ b : ℕ, 1 ≤ b → b ≤ m → ((n : ℚ) + b)⁻¹ ∈ Zp p := fun b h1 h2 => by
    have := hinv b (by omega) (by omega) (by omega)
    rwa [Int.cast_natCast] at this
  have hY : ∀ b : ℕ, 1 ≤ b → b ≤ m → ((n : ℚ) - b)⁻¹ ∈ Zp p := fun b h1 h2 => by
    have := hinv (-(b : ℤ)) (by omega) (by omega) (by omega)
    rwa [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at this
  have hU : Uf m (n : ℚ) ∈ Zp p := by
    rw [Uf]
    refine sum_mem fun z hz => ?_
    simp only [poles, mem_erase, mem_Icc] at hz
    exact pow_mem (hinv z hz.1 hz.2.1 hz.2.2) 2
  constructor
  · rw [fE]
    refine sum_mem fun i _ => mul_mem (hξ.1 i) (Ef_mem_of ?_ ?_ _)
    · exact hX _ (by omega) (by have := i.1.isLt; omega)
    · exact hY _ (by omega) (by have := i.1.isLt; omega)
  · rw [gH]
    refine sum_mem fun j _ => mul_mem (hη.1 j) ?_
    have hj := j.1.isLt
    exact Hf_mem_of hα hU (lam_mem _ (by omega)) (mu_mem _ (by omega))
      (Of_mem_of (hX _ (by omega) (by omega)) (hY _ (by omega) (by omega)))

theorem Sset_three_sub (m p : ℕ) : Sset m p 3 ⊆ Sset m p 4 := by
  intro a ha
  simp only [Sset, mem_filter, mem_Icc] at ha ⊢
  omega

end LinIndep
