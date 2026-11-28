/-
Lemma 3.3 of the note in bilinear form: for `ξ ∈ Λ`, `η ∈ Λ'` and a prime `p > m` satisfying the
relation, `M_m(ξ, η)` is congruent modulo `p` to the sample terms plus the collision terms.
-/
import LinIndep.Harmonic
import LinIndep.PFIdentity
import LinIndep.LocalCoeff

open Finset

namespace LinIndep

open NonWolstenholme

namespace MLLAux

variable {p : ℕ} [hpf : Fact p.Prime]

/-- `x ≡ y (mod p)` for rational numbers: `(x - y)/p` is `p`-integral. -/
def MC (p : ℕ) [Fact p.Prime] (x y : ℚ) : Prop := (x - y) / p ∈ Zp p

theorem MC.refl (x : ℚ) : MC p x x := by simp [MC, zero_mem]

theorem MC.of_eq {x y : ℚ} (h : x = y) : MC p x y := h ▸ MC.refl x

theorem MC.symm {x y : ℚ} (h : MC p x y) : MC p y x := by
  unfold MC at *
  have := neg_mem h
  convert this using 1
  ring

theorem MC.trans {x y z : ℚ} (h1 : MC p x y) (h2 : MC p y z) : MC p x z := by
  unfold MC at *
  have := add_mem h1 h2
  convert this using 1
  ring

theorem MC.add {x y x' y' : ℚ} (h1 : MC p x y) (h2 : MC p x' y') : MC p (x + x') (y + y') := by
  unfold MC at *
  have := add_mem h1 h2
  convert this using 1
  ring

theorem MC.sub {x y x' y' : ℚ} (h1 : MC p x y) (h2 : MC p x' y') : MC p (x - x') (y - y') := by
  unfold MC at *
  have := sub_mem h1 h2
  convert this using 1
  ring

theorem MC.neg {x y : ℚ} (h : MC p x y) : MC p (-x) (-y) := by
  unfold MC at *
  have := neg_mem h
  convert this using 1
  ring

theorem MC.mul_left {c x y : ℚ} (hc : c ∈ Zp p) (h : MC p x y) : MC p (c * x) (c * y) := by
  unfold MC at *
  have := mul_mem hc h
  convert this using 1
  ring

theorem MC.sum {ι : Type*} (s : Finset ι) {f g : ι → ℚ} (h : ∀ i ∈ s, MC p (f i) (g i)) :
    MC p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold MC at *
  rw [← sum_sub_distrib, sum_div]
  exact sum_mem h

theorem p_ne_zero : (p : ℚ) ≠ 0 := by
  have := hpf.out.pos
  positivity

theorem MC.mem {x y : ℚ} (hx : x ∈ Zp p) (h : MC p x y) : y ∈ Zp p := by
  unfold MC at h
  have e : y = x - (p : ℚ) * ((x - y) / p) := by
    field_simp [p_ne_zero (p := p)]
    ring
  rw [e]
  exact sub_mem hx (mul_mem (natCast_mem _ p) h)

theorem MC.mul {x y x' y' : ℚ} (hx : x ∈ Zp p) (hy' : y' ∈ Zp p) (h1 : MC p x x')
    (h2 : MC p y y') : MC p (x * y) (x' * y') := by
  unfold MC at *
  have := add_mem (mul_mem hx h2) (mul_mem h1 hy')
  convert this using 1
  ring

theorem MC.pow {x y : ℚ} (hx : x ∈ Zp p) (hy : y ∈ Zp p) (h : MC p x y) (k : ℕ) :
    MC p (x ^ k) (y ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact MC.refl _
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact MC.mul (pow_mem hx k) hy ih h

theorem MC.p_mul {y : ℚ} (hy : y ∈ Zp p) : MC p ((p : ℚ) * y) 0 := by
  unfold MC
  rw [sub_zero, mul_div_cancel_left₀ _ (p_ne_zero (p := p))]
  exact hy

theorem MC.zero_iff {x : ℚ} : MC p x 0 ↔ x / p ∈ Zp p := by
  simp [MC]

/-! ### `p`-integrality of some rationals -/

theorem natCast_inv_mem (n : ℕ) (h0 : 0 < n) (h : n < p) : (n : ℚ)⁻¹ ∈ Zp p := by
  rw [mem_Zp]
  have e : ((n : ℚ)⁻¹).den = n := by
    have := Rat.inv_intCast_den (n : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at this
    rw [this]
    simp only [Nat.cast_eq_zero]
    simp [show n ≠ 0 by omega]
  rw [e]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

theorem intCast_inv_mem (N : ℤ) (hN : ¬ (p : ℤ) ∣ N) : (N : ℚ)⁻¹ ∈ Zp p := by
  rw [mem_Zp, Rat.inv_intCast_den]
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
  simp only [hN0, ite_false]
  intro hd
  exact hN (Int.natCast_dvd.2 hd)

theorem padicNorm_lt_of_MC {x : ℚ} (N : ℤ) (h : MC p x N) : padicNorm p (x - N) < 1 := by
  unfold MC at h
  rw [mem_Zp_iff_padicNorm, padicNorm.div, padicNorm.padicNorm_p_of_prime] at h
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hpf.out.one_lt
  have hpos : (0 : ℚ) < (p : ℚ)⁻¹ := by positivity
  rw [div_le_iff₀ hpos] at h
  have : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  linarith

/-- If `x ≡ N (mod p)` for an integer `N` prime to `p`, then `x⁻¹` is `p`-integral and
`x⁻¹ ≡ N⁻¹`. -/
theorem inv_cong (N : ℤ) (hN : ¬ (p : ℤ) ∣ N) {x : ℚ} (h : MC p x N) :
    x⁻¹ ∈ Zp p ∧ MC p x⁻¹ (N : ℚ)⁻¹ := by
  have h1 := padicNorm_lt_of_MC N h
  have hN1 : padicNorm p (N : ℚ) = 1 := (padicNorm.int_eq_one_iff N).2 hN
  have hx : padicNorm p x = 1 := by
    have e : x = (N : ℚ) + (x - N) := by ring
    rw [e, padicNorm.add_eq_max_of_ne (by rw [hN1]; exact ne_of_gt h1), hN1]
    exact max_eq_left h1.le
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hN0 : (N : ℚ) ≠ 0 := by
    rintro h0
    rw [h0, padicNorm.zero] at hN1
    exact zero_ne_one hN1
  have hxi : x⁻¹ ∈ Zp p := by
    rw [mem_Zp_iff_padicNorm, inv_eq_one_div, padicNorm.div, hx, padicNorm.one]
    norm_num
  refine ⟨hxi, ?_⟩
  unfold MC at *
  have := mul_mem (mul_mem (neg_mem h) hxi) (intCast_inv_mem N hN)
  convert this using 1
  field_simp
  ring

theorem inv_pow_cong (N : ℤ) (hN : ¬ (p : ℤ) ∣ N) {x y : ℚ} (hx : MC p x N) (hy : MC p y N)
    (k : ℕ) : x⁻¹ ^ k ∈ Zp p ∧ MC p (x⁻¹ ^ k) (y⁻¹ ^ k) := by
  obtain ⟨hx1, hx2⟩ := inv_cong N hN hx
  obtain ⟨hy1, hy2⟩ := inv_cong N hN hy
  refine ⟨pow_mem hx1 k, ?_⟩
  exact MC.pow hx1 hy1 (hx2.trans hy2.symm) k

theorem MC_intCast_add_p (N : ℤ) (c : ℚ) (hc : c ∈ Zp p) : MC p ((N : ℚ) + p * c) N := by
  unfold MC
  convert hc using 1
  field_simp [p_ne_zero (p := p)]
  ring

/-! ### Facts on the prime -/

theorem not_dvd_small (hp : 7 ≤ p) (n : ℕ) (h0 : 1 < n) (hn : n < 5) : ¬ n ∣ p := by
  intro h
  rcases (Nat.dvd_prime hpf.out).1 h with h1 | h1 <;> omega

theorem p_mod (hp : 7 ≤ p) : p % 2 = 1 ∧ (p % 3 = 1 ∨ p % 3 = 2) := by
  have h2 := not_dvd_small hp 2 (by norm_num) (by norm_num)
  have h3 := not_dvd_small hp 3 (by norm_num) (by norm_num)
  omega

theorem int_not_dvd (N : ℤ) (hlo : -(p : ℤ) < N) (hhi : N < 2 * p) (h0 : N ≠ 0) (h1 : N ≠ p) :
    ¬ (p : ℤ) ∣ N := by
  rintro ⟨q, rfl⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
  rcases lt_trichotomy q 0 with hq | hq | hq
  · nlinarith
  · simp [hq] at h0
  · rcases (show q = 1 ∨ 2 ≤ q by omega) with hq1 | hq1
    · simp [hq1] at h1
    · nlinarith

/-! ### `T_R` and `R` -/

/-- `T_R(z) = ∑ c_{u,k} D_{u,k}(z)`. -/
noncomputable def Tz (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (z : ℚ) : ℚ :=
  ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, cc m α ξ η u k * Ds z u k

/-- `R(t) = ∑ c_{u,k} (t+u)^{-k}`. -/
noncomputable def Rf (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (t : ℚ) : ℚ :=
  ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, cc m α ξ η u k * (t + u)⁻¹ ^ k

theorem mem_poles {m : ℕ} {u : ℤ} : u ∈ poles m ↔ u ≠ 0 ∧ -(m : ℤ) ≤ u ∧ u ≤ m := by
  simp [poles]

theorem inverse_neg_pow' (u : ℚ) (k : ℕ) :
    Ring.inverse (-u) ^ k = (-1) ^ k * Ring.inverse u ^ k := by
  simp only [Ring.inverse_eq_inv']
  rw [inv_neg, neg_pow]

theorem sum_Icc_one_eq_range' (f : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem Ds_refl (z : ℚ) (x : ℤ) (k : ℕ) :
    Ds (-1 - z) x k = (-1) ^ (k + 1) * Ds z (-x) k := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ (0 ≤ x) := by omega
    have h2 : 0 ≤ -x := by omega
    simp only [Ds, h1, h2, ite_false, ite_true, sum_Icc_one_eq_range', mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : -1 - z - (j : ℚ) = -(z + ((j + 1 : ℕ) : ℚ)) := by push_cast; ring
    rw [this, inverse_neg_pow', pow_succ]; ring
  · simp [Ds]
  · have h1 : ¬ (0 ≤ -x) := by omega
    have h2 : 0 ≤ x := by omega
    simp only [Ds, h1, h2, ite_false, ite_true, sum_Icc_one_eq_range', neg_neg, mul_neg, mul_sum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : -1 - z + ((j + 1 : ℕ) : ℚ) = -(z - (j : ℚ)) := by push_cast; ring
    rw [this, inverse_neg_pow', pow_succ]; ring

theorem sum_poles_neg (m : ℕ) (F : ℤ → ℚ) : ∑ u ∈ poles m, F (-u) = ∑ u ∈ poles m, F u := by
  refine sum_nbij' (fun u => -u) (fun u => -u) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_poles] at *
    omega
  · intro u hu
    rw [mem_poles] at *
    omega
  · intro u _; simp
  · intro u _; simp
  · intro u _; rfl

theorem Tz_reflect (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (z : ℚ) :
    Tz m α ξ η (-1 - z) = Tz m α ξ η z := by
  unfold Tz
  simp_rw [Ds_refl]
  rw [← sum_poles_neg]
  refine sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
  rw [cc_odd, neg_neg]
  have h : (-1 : ℚ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (cc m α ξ η u k * Ds z u k) * h

/-- `z_d = h_d - p/d`. -/
noncomputable def zd (p d : ℕ) : ℚ := ((p / d : ℕ) : ℚ) - (p : ℚ) / d

theorem Tz_zd (hp : 7 ≤ p) (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (d : ℕ) (hd : d = 3 ∨ d = 4) :
    Tz m α ξ η (-(1 / d : ℚ)) = Tz m α ξ η (zd p d) := by
  obtain ⟨h2, h3⟩ := p_mod hp
  have hmod : p % d = 1 ∨ p % d = d - 1 := by rcases hd with rfl | rfl <;> omega
  have hd0 : (d : ℚ) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hdiv := Nat.div_add_mod p d
  rcases hmod with hm | hm
  · congr 1
    have e : (p : ℚ) = d * ((p / d : ℕ) : ℚ) + 1 := by
      have : p = d * (p / d) + 1 := by omega
      exact_mod_cast this
    unfold zd
    rw [e]
    field_simp
    ring
  · rw [← Tz_reflect m α ξ η (zd p d)]
    congr 1
    have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> norm_num
    have e : (p : ℚ) = d * ((p / d : ℕ) : ℚ) + d - 1 := by
      have : p + 1 = d * (p / d) + d := by omega
      have : ((p + 1 : ℕ) : ℚ) = ((d * (p / d) + d : ℕ) : ℚ) := by rw [this]
      push_cast at this
      linarith
    unfold zd
    rw [e]
    field_simp
    ring

/-! ### Integrality of the coefficients -/

theorem kap0_mem (k i j : Fin 6) : kap0 k i j ∈ Zp p := by
  have h : (kap0 k i j).den = 1 := by revert k i j; decide
  rw [mem_Zp, h]
  exact hpf.out.not_dvd_one

theorem kap1_mem (k i j : Fin 6) : kap1 k i j ∈ Zp p := by
  have h : (kap1 k i j).den = 1 := by revert k i j; decide
  rw [mem_Zp, h]
  exact hpf.out.not_dvd_one

theorem K_mem {m : ℕ} (hp : 7 ≤ p) (hmp : m < p) (ξ η : Idx m → ℚ) (hξ : InLam m p ξ)
    (hη : InLamO m p η) (a : ℕ) (ha : a ∈ pairs m p) (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : ∀ i j, M i j ∈ Zp p) : ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * M i j ∈ Zp p :=
  sum_mem fun i _ => sum_mem fun j _ =>
    mul_mem (mul_mem (xv_mem hp hmp ξ hξ a ha i) (yv_mem hp hmp η hη a ha j)) (hM i j)

theorem cc_of_rho {c : ℚ} (k : ℕ) (h : c / (p : ℚ) ^ k ∈ Zp p) : c ∈ Zp p := by
  have e : c = c / (p : ℚ) ^ k * (p : ℚ) ^ k := by
    field_simp [p_ne_zero (p := p)]
  rw [e]
  exact mul_mem h (pow_mem (natCast_mem _ _) _)

theorem cc_mem {m : ℕ} (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLam m p ξ) (hη : InLamO m p η) (u : ℤ) (hu : u ∈ poles m) (k : ℕ) :
    cc m α ξ η u k ∈ Zp p := by
  by_cases hk : k = 0 ∨ 6 < k
  · rw [cc_zero m α ξ η u k (Or.inr hk)]; exact zero_mem _
  obtain ⟨k', rfl⟩ : ∃ k' : Fin 6, k = (k' : ℕ) + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
  by_cases hnc : |u| + m < p
  · exact cc_noncoll hp hmp α hα ξ η hξ.1 hη.1 u hu hnc _
  have hneg : ∀ a ∈ pairs m p, cc m α ξ η (-(a : ℤ)) ((k' : ℕ) + 1) ∈ Zp p := fun a ha =>
    cc_of_rho _ ((MC.symm (cc_at_a hp hmp α hα ξ η hξ hη a ha k')).mem
      (K_mem hp hmp ξ η hξ hη a ha _ (kap0_mem k')))
  have hpa : ∀ a ∈ pairs m p, cc m α ξ η ((p : ℤ) - a) ((k' : ℕ) + 1) ∈ Zp p := fun a ha =>
    cc_of_rho _ ((MC.symm (cc_at_pa hp hmp α hα ξ η hξ hη a ha k')).mem
      (K_mem hp hmp ξ η hξ hη a ha _ (kap1_mem k')))
  have hsgn : (-1 : ℚ) ^ ((k' : ℕ) + 1 + 1) ∈ Zp p := pow_mem (neg_mem (one_mem _)) _
  rw [mem_poles] at hu
  have habs := abs_choice u
  have habs0 := abs_nonneg u
  obtain ⟨h2, -⟩ := p_mod hp
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ, |u| = a' := ⟨|u|.toNat, by omega⟩
  rcases (show u = a' ∨ u = -a' by omega) with hu1 | hu1 <;>
    rcases (show 2 * a' < p ∨ p < 2 * a' by omega) with h3 | h3
  · have ha : a' ∈ pairs m p := by simp only [pairs, mem_filter, mem_Icc]; omega
    rw [hu1, show ((a' : ℕ) : ℤ) = -(-(a' : ℤ)) by ring, cc_odd]
    exact mul_mem hsgn (hneg a' ha)
  · have ha : p - a' ∈ pairs m p := by simp only [pairs, mem_filter, mem_Icc]; omega
    have := hpa (p - a') ha
    rwa [show ((p : ℤ) - ((p - a' : ℕ) : ℤ)) = a' by omega, ← hu1] at this
  · have ha : a' ∈ pairs m p := by simp only [pairs, mem_filter, mem_Icc]; omega
    rw [hu1]
    exact hneg a' ha
  · have ha : p - a' ∈ pairs m p := by simp only [pairs, mem_filter, mem_Icc]; omega
    have := hpa (p - a') ha
    rw [hu1, show (-(a' : ℤ)) = -((p : ℤ) - ((p - a' : ℕ) : ℤ)) by omega, cc_odd]
    exact mul_mem hsgn this

/-! ### Comparison of `D_{u,k}(z_d)` with `D_{u,k}(h_d + p)` -/

theorem sum_split_cong {s : Finset ℕ} {F G : ℕ → ℚ} (j0 : ℕ)
    (h : ∀ j ∈ s, j ≠ j0 → MC p (F j) (G j)) :
    MC p (∑ j ∈ s, F j) (∑ j ∈ s, G j + if j0 ∈ s then F j0 - G j0 else 0) := by
  by_cases hj : j0 ∈ s
  · rw [ite_eq_left hj, ← add_sum_erase s F hj, ← add_sum_erase s G hj]
    have := MC.sum (s.erase j0) (fun j hj' => h j (mem_of_mem_erase hj') (ne_of_mem_erase hj'))
    have e : G j0 + ∑ x ∈ s.erase j0, G x + (F j0 - G j0) = F j0 + ∑ x ∈ s.erase j0, G x := by
      ring
    rw [e]
    exact MC.add (MC.refl _) this
  · rw [ite_eq_right hj, add_zero]
    exact MC.sum s (fun j hj' => h j hj' (by rintro rfl; exact hj hj'))

theorem Ds_split (z z' : ℚ) (u : ℤ) (k j1 j2 : ℕ)
    (h1 : ∀ j : ℕ, j < (-u).toNat → j ≠ j1 → MC p ((z - j)⁻¹ ^ k) ((z' - j)⁻¹ ^ k))
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ u.toNat → j ≠ j2 → MC p ((z + j)⁻¹ ^ k) ((z' + j)⁻¹ ^ k)) :
    MC p (Ds z u k) (Ds z' u k
      + ((if u < 0 ∧ j1 < (-u).toNat then -((z - j1)⁻¹ ^ k - (z' - j1)⁻¹ ^ k) else 0)
       + (if 0 ≤ u ∧ 1 ≤ j2 ∧ j2 ≤ u.toNat then (z + j2)⁻¹ ^ k - (z' + j2)⁻¹ ^ k else 0))) := by
  unfold Ds
  simp only [Ring.inverse_eq_inv']
  by_cases hu : 0 ≤ u
  · have key := sum_split_cong (p := p) (s := Icc 1 u.toNat) (F := fun j => (z + j)⁻¹ ^ k)
      (G := fun j => (z' + j)⁻¹ ^ k) j2
      (fun j hj hne => h2 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 hne)
    have hu' : ¬ u < 0 := by omega
    simp only [hu, hu', ite_true, false_and, ite_false, true_and, zero_add, mem_Icc] at key ⊢
    exact key
  · have key := sum_split_cong (p := p) (s := range (-u).toNat) (F := fun j => (z - j)⁻¹ ^ k)
      (G := fun j => (z' - j)⁻¹ ^ k) j1 (fun j hj hne => h1 j (mem_range.1 hj) hne)
    have hu' : u < 0 := by omega
    simp only [hu, hu', false_and, ite_false, true_and, add_zero, mem_range] at key ⊢
    convert MC.neg key using 1
    split_ifs <;> ring

/-- `h_d + p`. -/
noncomputable def Hd (p d : ℕ) : ℚ := ((p / d : ℕ) : ℚ) + p

/-- The contribution of the index `i = -h_d`. -/
noncomputable def corrA (p d k : ℕ) : ℚ := (1 - (-(d : ℚ)) ^ k) / (p : ℚ) ^ k

/-- The contribution of the index `i = p - h_d`. -/
noncomputable def corrB (p d k : ℕ) : ℚ := (((d : ℚ) / (d - 1)) ^ k - (1 / 2 : ℚ) ^ k) / (p : ℚ) ^ k

/-- `D_{u,k}(z_d) - D_{u,k}(h_d+p)` modulo `p`. -/
noncomputable def corr (p d : ℕ) (u : ℤ) (k : ℕ) : ℚ :=
  (if u < -((p / d : ℕ) : ℤ) then corrA p d k else 0)
    + (if (p : ℤ) - ((p / d : ℕ) : ℤ) ≤ u then corrB p d k else 0)

theorem d_facts {d : ℕ} (hd : d = 3 ∨ d = 4) : (d : ℚ) ≠ 0 ∧ (d : ℚ) - 1 ≠ 0 := by
  rcases hd with rfl | rfl <;> norm_num

theorem MC_sub_pd (hp : 7 ≤ p) (d : ℕ) (hd : d = 3 ∨ d = 4) (y : ℚ) :
    MC p (y - (p : ℚ) / d) y := by
  unfold MC
  have hd0 := (d_facts hd).1
  have e : (y - (p : ℚ) / d - y) / p = -(d : ℚ)⁻¹ := by
    field_simp [p_ne_zero (p := p)]
    ring
  rw [e]
  exact neg_mem (natCast_inv_mem d (by rcases hd with rfl | rfl <;> norm_num)
    (by rcases hd with rfl | rfl <;> omega))

theorem MC_add_p (y : ℚ) : MC p (y + p) y := by
  unfold MC
  rw [add_sub_cancel_left, div_self (p_ne_zero (p := p))]
  exact one_mem _

theorem Ds_zd (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (d : ℕ) (hd : d = 3 ∨ d = 4) (u : ℤ)
    (hu : u ∈ poles m) (k : ℕ) :
    MC p (Ds (zd p d) u k) (Ds (Hd p d) u k + corr p d u k) := by
  have hh1 : 2 * (p / d) < p ∧ 1 ≤ p / d := by rcases hd with rfl | rfl <;> omega
  obtain ⟨hd0, hd1⟩ := d_facts hd
  rw [mem_poles] at hu
  have key := Ds_split (p := p) (zd p d) (Hd p d) u k (p / d) (p - p / d) ?_ ?_
  · convert key using 2
    unfold corr
    congr 1
    · by_cases hc : u < -((p / d : ℕ) : ℤ)
      · have hc' : u < 0 ∧ p / d < (-u).toNat := by omega
        rw [ite_eq_left hc, ite_eq_left hc']
        have e1 : zd p d - ((p / d : ℕ) : ℚ) = -((p : ℚ) / d) := by unfold zd; ring
        have e2 : Hd p d - ((p / d : ℕ) : ℚ) = p := by unfold Hd; ring
        rw [e1, e2]
        unfold corrA
        have : (-((p : ℚ) / d))⁻¹ = (-(d : ℚ)) * (p : ℚ)⁻¹ := by rw [inv_neg, inv_div]; ring
        rw [this, mul_pow, inv_pow]
        ring
      · have hc' : ¬ (u < 0 ∧ p / d < (-u).toNat) := by omega
        rw [ite_eq_right hc, ite_eq_right hc']
    · by_cases hc : (p : ℤ) - ((p / d : ℕ) : ℤ) ≤ u
      · have hc' : 0 ≤ u ∧ 1 ≤ p - p / d ∧ p - p / d ≤ u.toNat := by omega
        rw [ite_eq_left hc, ite_eq_left hc']
        have e0 : ((p - p / d : ℕ) : ℚ) = (p : ℚ) - ((p / d : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega)]
        have e1 : zd p d + ((p - p / d : ℕ) : ℚ) = (p : ℚ) - p / d := by rw [e0]; unfold zd; ring
        have e2 : Hd p d + ((p - p / d : ℕ) : ℚ) = 2 * p := by rw [e0]; unfold Hd; ring
        rw [e1, e2]
        unfold corrB
        have f1 : ((p : ℚ) - p / d)⁻¹ = ((d : ℚ) / (d - 1)) * (p : ℚ)⁻¹ := by
          field_simp [p_ne_zero (p := p)]
        have f2 : (2 * (p : ℚ))⁻¹ = (1 / 2 : ℚ) * (p : ℚ)⁻¹ := by
          field_simp [p_ne_zero (p := p)]
        rw [f1, f2, mul_pow, mul_pow, inv_pow]
        ring
      · have hc' : ¬ (0 ≤ u ∧ 1 ≤ p - p / d ∧ p - p / d ≤ u.toNat) := by omega
        rw [ite_eq_right hc, ite_eq_right hc']
  · intro j hj hne
    have hN : ¬ (p : ℤ) ∣ (((p / d : ℕ) : ℤ) - j) :=
      int_not_dvd _ (by omega) (by omega) (by omega) (by omega)
    have ec : (((((p / d : ℕ) : ℤ) - j : ℤ)) : ℚ) = ((p / d : ℕ) : ℚ) - (j : ℚ) := by
      simp only [Int.cast_sub, Int.cast_natCast]
    refine (inv_pow_cong _ hN ?_ ?_ k).2
    · have e : zd p d - (j : ℚ) = (((((p / d : ℕ) : ℤ) - j : ℤ)) : ℚ) - (p : ℚ) / d := by
        rw [ec]; unfold zd; ring
      rw [e]
      exact MC_sub_pd hp d hd _
    · have e : Hd p d - (j : ℚ) = (((((p / d : ℕ) : ℤ) - j : ℤ)) : ℚ) + p := by
        rw [ec]; unfold Hd; ring
      rw [e]
      exact MC_add_p _
  · intro j hj1 hj2 hne
    have hN : ¬ (p : ℤ) ∣ (((p / d : ℕ) : ℤ) + j) :=
      int_not_dvd _ (by omega) (by omega) (by omega) (by omega)
    have ec : (((((p / d : ℕ) : ℤ) + j : ℤ)) : ℚ) = ((p / d : ℕ) : ℚ) + (j : ℚ) := by
      simp only [Int.cast_add, Int.cast_natCast]
    refine (inv_pow_cong _ hN ?_ ?_ k).2
    · have e : zd p d + (j : ℚ) = (((((p / d : ℕ) : ℤ) + j : ℤ)) : ℚ) - (p : ℚ) / d := by
        rw [ec]; unfold zd; ring
      rw [e]
      exact MC_sub_pd hp d hd _
    · have e : Hd p d + (j : ℚ) = (((((p / d : ℕ) : ℤ) + j : ℤ)) : ℚ) + p := by
        rw [ec]; unfold Hd; ring
      rw [e]
      exact MC_add_p _

/-- `∑ c_{u,k} (D_{u,k}(z_d) - D_{u,k}(h_d+p))` modulo `p`. -/
noncomputable def Cd (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (p d : ℕ) : ℚ :=
  ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, cc m α ξ η u k * corr p d u k

theorem Tz_cong (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLam m p ξ) (hη : InLamO m p η) (d : ℕ) (hd : d = 3 ∨ d = 4) :
    MC p (Tz m α ξ η (zd p d)) (Tz m α ξ η (Hd p d) + Cd m α ξ η p d) := by
  unfold Tz Cd
  rw [← sum_add_distrib]
  refine MC.sum _ fun u hu => ?_
  rw [← sum_add_distrib]
  refine MC.sum _ fun k _ => ?_
  rw [← mul_add]
  exact MC.mul_left (cc_mem hp hmp α hα ξ η hξ hη u hu k) (Ds_zd hp hmp d hd u hu k)

/-! ### The shift identity -/

theorem toNat_cast (x : ℤ) (hx : 0 ≤ x) : ((x.toNat : ℕ) : ℚ) = (x : ℚ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hx]

theorem Ds_succ_u (z : ℚ) (u : ℤ) (k : ℕ) : Ds z (u + 1) k = Ds z u k + (z + u + 1)⁻¹ ^ k := by
  unfold Ds
  simp only [Ring.inverse_eq_inv']
  rcases lt_trichotomy u (-1) with hu | rfl | hu
  · have h1 : ¬ 0 ≤ u + 1 := by omega
    have h2 : ¬ 0 ≤ u := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have e : (-u).toNat = (-(u + 1)).toNat + 1 := by omega
    rw [e, sum_range_succ]
    have e2 : z - (((-(u + 1)).toNat : ℕ) : ℚ) = z + u + 1 := by
      rw [toNat_cast _ (by omega)]
      push_cast
      ring
    rw [e2]
    ring
  · norm_num
  · have h1 : 0 ≤ u + 1 := by omega
    have h2 : 0 ≤ u := by omega
    rw [ite_eq_left h1, ite_eq_left h2]
    have e : (u + 1).toNat = u.toNat + 1 := by omega
    rw [e, sum_Icc_succ_top (by omega)]
    have e2 : (((u.toNat + 1 : ℕ)) : ℚ) = (u : ℚ) + 1 := by
      push_cast
      rw [toNat_cast _ h2]
    rw [e2, add_assoc]

theorem Ds_succ_z (z : ℚ) (u : ℤ) (k : ℕ) :
    Ds (z + 1) u k - Ds z u k = (z + 1 + u)⁻¹ ^ k - (z + 1)⁻¹ ^ k := by
  induction u using Int.induction_on with
  | zero => simp [Ds]
  | succ i ih =>
    rw [Ds_succ_u (z + 1), Ds_succ_u z]
    have e1 : z + 1 + ((i : ℤ) : ℚ) + 1 = z + 1 + (((i : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
    have e2 : z + ((i : ℤ) : ℚ) + 1 = z + 1 + ((i : ℤ) : ℚ) := by ring
    rw [e1, e2]
    linear_combination ih
  | pred i ih =>
    have h1 := Ds_succ_u (z + 1) (-(i : ℤ) - 1) k
    have h2 := Ds_succ_u z (-(i : ℤ) - 1) k
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h1 h2
    have e1 : z + 1 + (((-(i : ℤ) - 1) : ℤ) : ℚ) + 1 = z + 1 + ((-(i : ℤ) : ℤ) : ℚ) := by
      push_cast; ring
    have e2 : z + (((-(i : ℤ) - 1) : ℤ) : ℚ) + 1 = z + 1 + (((-(i : ℤ) - 1) : ℤ) : ℚ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    linear_combination ih - h1 + h2

theorem Ds_shift (z0 : ℚ) (G H : ℕ) (hGH : G ≤ H) (u : ℤ) (k : ℕ) :
    Ds ((H : ℚ) + z0) u k - Ds ((G : ℚ) + z0) u k
      = ∑ n ∈ Ioc G H, (((n : ℚ) + z0 + u)⁻¹ ^ k - ((n : ℚ) + z0)⁻¹ ^ k) := by
  induction H, hGH using Nat.le_induction with
  | base => simp
  | succ H hGH ih =>
    rw [sum_Ioc_succ_top hGH, ← ih]
    have := Ds_succ_z ((H : ℚ) + z0) u k
    have e2 : (H : ℚ) + z0 + 1 = ((H + 1 : ℕ) : ℚ) + z0 := by push_cast; ring
    rw [e2] at this
    linear_combination this

omit hpf in
theorem Tz_shift (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) :
    Tz m α ξ η (Hd p 3) - Tz m α ξ η (Hd p 4)
      = ∑ n ∈ Ioc (p / 4) (p / 3), Rf m α ξ η ((n : ℚ) + p)
        - ∑ k ∈ Icc 1 6, (∑ u ∈ poles m, cc m α ξ η u k)
            * ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ) + p)⁻¹ ^ k := by
  have hle : p / 4 ≤ p / 3 := Nat.div_le_div_left (by norm_num) (by norm_num)
  unfold Tz Hd Rf
  rw [← sum_sub_distrib]
  have step : ∀ u ∈ poles m,
      ∑ k ∈ Icc 1 6, cc m α ξ η u k * Ds (((p / 3 : ℕ) : ℚ) + p) u k
        - ∑ k ∈ Icc 1 6, cc m α ξ η u k * Ds (((p / 4 : ℕ) : ℚ) + p) u k
      = ∑ k ∈ Icc 1 6, ∑ n ∈ Ioc (p / 4) (p / 3),
          (cc m α ξ η u k * ((n : ℚ) + p + u)⁻¹ ^ k - cc m α ξ η u k * ((n : ℚ) + p)⁻¹ ^ k) := by
    intro u _
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sub, Ds_shift (p : ℚ) (p / 4) (p / 3) hle u k, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  rw [sum_congr rfl step]
  simp only [sum_sub_distrib]
  congr 1
  · calc _ = ∑ u ∈ poles m, ∑ n ∈ Ioc (p / 4) (p / 3), ∑ k ∈ Icc 1 6,
          cc m α ξ η u k * ((n : ℚ) + p + u)⁻¹ ^ k := sum_congr rfl fun u _ => sum_comm
      _ = _ := sum_comm
  · rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]

/-! ### The harmonic sums -/

theorem sum_Icc16 (f : ℕ → ℚ) : ∑ k ∈ Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num),
    sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton]

theorem MC_zero_of_cast {x : ℚ} (hx : x ∈ Zp p) (h : ((x : ℚ) : ZMod p) = 0) : MC p x 0 := by
  have h1 := padicNorm_le_of_red_eq_zero p (q := ⟨x, hx⟩) h
  rw [MC.zero_iff, mem_Zp_iff_padicNorm, padicNorm.div, padicNorm.padicNorm_p_of_prime]
  have hpos : (0 : ℚ) < (p : ℚ)⁻¹ := by have := hpf.out.pos; positivity
  rw [div_le_iff₀ hpos, one_mul]
  exact h1

theorem cast_add' {x y : ℚ} (hx : x ∈ Zp p) (hy : y ∈ Zp p) :
    ((x + y : ℚ) : ZMod p) = (x : ZMod p) + (y : ZMod p) :=
  Rat.cast_add_of_ne_zero (den_ne_zero_of_mem p hx) (den_ne_zero_of_mem p hy)

theorem cast_sub' {x y : ℚ} (hx : x ∈ Zp p) (hy : y ∈ Zp p) :
    ((x - y : ℚ) : ZMod p) = (x : ZMod p) - (y : ZMod p) :=
  Rat.cast_sub_of_ne_zero (den_ne_zero_of_mem p hx) (den_ne_zero_of_mem p hy)

theorem cast_mul' {x y : ℚ} (hx : x ∈ Zp p) (hy : y ∈ Zp p) :
    ((x * y : ℚ) : ZMod p) = (x : ZMod p) * (y : ZMod p) :=
  Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem p hx) (den_ne_zero_of_mem p hy)

theorem cast_pow' {x : ℚ} (hx : x ∈ Zp p) (k : ℕ) : ((x ^ k : ℚ) : ZMod p) = (x : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, cast_mul' (pow_mem hx k) hx, ih, pow_succ]

theorem cast_sum' {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ n ∈ s, f n ∈ Zp p) :
    ((∑ n ∈ s, f n : ℚ) : ZMod p) = ∑ n ∈ s, (f n : ZMod p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      cast_add' (hf a (mem_insert_self a s)) (sum_mem fun n hn => hf n (mem_insert_of_mem hn)),
      ih (fun n hn => hf n (mem_insert_of_mem hn))]

theorem cast_natinv (n : ℕ) (h0 : 0 < n) (hn : n < p) :
    (((n : ℚ)⁻¹ : ℚ) : ZMod p) = ((n : ZMod p))⁻¹ := by
  rw [Rat.cast_inv_of_ne_zero, Rat.cast_natCast]
  rw [Rat.num_natCast, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

theorem inv_pow_cong_nat (n : ℕ) (h0 : 0 < n) (hn : n < p) {x y : ℚ} (hx : MC p x n)
    (hy : MC p y n) (k : ℕ) : x⁻¹ ^ k ∈ Zp p ∧ MC p (x⁻¹ ^ k) (y⁻¹ ^ k) := by
  have hN : ¬ (p : ℤ) ∣ (n : ℤ) := int_not_dvd _ (by omega) (by omega) (by omega) (by omega)
  exact inv_pow_cong (n : ℤ) hN (by simpa using hx) (by simpa using hy) k

theorem J_mem {m : ℕ} (ξ η : Idx m → ℚ) (hξ : InLamI m p ξ) (hη : InLamI m p η) :
    bil (Jr m) ξ η ∈ Zp p := by
  unfold bil
  refine sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (hξ.1 i) ?_) (hη.1 j)
  unfold Jr
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem ofNat_mem' (n : ℕ) : (n : ℚ) ∈ Zp p := natCast_mem _ n

omit hpf in
theorem sum_gam (A B J : ℚ) (S : ℕ → ℚ) :
    ∑ k ∈ Icc 1 6, (if k = 3 then A else if k = 5 then B else 0) * J * S k
      = A * J * S 3 + B * J * S 5 := by
  rw [sum_Icc16]
  simp

theorem harm_part (hp : 7 ≤ p) {m : ℕ} (α β : ℚ) (hα : α ∈ Zp p) (hβ : β ∈ Zp p)
    (hrel : Rel α β p) (ξ η : Idx m → ℚ) (hξ : InLamI m p ξ) (hη : InLamI m p η) :
    MC p (75 * β * ∑ u ∈ poles m, cc m α ξ η u 5
      - ∑ k ∈ Icc 1 6, (∑ u ∈ poles m, cc m α ξ η u k)
          * ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ) + p)⁻¹ ^ k) 0 := by
  have hJ := J_mem ξ η hξ hη
  have hmemI : ∀ n ∈ Ioc (p / 4) (p / 3), 0 < n ∧ n < p := by
    intro n hn
    rw [mem_Ioc] at hn
    omega
  have hS : ∀ k, MC p (∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ) + p)⁻¹ ^ k)
      (∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ))⁻¹ ^ k) := fun k =>
    MC.sum _ fun n hn => (inv_pow_cong_nat n (hmemI n hn).1 (hmemI n hn).2 (MC_add_p _)
      (MC.refl _) k).2
  have hS' : ∀ k, (∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ))⁻¹ ^ k) ∈ Zp p := fun k =>
    sum_mem fun n hn => pow_mem (natCast_inv_mem n (hmemI n hn).1 (hmemI n hn).2) k
  have hsum := sum_gam (-30 * α) 2 (bil (Jr m) ξ η)
    (fun k => ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ) + p)⁻¹ ^ k)
  have h5 : ∑ u ∈ poles m, cc m α ξ η u 5 = 2 * bil (Jr m) ξ η := by
    rw [cc_gam]; norm_num
  rw [h5]
  simp only [cc_gam]
  rw [hsum]
  set S3 := ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ) + p)⁻¹ ^ 3 with hS3
  set S5 := ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ) + p)⁻¹ ^ 5 with hS5
  set T3 := ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ))⁻¹ ^ 3 with hT3
  set T5 := ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ))⁻¹ ^ 5 with hT5
  set J := bil (Jr m) ξ η with hJdef
  have e : 75 * β * (2 * J) - (-30 * α * J * S3 + 2 * J * S5)
      = 2 * J * (75 * β + 15 * α * S3 - S5) := by ring
  rw [e]
  have h75 : (75 : ℚ) ∈ Zp p := by exact_mod_cast ofNat_mem' (p := p) 75
  have h15 : (15 : ℚ) ∈ Zp p := by exact_mod_cast ofNat_mem' (p := p) 15
  have h2J : 2 * J ∈ Zp p := mul_mem (by exact_mod_cast ofNat_mem' (p := p) 2) hJ
  have hY : MC p (75 * β + 15 * α * S3 - S5) (75 * β + 15 * α * T3 - T5) :=
    MC.sub (MC.add (MC.refl _) (MC.mul_left (mul_mem h15 hα) (hS 3))) (hS 5)
  have hYm : 75 * β + 15 * α * T3 - T5 ∈ Zp p :=
    sub_mem (add_mem (mul_mem h75 hβ) (mul_mem (mul_mem h15 hα) (hS' 3))) (hS' 5)
  have hcastT : ∀ k, ((∑ n ∈ Ioc (p / 4) (p / 3), ((n : ℚ))⁻¹ ^ k : ℚ) : ZMod p)
      = ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ZMod p))⁻¹ ^ k := by
    intro k
    rw [cast_sum' fun n hn => pow_mem (natCast_inv_mem n (hmemI n hn).1 (hmemI n hn).2) k]
    refine sum_congr rfl fun n hn => ?_
    rw [cast_pow' (natCast_inv_mem n (hmemI n hn).1 (hmemI n hn).2),
      cast_natinv n (hmemI n hn).1 (hmemI n hn).2]
  have hY0 : MC p (75 * β + 15 * α * T3 - T5) 0 := by
    apply MC_zero_of_cast hYm
    rw [cast_sub' (add_mem (mul_mem h75 hβ) (mul_mem (mul_mem h15 hα) (hS' 3))) (hS' 5),
      cast_add' (mul_mem h75 hβ) (mul_mem (mul_mem h15 hα) (hS' 3)),
      cast_mul' h75 hβ, cast_mul' (mul_mem h15 hα) (hS' 3), cast_mul' h15 hα,
      hcastT 3, hcastT 5, harm3 p hp, harm5 p hp]
    unfold Rel at hrel
    rw [hrel]
    push_cast
    ring
  have := MC.mul_left h2J (hY.trans hY0)
  rwa [mul_zero] at this

/-! ### Splitting the poles -/

omit hpf in
theorem sum_poles (m : ℕ) (F : ℤ → ℚ) :
    ∑ u ∈ poles m, F u = ∑ a ∈ Icc 1 m, (F a + F (-(a : ℤ))) := by
  induction m with
  | zero => simp [poles]
  | succ m ih =>
    have e : poles (m + 1)
        = insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (poles m)) := by
      ext u; simp only [mem_insert, mem_poles]; push_cast; omega
    have h1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (poles m) := by
      simp only [mem_insert, mem_poles]; push_cast; omega
    have h2 : (-((m + 1 : ℕ) : ℤ)) ∉ poles m := by
      simp only [mem_poles]; push_cast; omega
    rw [e, sum_insert h1, sum_insert h2, ih, sum_Icc_succ_top (by omega)]
    ring

omit hpf in
theorem sum_poles_split {m : ℕ} (hmp : m < p) (hodd : p % 2 = 1) (F : ℤ → ℚ) :
    ∑ u ∈ poles m, F u = ∑ a ∈ (Icc 1 m).filter (fun a => m + a < p), (F a + F (-(a : ℤ)))
      + ∑ a ∈ pairs m p, (F a + F (-(a : ℤ)) + (F ((p : ℤ) - a) + F ((a : ℤ) - p))) := by
  rw [sum_poles, ← sum_filter_add_sum_filter_not (Icc 1 m) (fun a => m + a < p)]
  congr 1
  rw [← sum_filter_add_sum_filter_not ((Icc 1 m).filter (fun a => ¬ m + a < p))
    (fun a => 2 * a < p), filter_filter, filter_filter, sum_add_distrib (s := pairs m p)]
  congr 1
  · apply sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [mem_filter, mem_Icc, pairs]
    omega
  · apply sum_nbij' (fun a => p - a) (fun a => p - a)
    · intro a ha
      simp only [mem_filter, mem_Icc, pairs] at ha ⊢
      omega
    · intro a ha
      simp only [mem_filter, mem_Icc, pairs] at ha ⊢
      omega
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha
      omega
    · intro a ha
      simp only [mem_filter, mem_Icc, pairs] at ha
      omega
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha
      have e : ((p - a : ℕ) : ℤ) = (p : ℤ) - a := by omega
      rw [e]
      congr 2 <;> ring

/-- The non-colliding sample contribution of `a`. -/
noncomputable def Qd (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (p d a : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * corrA p d k

/-- The contribution of the colliding pair `a`. -/
noncomputable def Xd (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (p d a : ℕ) : ℚ :=
  (if p / d < a then ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * corrA p d k else 0)
  + (if a ≤ p / d then ∑ k ∈ Icc 1 6, cc m α ξ η ((p : ℤ) - a) k * corrB p d k else 0)
  + ∑ k ∈ Icc 1 6, cc m α ξ η ((a : ℤ) - p) k * corrA p d k

omit hpf in
theorem corr_zero (d : ℕ) (u : ℤ) (k : ℕ) (h1 : ¬ u < -((p / d : ℕ) : ℤ))
    (h2 : ¬ (p : ℤ) - ((p / d : ℕ) : ℤ) ≤ u) : corr p d u k = 0 := by
  unfold corr; rw [ite_eq_right h1, ite_eq_right h2, add_zero]

omit hpf in
theorem corr_A (d : ℕ) (u : ℤ) (k : ℕ) (h1 : u < -((p / d : ℕ) : ℤ))
    (h2 : ¬ (p : ℤ) - ((p / d : ℕ) : ℤ) ≤ u) : corr p d u k = corrA p d k := by
  unfold corr; rw [ite_eq_left h1, ite_eq_right h2, add_zero]

omit hpf in
theorem corr_B (d : ℕ) (u : ℤ) (k : ℕ) (h1 : ¬ u < -((p / d : ℕ) : ℤ))
    (h2 : (p : ℤ) - ((p / d : ℕ) : ℤ) ≤ u) : corr p d u k = corrB p d k := by
  unfold corr; rw [ite_eq_right h1, ite_eq_left h2, zero_add]

theorem Cd_split (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (α : ℚ) (ξ η : Idx m → ℚ) (d : ℕ)
    (hd : d = 3 ∨ d = 4) :
    Cd m α ξ η p d = ∑ a ∈ Sset m p d, Qd m α ξ η p d a + ∑ a ∈ pairs m p, Xd m α ξ η p d a := by
  have hh1 : 2 * (p / d) < p ∧ 1 ≤ p / d := by rcases hd with rfl | rfl <;> omega
  unfold Cd
  rw [sum_poles_split hmp (p_mod hp).1]
  congr 1
  · have step : ∀ a ∈ (Icc 1 m).filter (fun a => m + a < p),
        ∑ k ∈ Icc 1 6, cc m α ξ η a k * corr p d a k
          + ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * corr p d (-(a : ℤ)) k
        = if p / d < a then Qd m α ξ η p d a else 0 := by
      intro a ha
      simp only [mem_filter, mem_Icc] at ha
      have hz : ∑ k ∈ Icc 1 6, cc m α ξ η a k * corr p d a k = 0 :=
        sum_eq_zero fun k _ => by rw [corr_zero d _ k (by omega) (by omega), mul_zero]
      rw [hz, zero_add]
      by_cases hc : p / d < a
      · rw [ite_eq_left hc]
        exact sum_congr rfl fun k _ => by rw [corr_A d _ k (by omega) (by omega)]
      · rw [ite_eq_right hc]
        exact sum_eq_zero fun k _ => by rw [corr_zero d _ k (by omega) (by omega), mul_zero]
    rw [sum_congr rfl step, ← sum_filter, filter_filter]
    apply sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Sset, mem_filter, mem_Icc]
    omega
  · refine sum_congr rfl fun a ha => ?_
    simp only [pairs, mem_filter, mem_Icc] at ha
    have hz : ∑ k ∈ Icc 1 6, cc m α ξ η a k * corr p d a k = 0 :=
      sum_eq_zero fun k _ => by rw [corr_zero d _ k (by omega) (by omega), mul_zero]
    have h1 : ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * corr p d (-(a : ℤ)) k
        = if p / d < a then ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * corrA p d k else 0 := by
      by_cases hc : p / d < a
      · rw [ite_eq_left hc]
        exact sum_congr rfl fun k _ => by rw [corr_A d _ k (by omega) (by omega)]
      · rw [ite_eq_right hc]
        exact sum_eq_zero fun k _ => by rw [corr_zero d _ k (by omega) (by omega), mul_zero]
    have h2 : ∑ k ∈ Icc 1 6, cc m α ξ η ((p : ℤ) - a) k * corr p d ((p : ℤ) - a) k
        = if a ≤ p / d then ∑ k ∈ Icc 1 6, cc m α ξ η ((p : ℤ) - a) k * corrB p d k else 0 := by
      by_cases hc : a ≤ p / d
      · rw [ite_eq_left hc]
        exact sum_congr rfl fun k _ => by rw [corr_B d _ k (by omega) (by omega)]
      · rw [ite_eq_right hc]
        exact sum_eq_zero fun k _ => by rw [corr_zero d _ k (by omega) (by omega), mul_zero]
    have h3 : ∑ k ∈ Icc 1 6, cc m α ξ η ((a : ℤ) - p) k * corr p d ((a : ℤ) - p) k
        = ∑ k ∈ Icc 1 6, cc m α ξ η ((a : ℤ) - p) k * corrA p d k :=
      sum_congr rfl fun k _ => by rw [corr_A d _ k (by omega) (by omega)]
    rw [hz, h1, h2, h3, Xd]
    ring

/-! ### Values of `R` -/

theorem MC.sub_zero' {x y : ℚ} (h : MC p x y) : MC p (x - y) 0 := by
  unfold MC at *
  rwa [sub_zero]

theorem Rf_eval {m : ℕ} (α : ℚ) (ξ η : Idx m → ℚ) (t : ℚ) (hpol : ∀ u ∈ poles m, t + (u : ℚ) ≠ 0) :
    Rf m α ξ η t = fE m ξ t * gH m α η t :=
  cc_eval m α ξ η t hpol

omit hpf in
theorem pol_ap {m : ℕ} (hmp : m < p) (a : ℕ) : ∀ u ∈ poles m, (a : ℚ) + p + (u : ℚ) ≠ 0 := by
  intro u hu
  rw [mem_poles] at hu
  have : ((a : ℤ) + p + u : ℤ) ≠ 0 := by omega
  exact_mod_cast this

omit hpf in
theorem pol_n {m : ℕ} (n : ℕ) (hn : m < n) : ∀ u ∈ poles m, (n : ℚ) + (u : ℚ) ≠ 0 := by
  intro u hu
  rw [mem_poles] at hu
  have : ((n : ℤ) + u : ℤ) ≠ 0 := by omega
  exact_mod_cast this

theorem pol_pd (hp : 7 ≤ p) {m : ℕ} (d : ℕ) (hd : d = 3 ∨ d = 4) (a : ℕ) :
    ∀ u ∈ poles m, (a : ℚ) - p / d + (u : ℚ) ≠ 0 := by
  intro u _ h
  have hd0 := (d_facts hd).1
  have h1 : (p : ℚ) = (d : ℚ) * ((a : ℚ) + u) := by
    field_simp at h
    linarith
  have h2 : ((p : ℤ) : ℚ) = (((d : ℤ) * ((a : ℤ) + u) : ℤ) : ℚ) := by push_cast; exact h1
  have h3 : (p : ℤ) = (d : ℤ) * ((a : ℤ) + u) := Int.cast_injective h2
  have h4 : (d : ℤ) ∣ (p : ℤ) := ⟨_, h3⟩
  exact not_dvd_small hp d (by rcases hd with rfl | rfl <;> norm_num)
    (by rcases hd with rfl | rfl <;> norm_num) (Int.natCast_dvd_natCast.1 h4)

theorem sample_cong (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p)
    (ξ η : Idx m → ℚ) (hξ : InLam m p ξ) (hη : InLamO m p η) (d : ℕ) (hd : d = 3 ∨ d = 4)
    (a : ℕ) (ha : a ∈ Sset m p d) :
    MC p (Qd m α ξ η p d a) (Rf m α ξ η ((a : ℚ) + p) - Rf m α ξ η ((a : ℚ) - p / d)) := by
  simp only [Sset, mem_filter, mem_Icc] at ha
  have hmem : (-(a : ℤ)) ∈ poles m := by rw [mem_poles]; omega
  unfold Rf
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  have e0 : ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * ((a : ℚ) + p + (((-(a : ℤ)) : ℤ) : ℚ))⁻¹ ^ k
      - ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * ((a : ℚ) - p / d + (((-(a : ℤ)) : ℤ) : ℚ))⁻¹ ^ k
      = Qd m α ξ η p d a := by
    unfold Qd
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e1 : (a : ℚ) + p + (((-(a : ℤ)) : ℤ) : ℚ) = p := by push_cast; ring
    have e2 : (a : ℚ) - p / d + (((-(a : ℤ)) : ℤ) : ℚ) = -((p : ℚ) / d) := by push_cast; ring
    rw [e1, e2]
    unfold corrA
    have : (-((p : ℚ) / d))⁻¹ = (-(d : ℚ)) * (p : ℚ)⁻¹ := by rw [inv_neg, inv_div]; ring
    rw [this, mul_pow, inv_pow]
    ring
  have hrest : MC p (∑ u ∈ (poles m).erase (-(a : ℤ)), ∑ k ∈ Icc 1 6,
        cc m α ξ η u k * ((a : ℚ) + p + u)⁻¹ ^ k)
      (∑ u ∈ (poles m).erase (-(a : ℤ)), ∑ k ∈ Icc 1 6,
        cc m α ξ η u k * ((a : ℚ) - p / d + u)⁻¹ ^ k) := by
    refine MC.sum _ fun u hu => MC.sum _ fun k _ => ?_
    have hu' := mem_of_mem_erase hu
    have hne := ne_of_mem_erase hu
    refine MC.mul_left (cc_mem hp hmp α hα ξ η hξ hη u hu' k) ?_
    rw [mem_poles] at hu'
    have hN : ¬ (p : ℤ) ∣ ((a : ℤ) + u) :=
      int_not_dvd _ (by omega) (by omega) (by omega) (by omega)
    refine (inv_pow_cong _ hN ?_ ?_ k).2
    · have e : (a : ℚ) + p + u = ((((a : ℤ) + u : ℤ)) : ℚ) + p := by push_cast; ring
      rw [e]
      exact MC_add_p _
    · have e : (a : ℚ) - p / d + u = ((((a : ℤ) + u : ℤ)) : ℚ) - p / d := by push_cast; ring
      rw [e]
      exact MC_sub_pd hp d hd _
  rw [← e0]
  have h := MC.add (MC.refl (∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k
      * ((a : ℚ) + p + (((-(a : ℤ)) : ℤ) : ℚ))⁻¹ ^ k
      - ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k
      * ((a : ℚ) - p / d + (((-(a : ℤ)) : ℤ) : ℚ))⁻¹ ^ k)) (MC.sub_zero' hrest).symm
  rw [add_zero] at h
  convert h using 1
  ring

theorem Nset_cong (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p)
    (ξ η : Idx m → ℚ) (hξ : InLam m p ξ) (hη : InLamO m p η) (n : ℕ) (hn : n ∈ Nset m p) :
    MC p (Rf m α ξ η ((n : ℚ) + p)) (Rf m α ξ η n) := by
  simp only [Nset, mem_filter, mem_Ioc] at hn
  unfold Rf
  refine MC.sum _ fun u hu => MC.sum _ fun k _ =>
    MC.mul_left (cc_mem hp hmp α hα ξ η hξ hη u hu k) ?_
  rw [mem_poles] at hu
  have hN : ¬ (p : ℤ) ∣ ((n : ℤ) + u) :=
    int_not_dvd _ (by omega) (by omega) (by omega) (by omega)
  refine (inv_pow_cong _ hN ?_ ?_ k).2
  · have e : (n : ℚ) + p + u = ((((n : ℤ) + u : ℤ)) : ℚ) + p := by push_cast; ring
    rw [e]
    exact MC_add_p _
  · have e : (n : ℚ) + u = ((((n : ℤ) + u : ℤ)) : ℚ) := by push_cast; ring
    rw [e]
    exact MC.refl _

theorem V1_cong (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p)
    (ξ η : Idx m → ℚ) (hξ : InLam m p ξ) (hη : InLamO m p η) (a : ℕ) (ha : a ∈ pairs m p) :
    MC p (∑ i, ∑ j, xv m p ξ a i * yv m p η a j * val1 i j) (Rf m α ξ η ((a : ℚ) + p)) := by
  rw [Rf_eval α ξ η _ (pol_ap hmp a)]
  exact MC.symm (val_at_ap hp hmp α hα ξ η hξ hη a ha)

/-! ### The colliding pairs -/

/-- `0` or `1`. -/
def bi (e : Bool) : ℚ := if e then 1 else 0

/-- The coefficient of `ρ0_k` in the pair contribution. -/
def a0 (e3 e4 : Bool) (k : ℕ) : ℚ :=
  bi e3 * (1 - (-(3 : ℚ)) ^ (k + 1)) - bi e4 * (1 - (-(4 : ℚ)) ^ (k + 1))

/-- The coefficient of `ρ1_k` in the pair contribution. -/
def a1 (e3 e4 : Bool) (k : ℕ) : ℚ :=
  (1 - bi e3) * (((3 : ℚ) / (3 - 1)) ^ (k + 1) - (1 / 2 : ℚ) ^ (k + 1))
    - (1 - bi e4) * (((4 : ℚ) / (4 - 1)) ^ (k + 1) - (1 / 2 : ℚ) ^ (k + 1))
    + (-1) ^ (k + 1 + 1) * ((1 - (-(3 : ℚ)) ^ (k + 1)) - (1 - (-(4 : ℚ)) ^ (k + 1)))

theorem Phi_eq (e3 e4 : Bool) (i j : Fin 6) :
    ∑ k : Fin 6, (a0 e3 e4 k * kap0 k i j + a1 e3 e4 k * kap1 k i j)
      = Phi e3 e4 i j - (bi e4 - bi e3) * val1 i j := by
  cases e3 <;> cases e4 <;>
    simp only [Phi, a0, a1, bi, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
      Bool.false_eq_true, ite_true, ite_false] <;> norm_num <;> ring

omit hpf in
theorem sum_Icc_fin6 (f : ℕ → ℚ) : ∑ k ∈ Icc 1 6, f k = ∑ k : Fin 6, f ((k : ℕ) + 1) := by
  rw [sum_Icc16, Fin.sum_univ_six]
  rfl

theorem bi_mem (e : Bool) : bi e ∈ Zp p := by
  cases e
  · simp [bi, zero_mem]
  · simp [bi, one_mem]

theorem inv2_mem (hp : 7 ≤ p) : (2 : ℚ)⁻¹ ∈ Zp p := by
  have := natCast_inv_mem (p := p) 2 (by norm_num) (by omega)
  simpa using this

theorem inv3_mem (hp : 7 ≤ p) : (3 : ℚ)⁻¹ ∈ Zp p := by
  have := natCast_inv_mem (p := p) 3 (by norm_num) (by omega)
  simpa using this

theorem ofNat_mem'' (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ) ∈ Zp p := by
  exact_mod_cast natCast_mem (Zp p) n

theorem a0_mem (e3 e4 : Bool) (k : ℕ) : a0 e3 e4 k ∈ Zp p := by
  unfold a0
  exact sub_mem (mul_mem (bi_mem e3) (sub_mem (one_mem _) (pow_mem (neg_mem (ofNat_mem'' 3)) _)))
    (mul_mem (bi_mem e4) (sub_mem (one_mem _) (pow_mem (neg_mem (ofNat_mem'' 4)) _)))

theorem a1_mem (hp : 7 ≤ p) (e3 e4 : Bool) (k : ℕ) : a1 e3 e4 k ∈ Zp p := by
  unfold a1
  rw [show (3 : ℚ) / (3 - 1) = 3 * 2⁻¹ by norm_num, show (4 : ℚ) / (4 - 1) = 4 * 3⁻¹ by norm_num,
    show (1 / 2 : ℚ) = 2⁻¹ by norm_num]
  have i2 := inv2_mem hp
  have i3 := inv3_mem hp
  exact add_mem (sub_mem
    (mul_mem (sub_mem (one_mem _) (bi_mem e3))
      (sub_mem (pow_mem (mul_mem (ofNat_mem'' 3) i2) _) (pow_mem i2 _)))
    (mul_mem (sub_mem (one_mem _) (bi_mem e4))
      (sub_mem (pow_mem (mul_mem (ofNat_mem'' 4) i3) _) (pow_mem i2 _))))
    (mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (sub_mem (sub_mem (one_mem _) (pow_mem (neg_mem (ofNat_mem'' 3)) _))
        (sub_mem (one_mem _) (pow_mem (neg_mem (ofNat_mem'' 4)) _))))

omit hpf in
theorem Xd_eq {m : ℕ} (α : ℚ) (ξ η : Idx m → ℚ) (d a : ℕ) :
    Xd m α ξ η p d a = ∑ k : Fin 6,
      (bi (decide (p / d < a)) * (cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (1 - (-(d : ℚ)) ^ ((k : ℕ) + 1))
        + (1 - bi (decide (p / d < a)))
          * (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (((d : ℚ) / (d - 1)) ^ ((k : ℕ) + 1) - (1 / 2 : ℚ) ^ ((k : ℕ) + 1))
        + (-1) ^ ((k : ℕ) + 1 + 1)
          * (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (1 - (-(d : ℚ)) ^ ((k : ℕ) + 1))) := by
  have hA : ∑ k ∈ Icc 1 6, cc m α ξ η (-(a : ℤ)) k * corrA p d k
      = ∑ k : Fin 6, (cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (1 - (-(d : ℚ)) ^ ((k : ℕ) + 1)) := by
    rw [sum_Icc_fin6]
    refine sum_congr rfl fun k _ => ?_
    unfold corrA
    ring
  have hB : ∑ k ∈ Icc 1 6, cc m α ξ η ((p : ℤ) - a) k * corrB p d k
      = ∑ k : Fin 6, (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (((d : ℚ) / (d - 1)) ^ ((k : ℕ) + 1) - (1 / 2 : ℚ) ^ ((k : ℕ) + 1)) := by
    rw [sum_Icc_fin6]
    refine sum_congr rfl fun k _ => ?_
    unfold corrB
    ring
  have hC : ∑ k ∈ Icc 1 6, cc m α ξ η ((a : ℤ) - p) k * corrA p d k
      = ∑ k : Fin 6, (-1) ^ ((k : ℕ) + 1 + 1)
          * (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (1 - (-(d : ℚ)) ^ ((k : ℕ) + 1)) := by
    rw [sum_Icc_fin6]
    refine sum_congr rfl fun k _ => ?_
    rw [show (a : ℤ) - p = -((p : ℤ) - a) by ring, cc_odd]
    unfold corrA
    ring
  unfold Xd
  rw [hA, hB, hC]
  have e1 : (if p / d < a then ∑ k : Fin 6,
      (cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (1 - (-(d : ℚ)) ^ ((k : ℕ) + 1)) else 0)
      = bi (decide (p / d < a)) * ∑ k : Fin 6,
      (cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (1 - (-(d : ℚ)) ^ ((k : ℕ) + 1)) := by
    by_cases hc : p / d < a <;> simp [hc, bi]
  have e2 : (if a ≤ p / d then ∑ k : Fin 6,
      (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (((d : ℚ) / (d - 1)) ^ ((k : ℕ) + 1) - (1 / 2 : ℚ) ^ ((k : ℕ) + 1)) else 0)
      = (1 - bi (decide (p / d < a))) * ∑ k : Fin 6,
      (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1))
          * (((d : ℚ) / (d - 1)) ^ ((k : ℕ) + 1) - (1 / 2 : ℚ) ^ ((k : ℕ) + 1)) := by
    by_cases hc : p / d < a
    · have hc' : ¬ a ≤ p / d := by omega
      simp [hc, hc', bi]
    · have hc' : a ≤ p / d := by omega
      simp [hc, hc', bi]
  rw [e1, e2, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

omit hpf in
theorem swap3 (f : Fin 6 → Fin 6 → Fin 6 → ℚ) :
    ∑ k, ∑ i, ∑ j, f k i j = ∑ i, ∑ j, ∑ k, f k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

omit hpf in
theorem bilin_swap (x y : Fin 6 → ℚ) (c0 c1 : Fin 6 → ℚ) (M0 M1 : Fin 6 → Matrix (Fin 6) (Fin 6) ℚ) :
    ∑ k, (c0 k * ∑ i, ∑ j, x i * y j * M0 k i j + c1 k * ∑ i, ∑ j, x i * y j * M1 k i j)
      = ∑ i, ∑ j, x i * y j * ∑ k, (c0 k * M0 k i j + c1 k * M1 k i j) := by
  calc _ = ∑ k, ∑ i, ∑ j, x i * y j * (c0 k * M0 k i j + c1 k * M1 k i j) := by
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [swap3]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [mul_sum]

theorem pair_cong (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p)
    (ξ η : Idx m → ℚ) (hξ : InLam m p ξ) (hη : InLamO m p η) (a : ℕ) (ha : a ∈ pairs m p) :
    MC p (Xd m α ξ η p 3 a - Xd m α ξ η p 4 a)
      (∑ i, ∑ j, xv m p ξ a i * yv m p η a j * Phi (decide (p / 3 < a)) (decide (p / 4 < a)) i j
        - (bi (decide (p / 4 < a)) - bi (decide (p / 3 < a)))
          * ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * val1 i j) := by
  set e3 := decide (p / 3 < a) with he3
  set e4 := decide (p / 4 < a) with he4
  set ρ0 : Fin 6 → ℚ := fun k => cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1)
    with hρ0
  set ρ1 : Fin 6 → ℚ := fun k => cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1)
    with hρ1
  have hX : Xd m α ξ η p 3 a - Xd m α ξ η p 4 a
      = ∑ k : Fin 6, (a0 e3 e4 k * ρ0 k + a1 e3 e4 k * ρ1 k) := by
    rw [Xd_eq, Xd_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [a0, a1, hρ0, hρ1]
    push_cast
    ring
  rw [hX]
  have hK : MC p (∑ k : Fin 6, (a0 e3 e4 k * ρ0 k + a1 e3 e4 k * ρ1 k))
      (∑ k : Fin 6, (a0 e3 e4 k * ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * kap0 k i j
        + a1 e3 e4 k * ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * kap1 k i j)) :=
    MC.sum _ fun k _ => MC.add (MC.mul_left (a0_mem e3 e4 k) (cc_at_a hp hmp α hα ξ η hξ hη a ha k))
      (MC.mul_left (a1_mem hp e3 e4 k) (cc_at_pa hp hmp α hα ξ η hξ hη a ha k))
  refine hK.trans (MC.of_eq ?_)
  rw [bilin_swap (fun i => xv m p ξ a i) (fun j => yv m p η a j) (fun k => a0 e3 e4 k)
    (fun k => a1 e3 e4 k) kap0 kap1]
  simp only [Phi_eq]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-! ### Collecting the terms -/

omit hpf in
theorem sum_ind (s : Finset ℕ) (hs : s ⊆ range p) (g : ℕ → ℚ) :
    ∑ n ∈ s, g n = ∑ n ∈ range p, if n ∈ s then g n else 0 := by
  rw [sum_ite_mem, inter_eq_right.2 hs]

omit hpf in
theorem fin_identity (hp : 7 ≤ p) {m : ℕ} (hmp : m < p) (f : ℕ → ℚ) :
    ∑ n ∈ Ioc (p / 4) (p / 3), f n + ∑ a ∈ Sset m p 3, f a - ∑ a ∈ Sset m p 4, f a
      - ∑ a ∈ pairs m p, (bi (decide (p / 4 < a)) - bi (decide (p / 3 < a))) * f a
      = ∑ n ∈ Nset m p, f n := by
  have s1 : Ioc (p / 4) (p / 3) ⊆ range p := by
    intro n hn; simp only [mem_Ioc, mem_range] at hn ⊢; omega
  have s2 : ∀ d, Sset m p d ⊆ range p := by
    intro d n hn; simp only [Sset, mem_filter, mem_Icc, mem_range] at hn ⊢; omega
  have s3 : pairs m p ⊆ range p := by
    intro n hn; simp only [pairs, mem_filter, mem_Icc, mem_range] at hn ⊢; omega
  have s4 : Nset m p ⊆ range p := by
    intro n hn; simp only [Nset, mem_filter, mem_Ioc, mem_range] at hn ⊢; omega
  rw [sum_ind _ s1, sum_ind _ (s2 3), sum_ind _ (s2 4), sum_ind _ s3, sum_ind _ s4,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  simp only [mem_range] at hn
  simp only [mem_Ioc, Sset, Nset, pairs, mem_filter, mem_Icc, bi, decide_eq_true_eq]
  split_ifs <;> first | ring1 | (exfalso; omega)

end MLLAux

open MLLAux in
theorem mll (m p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (hmp : m < p) (α β : ℚ) (hα : α ∈ Zp p)
    (hβ : β ∈ Zp p) (hrel : Rel α β p) (ξ η : Idx m → ℚ) (hξ : InLam m p ξ) (hη : InLamO m p η) :
    (bil (Mq m α β) ξ η - sampleSum m p α ξ η - pairSum m p ξ η) / p ∈ Zp p := by
  -- `M_m(ξ, η) = T_R(-1/3) - T_R(-1/4) + 75 β Γ_5`
  have hM0 : bil (Mq m α β) ξ η = Tz m α ξ η (-(1 / 3 : ℚ)) - Tz m α ξ η (-(1 / 4 : ℚ))
      + 75 * β * ∑ u ∈ poles m, cc m α ξ η u 5 := by
    rw [bil_Mq]
    congr 1
    unfold Tz
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hz3 := Tz_zd hp m α ξ η 3 (Or.inl rfl)
  have hz4 := Tz_zd hp m α ξ η 4 (Or.inr rfl)
  simp only [Nat.cast_ofNat] at hz3 hz4
  rw [hz3, hz4] at hM0
  -- passage from `z_d` to `h_d + p`
  have hT := MC.add (MC.sub (Tz_cong hp hmp α hα ξ η hξ hη 3 (Or.inl rfl))
    (Tz_cong hp hmp α hα ξ η hξ hη 4 (Or.inr rfl))) (MC.refl (75 * β * ∑ u ∈ poles m, cc m α ξ η u 5))
  rw [← hM0] at hT
  -- the shift identity and the harmonic sums
  have hH := harm_part hp α β hα hβ hrel ξ η hξ.1 hη.1
  have hsh := Tz_shift (p := p) m α ξ η
  set A := ∑ n ∈ Ioc (p / 4) (p / 3), Rf m α ξ η ((n : ℚ) + p) with hA
  have h1 : MC p (bil (Mq m α β) ξ η) (A + Cd m α ξ η p 3 - Cd m α ξ η p 4) := by
    refine hT.trans ?_
    have := MC.add (MC.refl (A + Cd m α ξ η p 3 - Cd m α ξ η p 4)) hH
    rw [add_zero] at this
    convert this using 1
    linear_combination hsh
  -- the sample terms and the pairs
  rw [Cd_split hp hmp α ξ η 3 (Or.inl rfl), Cd_split hp hmp α ξ η 4 (Or.inr rfl)] at h1
  have hS3 := MC.sum (Sset m p 3) (fun a ha => sample_cong hp hmp α hα ξ η hξ hη 3 (Or.inl rfl) a ha)
  have hS4 := MC.sum (Sset m p 4) (fun a ha => sample_cong hp hmp α hα ξ η hξ hη 4 (Or.inr rfl) a ha)
  have hP := MC.sum (pairs m p) (fun a ha => (pair_cong hp hmp α hα ξ η hξ hη a ha).trans
    (MC.sub (MC.refl _) (MC.mul_left (sub_mem (bi_mem _) (bi_mem _))
      (V1_cong hp hmp α hα ξ η hξ hη a ha))))
  have hN := MC.sum (Nset m p) (fun n hn => Nset_cong hp hmp α hα ξ η hξ hη n hn)
  have hfin := fin_identity hp hmp (fun n => Rf m α ξ η ((n : ℚ) + p))
  simp only at hfin
  simp only [Nat.cast_ofNat] at hS3 hS4
  rw [← hA] at hfin
  have h2 : MC p (bil (Mq m α β) ξ η)
      (A + ∑ a ∈ Sset m p 3, (Rf m α ξ η ((a : ℚ) + p) - Rf m α ξ η ((a : ℚ) - p / 3))
        - ∑ a ∈ Sset m p 4, (Rf m α ξ η ((a : ℚ) + p) - Rf m α ξ η ((a : ℚ) - p / 4))
        + ∑ a ∈ pairs m p, (∑ i, ∑ j, xv m p ξ a i * yv m p η a j
            * Phi (decide (p / 3 < a)) (decide (p / 4 < a)) i j
          - (bi (decide (p / 4 < a)) - bi (decide (p / 3 < a))) * Rf m α ξ η ((a : ℚ) + p))) := by
    refine h1.trans ?_
    have e : A + (∑ a ∈ Sset m p 3, Qd m α ξ η p 3 a + ∑ a ∈ pairs m p, Xd m α ξ η p 3 a)
        - (∑ a ∈ Sset m p 4, Qd m α ξ η p 4 a + ∑ a ∈ pairs m p, Xd m α ξ η p 4 a)
        = A + ∑ a ∈ Sset m p 3, Qd m α ξ η p 3 a - ∑ a ∈ Sset m p 4, Qd m α ξ η p 4 a
          + ∑ a ∈ pairs m p, (Xd m α ξ η p 3 a - Xd m α ξ η p 4 a) := by
      rw [sum_sub_distrib]
      ring
    rw [e]
    exact MC.add (MC.sub (MC.add (MC.refl A) hS3) hS4) hP
  have h3 : MC p (bil (Mq m α β) ξ η)
      (∑ n ∈ Nset m p, Rf m α ξ η n + ∑ a ∈ Sset m p 4, Rf m α ξ η ((a : ℚ) - p / 4)
        - ∑ a ∈ Sset m p 3, Rf m α ξ η ((a : ℚ) - p / 3) + pairSum m p ξ η) := by
    refine h2.trans ?_
    have e : A + ∑ a ∈ Sset m p 3, (Rf m α ξ η ((a : ℚ) + p) - Rf m α ξ η ((a : ℚ) - p / 3))
        - ∑ a ∈ Sset m p 4, (Rf m α ξ η ((a : ℚ) + p) - Rf m α ξ η ((a : ℚ) - p / 4))
        + ∑ a ∈ pairs m p, (∑ i, ∑ j, xv m p ξ a i * yv m p η a j
            * Phi (decide (p / 3 < a)) (decide (p / 4 < a)) i j
          - (bi (decide (p / 4 < a)) - bi (decide (p / 3 < a))) * Rf m α ξ η ((a : ℚ) + p))
        = ∑ n ∈ Nset m p, Rf m α ξ η ((n : ℚ) + p) + ∑ a ∈ Sset m p 4, Rf m α ξ η ((a : ℚ) - p / 4)
          - ∑ a ∈ Sset m p 3, Rf m α ξ η ((a : ℚ) - p / 3) + pairSum m p ξ η := by
      simp only [sum_sub_distrib]
      unfold pairSum
      linear_combination hfin
    rw [e]
    exact MC.add (MC.sub (MC.add hN (MC.refl _)) (MC.refl _)) (MC.refl _)
  have e3 : ∀ a ∈ Sset m p 3, fE m ξ ((a : ℚ) - (p : ℚ) / 3) * gH m α η ((a : ℚ) - (p : ℚ) / 3)
      = Rf m α ξ η ((a : ℚ) - (p : ℚ) / 3) := fun a _ => by
    have := pol_pd hp (m := m) 3 (Or.inl rfl) a
    simp only [Nat.cast_ofNat] at this
    exact (Rf_eval α ξ η _ this).symm
  have e4 : ∀ a ∈ Sset m p 4, fE m ξ ((a : ℚ) - (p : ℚ) / 4) * gH m α η ((a : ℚ) - (p : ℚ) / 4)
      = Rf m α ξ η ((a : ℚ) - (p : ℚ) / 4) := fun a _ => by
    have := pol_pd hp (m := m) 4 (Or.inr rfl) a
    simp only [Nat.cast_ofNat] at this
    exact (Rf_eval α ξ η _ this).symm
  have eN : ∀ n ∈ Nset m p, fE m ξ n * gH m α η n = Rf m α ξ η n := fun n hn => by
    simp only [Nset, mem_filter] at hn
    exact (Rf_eval α ξ η _ (pol_n n hn.2)).symm
  have hsamp : sampleSum m p α ξ η = ∑ a ∈ Sset m p 4, Rf m α ξ η ((a : ℚ) - p / 4)
      - ∑ a ∈ Sset m p 3, Rf m α ξ η ((a : ℚ) - p / 3) + ∑ n ∈ Nset m p, Rf m α ξ η n := by
    unfold sampleSum
    rw [sum_congr rfl e3, sum_congr rfl e4, sum_congr rfl eN]
  unfold MC at h3
  rw [hsamp]
  convert h3 using 2
  ring

end LinIndep
