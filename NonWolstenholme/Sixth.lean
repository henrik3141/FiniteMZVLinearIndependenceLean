/-
`H^{(3)}_{⌊p/6⌋} ≡ -30 B_{p-3} (mod p)`. Only the consequence for Wolstenholme primes is needed.
-/
import NonWolstenholme.Basic

open Finset

namespace NonWolstenholme

namespace SixthAux

open Polynomial

/-- `k^n ∑_{j<k} B_n(X + j/k) - k B_n(kX)`, which vanishes by the multiplication formula. -/
noncomputable def mulQ (k n : ℕ) : ℚ[X] :=
  C ((k : ℚ) ^ n) * ∑ j ∈ range k, (Polynomial.bernoulli n).comp (X + C ((j : ℚ) / k)) -
    C (k : ℚ) * (Polynomial.bernoulli n).comp (C (k : ℚ) * X)

theorem mulQ_periodic (k n : ℕ) (hk : 0 < k) (x : ℚ) :
    (mulQ k n).eval (x + 1 / k) = (mulQ k n).eval x := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  set f : ℕ → ℚ := fun j => (Polynomial.bernoulli n).eval (x + j / k) with hf
  have hshift : ∑ j ∈ range k, (Polynomial.bernoulli n).eval (x + 1 / k + j / k) =
      ∑ j ∈ range k, f j + f k - f 0 := by
    have h1 := Finset.sum_range_succ' f k
    have h2 := Finset.sum_range_succ f k
    have h3 : ∑ j ∈ range k, (Polynomial.bernoulli n).eval (x + 1 / k + j / k) =
        ∑ j ∈ range k, f (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hf]
      congr 1
      push_cast
      ring
    rw [h3]
    linarith
  have hfk : f k = (Polynomial.bernoulli n).eval x + n * x ^ (n - 1) := by
    simp only [hf]
    rw [div_self hk', add_comm, bernoulli_eval_one_add]
  have hf0 : f 0 = (Polynomial.bernoulli n).eval x := by simp [hf]
  have hkx : (k : ℚ) * (x + 1 / k) = 1 + k * x := by field_simp; ring
  simp only [mulQ, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X]
  rw [hshift, hfk, hf0, hkx, bernoulli_eval_one_add]
  simp only [hf]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

theorem derivative_eq_zero_of_periodic (Q : ℚ[X]) (a : ℚ) (ha : a ≠ 0)
    (h : ∀ x, Q.eval (x + a) = Q.eval x) : derivative Q = 0 := by
  have hR : Q - C (Q.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hm : ∀ m : ℕ, Q.eval (m * a) = Q.eval 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℚ) * a = m * a + a by push_cast; ring, h, ih]
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ) * a) ?_ ?_
    · intro m m' hmm
      simp only at hmm
      exact_mod_cast mul_right_cancel₀ ha hmm
    · intro m
      simp [hm]
  have : Q = C (Q.eval 0) := sub_eq_zero.mp hR
  rw [this, derivative_C]

theorem eval_derivative_mulQ (k m : ℕ) (x : ℚ) :
    (derivative (mulQ k (m + 1))).eval x = ((m + 1) * k) * (mulQ k m).eval x := by
  simp only [mulQ, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_sum, derivative_comp, derivative_add, derivative_X, derivative_bernoulli_add_one,
    eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X, eval_one,
    eval_natCast, mul_comp, natCast_comp, add_comp, one_comp, eval_zero]
  rw [mul_sub]
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem mulQ_eval_eq_zero (k n : ℕ) (hk : 0 < k) (x : ℚ) : (mulQ k n).eval x = 0 := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd := derivative_eq_zero_of_periodic (mulQ k (n + 1)) (1 / k) (by simpa using hk')
    (mulQ_periodic k (n + 1) hk)
  have h := eval_derivative_mulQ k n x
  rw [hd, eval_zero] at h
  have hne : ((n : ℚ) + 1) * k ≠ 0 := mul_ne_zero (by positivity) hk'
  exact (mul_eq_zero.mp h.symm).resolve_left hne

theorem mul_formula_zero (d k : ℕ) (hk : 0 < k) :
    (k : ℚ) ^ d * ∑ j ∈ range k, (Polynomial.bernoulli d).eval ((j : ℚ) / k) =
      k * _root_.bernoulli d := by
  have h := mulQ_eval_eq_zero k d hk 0
  simp only [mulQ, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X,
    zero_add, mul_zero, bernoulli_eval_zero] at h
  linarith

theorem bernoulli_eval_sixth (d : ℕ) (hd : Even d) :
    2 * 6 ^ d * (Polynomial.bernoulli d).eval (1 / 6) =
      _root_.bernoulli d * (6 - 3 * 2 ^ d - 2 * 3 ^ d + 6 ^ d) := by
  have h6 := mul_formula_zero d 6 (by norm_num)
  have h3 := mul_formula_zero d 3 (by norm_num)
  have h2 := mul_formula_zero d 2 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h6 h3 h2
  norm_num at h6 h3 h2
  have hs := bernoulli_eval_one_sub d (1 / 6)
  rw [hd.neg_one_pow, one_mul] at hs
  norm_num at hs
  have h623 : (6 : ℚ) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
  rw [h623] at h6 ⊢
  linear_combination h6 - 2 ^ d * h3 - 3 ^ d * h2 - 2 ^ d * 3 ^ d * hs

section Red

variable (p : ℕ) [hp : Fact p.Prime]

/-- The rationals whose denominator is prime to `p`. -/
def Zq : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.one_lt.ne'
  add_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.one_lt.ne'
  neg_mem' {a} ha := by simpa using ha

theorem den_ne_zero_of_mem {q : ℚ} (h : q ∈ Zq p) : ((q.den : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact h

/-- Reduction modulo `p`. -/
noncomputable def redq : Zq p →+* ZMod p where
  toFun q := ((q : ℚ) : ZMod p)
  map_one' := by simp
  map_mul' a b := Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)
  map_zero' := by simp
  map_add' a b := Rat.cast_add_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)

theorem coe_ofNat_Zq (n : ℕ) [n.AtLeastTwo] :
    (((no_index (OfNat.ofNat n)) : Zq p) : ℚ) = OfNat.ofNat n :=
  map_ofNat (Zq p).subtype n

theorem redq_apply (q : Zq p) : redq p q = ((q : ℚ) : ZMod p) := rfl

theorem inv_mem_Zq (n : ℕ) (hn : ¬ p ∣ n) : (n : ℚ)⁻¹ ∈ Zq p := by
  show ¬ p ∣ ((n : ℚ)⁻¹).den
  rw [Rat.inv_natCast_den]
  split_ifs
  · exact hp.out.not_dvd_one
  · exact hn

omit hp in
theorem not_dvd_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < p) : ¬ p ∣ n :=
  Nat.not_dvd_of_pos_of_lt h0 hn

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact not_dvd_of_lt p h0 hn

theorem bernoulli_mem_Zq (j : ℕ) (hj : j + 3 ≤ p) : _root_.bernoulli j ∈ Zq p := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | hodd
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [show k + k = 2 * k by ring]
    have hB : _root_.bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ range (2 * k + 2) with
        q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by
      rw [hz]; ring
    rw [hB]
    refine sub_mem (intCast_mem _ z) (sum_mem fun q hq => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [one_div]
    exact inv_mem_Zq p q (not_dvd_of_lt p hq.2.1.pos (by omega))
  · rcases Nat.lt_or_ge 1 j with h1 | h1
    · rw [bernoulli_eq_zero_of_odd hodd h1]
      exact zero_mem _
    · have : j = 1 := by obtain ⟨m, rfl⟩ := hodd; omega
      subst this
      rw [_root_.bernoulli_one, neg_div, one_div]
      refine neg_mem ?_
      exact_mod_cast inv_mem_Zq p 2 (not_dvd_of_lt p (by norm_num) (by omega))

theorem bernoulliPoly_coeffs (d : ℕ) (hd : d + 3 ≤ p) :
    ((Polynomial.bernoulli d).coeffs : Set ℚ) ⊆ Zq p := by
  intro c hc
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
  rw [coeff_bernoulli]
  split_ifs
  · exact mul_mem (bernoulli_mem_Zq p _ (by omega)) (natCast_mem _ _)
  · exact zero_mem _

end Red

end SixthAux

/-- At a Wolstenholme prime `p ≥ 7` the sum `∑_{n ≤ ⌊p/6⌋} n^{-3}` vanishes modulo `p`. -/
theorem sixth_vanish (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (hW : IsW p) :
    (Hs 3 (p / 6) : ZMod p) = 0 := by
  open SixthAux Polynomial in
  have hpp := (Fact.out : p.Prime)
  set e := p - 4 with he
  have hde : p - 3 = e + 1 := by omega
  set q := p / 6 with hq
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hev : Even (e + 1) := ⟨(p - 3) / 2, by omega⟩
  -- the integral polynomial
  have hco := bernoulliPoly_coeffs p (e + 1) (by omega)
  set Pz := (Polynomial.bernoulli (e + 1)).toSubring (Zq p) hco with hPz
  have hcoe : ∀ x : Zq p, ((Pz.eval x : Zq p) : ℚ) = (Polynomial.bernoulli (e + 1)).eval (x : ℚ) := by
    intro x
    have := Polynomial.eval₂_at_apply (p := Pz) (Zq p).subtype x
    rw [← eval_map, map_toSubring] at this
    exact this.symm
  have hred : ∀ x : Zq p, redq p (Pz.eval x) = (Pz.map (redq p)).eval (redq p x) := by
    intro x
    rw [eval_map, eval₂_at_apply]
  -- the Bernoulli number
  set b : Zq p := ⟨_root_.bernoulli (e + 1), bernoulli_mem_Zq p _ (by omega)⟩ with hb
  have hb0 : redq p b = 0 := by
    rw [redq_apply, Rat.cast_def]
    have : (((_root_.bernoulli (e + 1)).num : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [← hde]
      exact hW
    simp [hb, this]
  -- the point 1/6
  have h6p : ¬ p ∣ 6 := not_dvd_of_lt p (by norm_num) (by omega)
  set s : Zq p := ⟨((6 : ℕ) : ℚ)⁻¹, inv_mem_Zq p 6 h6p⟩ with hs
  have h6ne : (6 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt p (n := 6) (by norm_num) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt p (n := 2) (by norm_num) (by omega)
  have hs6 : redq p s * 6 = 1 := by
    have : s * 6 = 1 := by
      apply Subtype.ext
      simp [hs, coe_ofNat_Zq]
    have h := congrArg (redq p) this
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hPs : redq p (Pz.eval s) = 0 := by
    have hZ : (2 * 6 ^ (e + 1) : Zq p) * Pz.eval s =
        b * (6 - 3 * 2 ^ (e + 1) - 2 * 3 ^ (e + 1) + 6 ^ (e + 1)) := by
      apply Subtype.ext
      push_cast
      simp only [coe_ofNat_Zq]
      rw [hcoe]
      have := bernoulli_eval_sixth (e + 1) hev
      simpa [hs, hb] using this
    have := congrArg (redq p) hZ
    simp only [map_mul, map_pow, hb0, zero_mul] at this
    rw [map_ofNat, map_ofNat] at this
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2ne (pow_ne_zero _ h6ne))
  have hP1s : redq p (Pz.eval (1 - s)) = 0 := by
    have : Pz.eval (1 - s) = Pz.eval s := by
      apply Subtype.ext
      rw [hcoe, hcoe]
      push_cast
      rw [bernoulli_eval_one_sub, hev.neg_one_pow, one_mul]
    rw [this, hPs]
  have hPN : redq p (Pz.eval ((q + 1 : ℕ) : Zq p)) = 0 := by
    have h6N : ((q + 1 : ℕ) : ZMod p) * 6 = if p % 6 = 5 then 1 else 5 := by
      rcases hmod with h | h
      · have : (q + 1) * 6 = p + 5 := by omega
        have h' := congrArg (fun n : ℕ => (n : ZMod p)) this
        simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at h'
        rw [ite_eq_right (by omega)]
        exact_mod_cast h'
      · have : (q + 1) * 6 = p + 1 := by omega
        have h' := congrArg (fun n : ℕ => (n : ZMod p)) this
        simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at h'
        rw [ite_eq_left h]
        exact_mod_cast h'
    rw [hred, map_natCast]
    rcases hmod with h | h
    · rw [ite_eq_right (by omega)] at h6N
      have : ((q + 1 : ℕ) : ZMod p) = redq p (1 - s) := by
        apply mul_right_cancel₀ h6ne
        rw [h6N, map_sub, map_one, sub_mul, hs6]
        norm_num
      rw [this, ← hred, hP1s]
    · rw [ite_eq_left h] at h6N
      have : ((q + 1 : ℕ) : ZMod p) = redq p s := by
        apply mul_right_cancel₀ h6ne
        rw [h6N, hs6]
      rw [this, ← hred, hPs]
  -- the power sum
  have hsumQ := sum_range_pow_eq_bernoulli_sub (q + 1) e
  have hZ : ((e + 1 : ℕ) : Zq p) * ∑ k ∈ range (q + 1), (k : Zq p) ^ e =
      Pz.eval ((q + 1 : ℕ) : Zq p) - b := by
    apply Subtype.ext
    push_cast
    rw [hcoe]
    simpa [hb] using hsumQ
  have hZ' := congrArg (redq p) hZ
  simp only [map_mul, map_sum, map_pow, map_natCast, map_sub, hPN, hb0, sub_zero] at hZ'
  have hsum : ∑ k ∈ range (q + 1), (k : ZMod p) ^ e = 0 :=
    (mul_eq_zero.mp hZ').resolve_left (natCast_ne_zero_of_lt p (by omega) (by omega))
  -- Fermat
  have hferm : ∀ a : ZMod p, Ring.inverse a ^ 3 = a ^ e := by
    intro a
    rw [Ring.inverse_eq_inv']
    rcases eq_or_ne a 0 with rfl | ha
    · rw [inv_zero, zero_pow (by norm_num), zero_pow (by omega)]
    · have h1 : a ^ e * a ^ 3 = 1 := by
        rw [← pow_add, show e + 3 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one ha
      rw [inv_pow, eq_comm]
      exact eq_inv_of_mul_eq_one_left h1
  rw [← hsum]
  unfold Hs
  simp only [hferm]
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · have : n = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'
      omega
    subst this
    simp [zero_pow (show e ≠ 0 by omega)]

end NonWolstenholme
