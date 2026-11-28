/-
The two harmonic sums over `⌊p/4⌋ < n ≤ ⌊p/3⌋` modulo `p`, and the `p`-integrality of the Bernoulli
numbers that occur.
-/
import LinIndep.Defs
import NonWolstenholme.Sixth

open Finset

namespace LinIndep

open NonWolstenholme

namespace HarmonicAux

open Polynomial

/-- `2 · 3^d B_d(1/3) = (3 - 3^d) B_d` for even `d`. -/
theorem bernoulli_eval_third (d : ℕ) (hd : Even d) :
    2 * 3 ^ d * (Polynomial.bernoulli d).eval (1 / 3) = (3 - 3 ^ d) * _root_.bernoulli d := by
  have h3 := SixthAux.mul_formula_zero d 3 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
  norm_num at h3
  have hs := bernoulli_eval_one_sub d (1 / 3)
  rw [hd.neg_one_pow, one_mul] at hs
  norm_num at hs
  linear_combination h3 - 3 ^ d * hs

/-- `2^d 2^d B_d(1/4) = (2 - 2^d) B_d` for even `d`. -/
theorem bernoulli_eval_quarter (d : ℕ) (hd : Even d) :
    2 ^ d * 2 ^ d * (Polynomial.bernoulli d).eval (1 / 4) = (2 - 2 ^ d) * _root_.bernoulli d := by
  have h4 := SixthAux.mul_formula_zero d 4 (by norm_num)
  have h2 := SixthAux.mul_formula_zero d 2 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4 h2
  norm_num at h4 h2
  have hs := bernoulli_eval_one_sub d (1 / 4)
  rw [hd.neg_one_pow, one_mul] at hs
  norm_num at hs
  have h42 : (4 : ℚ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  rw [h42] at h4
  linear_combination (1 / 2 : ℚ) * h4 - (2 ^ d / 2 : ℚ) * h2 - (2 ^ d * 2 ^ d / 2 : ℚ) * hs

/-- Fermat: `a^{-k} = a^e` in `ZMod p` when `e + k = p - 1`. -/
theorem inv_pow_eq (p : ℕ) [Fact p.Prime] (k e : ℕ) (hk : 0 < k) (he : 0 < e)
    (hke : e + k = p - 1) (a : ZMod p) : a⁻¹ ^ k = a ^ e := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero, zero_pow hk.ne', zero_pow he.ne']
  · have h1 : a ^ e * a ^ k = 1 := by
      rw [← pow_add, hke]
      exact ZMod.pow_card_sub_one_eq_one ha
    rw [inv_pow, eq_comm]
    exact eq_inv_of_mul_eq_one_left h1

section Red

variable (p : ℕ) [hp : Fact p.Prime]

/-- If `d N ≡ 1` or `d N ≡ d - 1 (mod p)` and `s ≡ 1/d`, then a polynomial symmetric under
`x ↦ 1 - x` takes the same value at `N` and at `s` modulo `p`. -/
theorem red_eval_point (P : (SixthAux.Zq p)[X]) (hsym : ∀ x, P.eval (1 - x) = P.eval x) (d N : ℕ)
    (hd : (d : ZMod p) ≠ 0) (hN : d * N = p + 1 ∨ d * N + 1 = p + d) (s : SixthAux.Zq p)
    (hs : SixthAux.redq p s * d = 1) :
    SixthAux.redq p (P.eval (N : SixthAux.Zq p)) = SixthAux.redq p (P.eval s) := by
  have hred : ∀ x, SixthAux.redq p (P.eval x) = (P.map (SixthAux.redq p)).eval (SixthAux.redq p x) := by
    intro x
    rw [eval_map, eval₂_at_apply]
  rcases hN with h | h
  · have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h'
    have : (N : ZMod p) = SixthAux.redq p s := by
      apply mul_left_cancel₀ hd
      rw [h', mul_comm, hs]
    rw [hred, hred, map_natCast, this]
  · have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h'
    have : (N : ZMod p) = SixthAux.redq p (1 - s) := by
      apply mul_left_cancel₀ hd
      rw [map_sub, map_one, mul_sub, mul_one, mul_comm (d : ZMod p) (SixthAux.redq p s), hs]
      linear_combination h'
    rw [hred, map_natCast, this, ← hred, hsym]

/-- Faulhaber modulo `p` on `⌊p/4⌋ < j ≤ ⌊p/3⌋`, with the values at `1/3` and `1/4`. -/
theorem key (hp7 : 7 ≤ p) (e : ℕ) (he : e + 4 ≤ p) (hev : Even (e + 1)) :
    ∃ v3 v4 : ZMod p,
      2 * 3 ^ (e + 1) * v3 = (3 - 3 ^ (e + 1)) * ((_root_.bernoulli (e + 1) : ℚ) : ZMod p) ∧
      2 ^ (e + 1) * 2 ^ (e + 1) * v4 =
        (2 - 2 ^ (e + 1)) * ((_root_.bernoulli (e + 1) : ℚ) : ZMod p) ∧
      ((e + 1 : ℕ) : ZMod p) * ∑ j ∈ Ioc (p / 4) (p / 3), (j : ZMod p) ^ e = v3 - v4 := by
  have hpp := hp.out
  have hco := SixthAux.bernoulliPoly_coeffs p (e + 1) (by omega)
  set Pz := (Polynomial.bernoulli (e + 1)).toSubring (SixthAux.Zq p) hco with hPz
  have hcoe : ∀ x : SixthAux.Zq p,
      ((Pz.eval x : SixthAux.Zq p) : ℚ) = (Polynomial.bernoulli (e + 1)).eval (x : ℚ) := by
    intro x
    have := Polynomial.eval₂_at_apply (p := Pz) (SixthAux.Zq p).subtype x
    rw [← eval_map, map_toSubring] at this
    exact this.symm
  set b : SixthAux.Zq p := ⟨_root_.bernoulli (e + 1), SixthAux.bernoulli_mem_Zq p _ (by omega)⟩
    with hb
  have hbr : SixthAux.redq p b = ((_root_.bernoulli (e + 1) : ℚ) : ZMod p) := rfl
  have hsym : ∀ x : SixthAux.Zq p, Pz.eval (1 - x) = Pz.eval x := by
    intro x
    apply Subtype.ext
    rw [hcoe, hcoe]
    push_cast
    rw [bernoulli_eval_one_sub, hev.neg_one_pow, one_mul]
  -- residues of `p`
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 3) (by norm_num) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 4) (by norm_num) (by omega)
  -- the points `1/3` and `1/4`
  set s3 : SixthAux.Zq p :=
    ⟨((3 : ℕ) : ℚ)⁻¹, SixthAux.inv_mem_Zq p 3 (SixthAux.not_dvd_of_lt p (by norm_num) (by omega))⟩
    with hs3
  set s4 : SixthAux.Zq p :=
    ⟨((4 : ℕ) : ℚ)⁻¹, SixthAux.inv_mem_Zq p 4 (SixthAux.not_dvd_of_lt p (by norm_num) (by omega))⟩
    with hs4
  have hs3r : SixthAux.redq p s3 * ((3 : ℕ) : ZMod p) = 1 := by
    have : s3 * 3 = 1 := by
      apply Subtype.ext
      simp [hs3, SixthAux.coe_ofNat_Zq]
    have h := congrArg (SixthAux.redq p) this
    rw [map_mul, map_ofNat, map_one] at h
    simpa using h
  have hs4r : SixthAux.redq p s4 * ((4 : ℕ) : ZMod p) = 1 := by
    have : s4 * 4 = 1 := by
      apply Subtype.ext
      simp [hs4, SixthAux.coe_ofNat_Zq]
    have h := congrArg (SixthAux.redq p) this
    rw [map_mul, map_ofNat, map_one] at h
    simpa using h
  have hP3 := red_eval_point p Pz hsym 3 (p / 3 + 1) (by exact_mod_cast h3ne) (by omega) s3 hs3r
  have hP4 := red_eval_point p Pz hsym 4 (p / 4 + 1) (by exact_mod_cast h4ne) (by omega) s4 hs4r
  -- the values at `1/3` and `1/4`
  refine ⟨SixthAux.redq p (Pz.eval s3), SixthAux.redq p (Pz.eval s4), ?_, ?_, ?_⟩
  · have hZ : (2 * 3 ^ (e + 1) : SixthAux.Zq p) * Pz.eval s3 = (3 - 3 ^ (e + 1)) * b := by
      apply Subtype.ext
      push_cast
      simp only [SixthAux.coe_ofNat_Zq]
      rw [hcoe]
      have := bernoulli_eval_third (e + 1) hev
      simpa [hs3, hb] using this
    have := congrArg (SixthAux.redq p) hZ
    simp only [map_mul, map_pow, map_sub, map_ofNat] at this
    rw [this, hbr]
  · have hZ : (2 ^ (e + 1) * 2 ^ (e + 1) : SixthAux.Zq p) * Pz.eval s4 = (2 - 2 ^ (e + 1)) * b := by
      apply Subtype.ext
      push_cast
      simp only [SixthAux.coe_ofNat_Zq]
      rw [hcoe]
      have := bernoulli_eval_quarter (e + 1) hev
      simpa [hs4, hb] using this
    have := congrArg (SixthAux.redq p) hZ
    simp only [map_mul, map_pow, map_sub, map_ofNat] at this
    rw [this, hbr]
  · -- Faulhaber
    have hF : ∀ N : ℕ, ((e + 1 : ℕ) : ZMod p) * ∑ j ∈ range N, (j : ZMod p) ^ e =
        SixthAux.redq p (Pz.eval (N : SixthAux.Zq p)) - SixthAux.redq p b := by
      intro N
      have hsumQ := sum_range_pow_eq_bernoulli_sub N e
      have hZ : ((e + 1 : ℕ) : SixthAux.Zq p) * ∑ k ∈ range N, (k : SixthAux.Zq p) ^ e =
          Pz.eval (N : SixthAux.Zq p) - b := by
        apply Subtype.ext
        push_cast
        rw [hcoe]
        simpa [hb] using hsumQ
      have hZ' := congrArg (SixthAux.redq p) hZ
      simp only [map_mul, map_sum, map_pow, map_natCast, map_sub] at hZ'
      exact hZ'
    have hI : ∑ j ∈ Ioc (p / 4) (p / 3), (j : ZMod p) ^ e =
        ∑ j ∈ range (p / 3 + 1), (j : ZMod p) ^ e - ∑ j ∈ range (p / 4 + 1), (j : ZMod p) ^ e := by
      rw [← Finset.sum_Ico_eq_sub _ (by omega), Finset.Ico_add_one_add_one_eq_Ioc]
    rw [hI, mul_sub, hF, hF, hP3, hP4]
    ring

end Red

end HarmonicAux

/-- `∑_{h_4 < n ≤ h_3} n^{-3} ≡ 5 B_{p-3} (mod p)`. -/
theorem harm3 (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ZMod p))⁻¹ ^ 3 = 5 * ((bernoulli (p - 3) : ℚ) : ZMod p) := by
  have hpp := (Fact.out : p.Prime)
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have hev : Even (p - 4 + 1) := ⟨(p - 3) / 2, by omega⟩
  obtain ⟨v3, v4, h1, h2, h3⟩ := HarmonicAux.key p hp (p - 4) (by omega) hev
  rw [show p - 4 + 1 = p - 3 by omega] at h1 h2 h3
  set β := ((bernoulli (p - 3) : ℚ) : ZMod p)
  have hS : ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ZMod p))⁻¹ ^ 3 =
      ∑ n ∈ Ioc (p / 4) (p / 3), (n : ZMod p) ^ (p - 4) :=
    Finset.sum_congr rfl fun n _ =>
      HarmonicAux.inv_pow_eq p 3 (p - 4) (by norm_num) (by omega) (by omega) _
  rw [hS]
  set S := ∑ n ∈ Ioc (p / 4) (p / 3), (n : ZMod p) ^ (p - 4)
  have hn : ((p - 3 : ℕ) : ZMod p) = -3 := by
    have : ((p - 3 + 3 : ℕ) : ZMod p) = 0 := by
      rw [show p - 3 + 3 = p by omega, ZMod.natCast_self]
    push_cast at this
    linear_combination this
  rw [hn] at h3
  have h3ne : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 3) (by norm_num) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 2) (by norm_num) (by omega)
  have ht : (3 : ZMod p) ^ (p - 3) * 9 = 1 := by
    rw [show (9 : ZMod p) = 3 ^ 2 by norm_num, ← pow_add, show p - 3 + 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h3ne
  have hu : (2 : ZMod p) ^ (p - 3) * 4 = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_add, show p - 3 + 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have hv3 : 2 * v3 = 26 * β := by
    linear_combination 9 * h1 - (2 * v3 + β) * ht
  have hv4 : v4 = 28 * β := by
    linear_combination 16 * h2 - ((4 * (2 : ZMod p) ^ (p - 3) + 1) * v4 + 4 * β) * hu
  have h6 : (6 : ZMod p) * S = 6 * (5 * β) := by
    linear_combination -2 * h3 - hv3 + 2 * hv4
  have h6ne : (6 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 6) (by norm_num) (by omega)
  exact mul_left_cancel₀ h6ne h6

/-- `∑_{h_4 < n ≤ h_3} n^{-5} ≡ 75 B_{p-5} (mod p)`. -/
theorem harm5 (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ZMod p))⁻¹ ^ 5 = 75 * ((bernoulli (p - 5) : ℚ) : ZMod p) := by
  have hpp := (Fact.out : p.Prime)
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have hev : Even (p - 6 + 1) := ⟨(p - 5) / 2, by omega⟩
  obtain ⟨v3, v4, h1, h2, h3⟩ := HarmonicAux.key p hp (p - 6) (by omega) hev
  rw [show p - 6 + 1 = p - 5 by omega] at h1 h2 h3
  set β := ((bernoulli (p - 5) : ℚ) : ZMod p)
  have hS : ∑ n ∈ Ioc (p / 4) (p / 3), ((n : ZMod p))⁻¹ ^ 5 =
      ∑ n ∈ Ioc (p / 4) (p / 3), (n : ZMod p) ^ (p - 6) :=
    Finset.sum_congr rfl fun n _ =>
      HarmonicAux.inv_pow_eq p 5 (p - 6) (by norm_num) (by omega) (by omega) _
  rw [hS]
  set S := ∑ n ∈ Ioc (p / 4) (p / 3), (n : ZMod p) ^ (p - 6)
  have hn : ((p - 5 : ℕ) : ZMod p) = -5 := by
    have : ((p - 5 + 5 : ℕ) : ZMod p) = 0 := by
      rw [show p - 5 + 5 = p by omega, ZMod.natCast_self]
    push_cast at this
    linear_combination this
  rw [hn] at h3
  have h3ne : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 3) (by norm_num) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 2) (by norm_num) (by omega)
  have h5ne : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 5) (by norm_num) (by omega)
  have ht : (3 : ZMod p) ^ (p - 5) * 81 = 1 := by
    rw [show (81 : ZMod p) = 3 ^ 4 by norm_num, ← pow_add, show p - 5 + 4 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h3ne
  have hu : (2 : ZMod p) ^ (p - 5) * 16 = 1 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num, ← pow_add, show p - 5 + 4 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have hv3 : 2 * v3 = 242 * β := by
    linear_combination 81 * h1 - (2 * v3 + β) * ht
  have hv4 : v4 = 496 * β := by
    linear_combination 256 * h2 - ((16 * (2 : ZMod p) ^ (p - 5) + 1) * v4 + 16 * β) * hu
  have h10 : (2 * 5 : ZMod p) * S = (2 * 5) * (75 * β) := by
    linear_combination -2 * h3 - hv3 + 2 * hv4
  exact mul_left_cancel₀ (mul_ne_zero h2ne h5ne) h10

/-- The Bernoulli numbers `B_j` with `j + 3 ≤ p` are `p`-integral. -/
theorem bernoulli_mem_Zp (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (j : ℕ) (hj : j + 3 ≤ p) :
    bernoulli j ∈ Zp p :=
  (mem_Zp p).2 (SixthAux.bernoulli_mem_Zq p j hj)

end LinIndep
