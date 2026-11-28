/-
`Z_A(3)` is not rational: for every `c ∈ ℚ` there are infinitely many primes `p` with
`B_{p-3} ≢ c (mod p)`. This uses the formalization of the first assertion of
*There are infinitely many non-Wolstenholme and non-Wieferich primes*.

The proof is the one of `NonWolstenholme.infinite_nonWolstenholme`, applied to the matrix
`den(c) K_m - 60 num(c) J`: modulo every prime `p > 6m+1` with `B_{p-3} ≡ c` it reduces to
`den(c)` times the signed interval sum, because `H^{(3)}_{⌊p/6⌋} ≡ -30 B_{p-3} (mod p)`.
-/
import NonWolstenholme.Main
import LinIndep.Defs

open Finset

namespace LinIndep

namespace WeightThreeAux

open NonWolstenholme

/-! ### The harmonic sum `H^{(3)}_{⌊p/6⌋}` modulo `p` -/

/-- `H^{(3)}_{⌊p/6⌋} ≡ -30 B_{p-3} (mod p)` for primes `p ≥ 7`. -/
theorem sixth_cong (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) :
    (Hs 3 (p / 6) : ZMod p) = -30 * ((bernoulli (p - 3) : ℚ) : ZMod p) := by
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
  have hco := SixthAux.bernoulliPoly_coeffs p (e + 1) (by omega)
  set Pz := (Polynomial.bernoulli (e + 1)).toSubring (SixthAux.Zq p) hco with hPz
  have hcoe : ∀ x : SixthAux.Zq p, ((Pz.eval x : SixthAux.Zq p) : ℚ) =
      (Polynomial.bernoulli (e + 1)).eval (x : ℚ) := by
    intro x
    have := Polynomial.eval₂_at_apply (p := Pz) (SixthAux.Zq p).subtype x
    rw [← Polynomial.eval_map, Polynomial.map_toSubring] at this
    exact this.symm
  have hred : ∀ x : SixthAux.Zq p, SixthAux.redq p (Pz.eval x) =
      (Pz.map (SixthAux.redq p)).eval (SixthAux.redq p x) := by
    intro x
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  -- the Bernoulli number
  set b : SixthAux.Zq p := ⟨_root_.bernoulli (e + 1), SixthAux.bernoulli_mem_Zq p _ (by omega)⟩
    with hb
  have hbB : SixthAux.redq p b = ((bernoulli (p - 3) : ℚ) : ZMod p) := by
    rw [SixthAux.redq_apply, hde]
  -- Fermat
  have hferm2 : ∀ a : ZMod p, a ≠ 0 → a ^ (e + 1) * a ^ 2 = 1 := by
    intro a ha
    rw [← pow_add, show e + 1 + 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  -- the point 1/6
  have h6p : ¬ p ∣ 6 := SixthAux.not_dvd_of_lt p (by norm_num) (by omega)
  set s : SixthAux.Zq p := ⟨((6 : ℕ) : ℚ)⁻¹, SixthAux.inv_mem_Zq p 6 h6p⟩ with hs
  have h6ne : (6 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 6) (by norm_num) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 2) (by norm_num) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast SixthAux.natCast_ne_zero_of_lt p (n := 3) (by norm_num) (by omega)
  have hs6 : SixthAux.redq p s * 6 = 1 := by
    have : s * 6 = 1 := by
      apply Subtype.ext
      simp [hs, SixthAux.coe_ofNat_Zq]
    have h := congrArg (SixthAux.redq p) this
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hPs : SixthAux.redq p (Pz.eval s) = 91 * SixthAux.redq p b := by
    have hZ : (2 * 6 ^ (e + 1) : SixthAux.Zq p) * Pz.eval s =
        b * (6 - 3 * 2 ^ (e + 1) - 2 * 3 ^ (e + 1) + 6 ^ (e + 1)) := by
      apply Subtype.ext
      push_cast
      simp only [SixthAux.coe_ofNat_Zq]
      rw [hcoe]
      have := SixthAux.bernoulli_eval_sixth (e + 1) hev
      simpa [hs, hb] using this
    have := congrArg (SixthAux.redq p) hZ
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat] at this
    have f6 := hferm2 6 h6ne
    have f2 := hferm2 2 h2ne
    have f3 := hferm2 3 h3ne
    apply mul_left_cancel₀ h2ne
    linear_combination 36 * this + (SixthAux.redq p b - 2 * SixthAux.redq p (Pz.eval s)) * f6
      - 27 * SixthAux.redq p b * f2 - 8 * SixthAux.redq p b * f3
  have hP1s : SixthAux.redq p (Pz.eval (1 - s)) = 91 * SixthAux.redq p b := by
    have : Pz.eval (1 - s) = Pz.eval s := by
      apply Subtype.ext
      rw [hcoe, hcoe]
      push_cast
      rw [Polynomial.bernoulli_eval_one_sub, hev.neg_one_pow, one_mul]
    rw [this, hPs]
  have hPN : SixthAux.redq p (Pz.eval ((q + 1 : ℕ) : SixthAux.Zq p)) =
      91 * SixthAux.redq p b := by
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
      have : ((q + 1 : ℕ) : ZMod p) = SixthAux.redq p (1 - s) := by
        apply mul_right_cancel₀ h6ne
        rw [h6N, map_sub, map_one, sub_mul, hs6]
        norm_num
      rw [this, ← hred, hP1s]
    · rw [ite_eq_left h] at h6N
      have : ((q + 1 : ℕ) : ZMod p) = SixthAux.redq p s := by
        apply mul_right_cancel₀ h6ne
        rw [h6N, hs6]
      rw [this, ← hred, hPs]
  -- the power sum
  have hsumQ := Polynomial.sum_range_pow_eq_bernoulli_sub (q + 1) e
  have hZ : ((e + 1 : ℕ) : SixthAux.Zq p) * ∑ k ∈ range (q + 1), (k : SixthAux.Zq p) ^ e =
      Pz.eval ((q + 1 : ℕ) : SixthAux.Zq p) - b := by
    apply Subtype.ext
    push_cast
    rw [hcoe]
    simpa [hb] using hsumQ
  have hZ' := congrArg (SixthAux.redq p) hZ
  simp only [map_mul, map_sum, map_pow, map_natCast, map_sub, hPN] at hZ'
  have he3 : ((e + 1 : ℕ) : ZMod p) + 3 = 0 := by
    have : ((e + 1 + 3 : ℕ) : ZMod p) = 0 := by
      rw [show e + 1 + 3 = p by omega]; exact ZMod.natCast_self p
    push_cast at this ⊢
    exact this
  have hsum : ∑ k ∈ range (q + 1), (k : ZMod p) ^ e = -30 * SixthAux.redq p b := by
    apply mul_left_cancel₀ h3ne
    linear_combination -hZ' + (∑ k ∈ range (q + 1), (k : ZMod p) ^ e) * he3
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
  rw [← hbB, ← hsum]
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

/-- If `p ∣ num(B_{p-3} - c)` and `p ∤ den(c)`, then `B_{p-3} ≡ c (mod p)`. -/
theorem cong_of_dvd (c : ℚ) (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hpN : c.den < p)
    (h : (p : ℤ) ∣ (bernoulli (p - 3) - c).num) :
    ((bernoulli (p - 3) : ℚ) : ZMod p) = (c : ZMod p) := by
  have hB : bernoulli (p - 3) ∈ Zp p :=
    (mem_Zp p).2 (SixthAux.bernoulli_mem_Zq p (p - 3) (by omega))
  have hc : c ∈ Zp p := (mem_Zp p).2 (Nat.not_dvd_of_pos_of_lt c.den_pos hpN)
  have hx : red p (⟨bernoulli (p - 3), hB⟩ - ⟨c, hc⟩ : Zp p) = 0 := by
    show (((bernoulli (p - 3) - c : ℚ)) : ZMod p) = 0
    rw [Rat.cast_def, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h, zero_div]
  rw [map_sub, sub_eq_zero] at hx
  exact hx

/-! ### The matrix `den(c) K_m - 60 num(c) J` -/

section Gen
variable {R : Type*} [CommRing R]

/-- `den(c) K_m(z) - 60 num(c) J`. -/
noncomputable def Kw (m : ℕ) (z : R) (c : ℚ) : Matrix (Idx m) (Idx m) R :=
  fun i j => (c.den : R) * K m z i j - ((60 * c.num : ℤ) : R) * Jr m i j

end Gen

theorem Jr_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (i j : Idx m) :
    f (Jr (R := R) m i j) = Jr (R := S) m i j := by
  unfold Jr
  split_ifs <;> simp

section Red
variable {p : ℕ} [Fact p.Prime]

/-- The matrix over `ℤ_(p)`. -/
noncomputable def Kwz (c : ℚ) (m : ℕ) : Matrix (Idx m) (Idx m) (Zp p) := Kw m (z6 (p := p)) c

theorem Kwz_map_subtype (c : ℚ) (m : ℕ) (hpm : 6 * m + 1 < p) :
    (Kwz (p := p) c m).map (Zp p).subtype = Kw m (-(6 : ℚ)⁻¹) c := by
  ext i j
  have h := congrFun (congrFun (Kz_map_subtype (p := p) m hpm) i) j
  simp only [Matrix.map_apply] at h
  simp only [Kwz, Kw, Matrix.map_apply, map_sub, map_mul, map_natCast, map_intCast, Jr_map]
  rw [show (Zp p).subtype (K m (z6 (p := p)) i j) = Kq m i j from h]

theorem Kwz_map_red (c : ℚ) (m : ℕ) (hpm : 6 * m + 1 < p) :
    (Kwz (p := p) c m).map (red p) = Kw m (-(6 : ZMod p)⁻¹) c := by
  ext i j
  have h := congrFun (congrFun (Kz_map_red (p := p) m hpm) i) j
  simp only [Matrix.map_apply] at h
  simp only [Kwz, Kw, Matrix.map_apply, map_sub, map_mul, map_natCast, map_intCast, Jr_map]
  rw [show red p (K m (z6 (p := p)) i j) = K m (-(6 : ZMod p)⁻¹) i j from h]

theorem det_Kw_eq (c : ℚ) (m : ℕ) (hpm : 6 * m + 1 < p) :
    (Kw m (-(6 : ℚ)⁻¹) c).det = ((Kwz (p := p) c m).det : ℚ) := by
  rw [← Kwz_map_subtype c m hpm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem red_det_Kwz (c : ℚ) (m : ℕ) (hpm : 6 * m + 1 < p) :
    red p (Kwz (p := p) c m).det = (Kw m (-(6 : ZMod p)⁻¹) c).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Kwz_map_red c m hpm]

end Red

/-- Modulo a prime `p > 6m+1` with `B_{p-3} ≡ c` the matrix is `den(c)` times the interval sum. -/
theorem Kw_mod_p (c : ℚ) (m p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hpm : 6 * m + 1 < p)
    (hB : ((bernoulli (p - 3) : ℚ) : ZMod p) = (c : ZMod p)) (hden : (c.den : ZMod p) ≠ 0) :
    Kw m (-(6 : ZMod p)⁻¹) c = (c.den : ZMod p) • Gram m (p / 6) := by
  have hK := K_mod_p m p hpm
  have hH := sixth_cong p hp7
  have hNc : (c.den : ZMod p) * (c : ZMod p) = (c.num : ZMod p) := by
    rw [Rat.cast_def]
    field_simp
  ext i j
  have hKij := congrFun (congrFun hK i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hKij
  simp only [Kw, Matrix.smul_apply, smul_eq_mul, hKij]
  change (c.den : ZMod p) * (Gram m (p / 6) i j - 2 * Hs 3 (p / 6) * Jm m i j)
    - ((60 * c.num : ℤ) : ZMod p) * Jm m i j = _
  push_cast
  rw [hH, hB]
  linear_combination (60 * Jm m i j) * hNc

/-- The rank bound at a prime `p > 6m+1` with `B_{p-3} ≡ c`. -/
theorem padicNorm_det_Kw_rank (c : ℚ) (m p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpm : 6 * m + 1 < p)
    (hB : ((bernoulli (p - 3) : ℚ) : ZMod p) = (c : ZMod p)) (hden : (c.den : ZMod p) ≠ 0) :
    padicNorm p (Kw m (-(6 : ℚ)⁻¹) c).det ≤
      (p : ℚ) ^ ((Int.natAbs (((p / 6 : ℕ) : ℤ) - 2 * m) : ℤ) - (m * 2 : ℕ)) := by
  rw [det_Kw_eq c m hpm]
  have hfac : (c.den : ZMod p) • Gram m (p / 6) =
      ((c.den : ZMod p) • Matrix.of fun (i : Idx m) (n : nodes m (p / 6)) =>
        (sgn m (p / 6) : ZMod p) * Ef (i.1 + 1) (i.2 + 1) ((n : ℕ) : ZMod p))
      * (Matrix.of fun (n : nodes m (p / 6)) (j : Idx m) =>
        Of (j.1 + 1) (j.2 + 1) ((n : ℕ) : ZMod p)) := by
    rw [gram_eq_mul (F := ZMod p), Matrix.smul_mul]
  have h := padicNorm_det_le_of_red p (Kwz c m) _ _
    ((Kwz_map_red c m hpm).trans ((Kw_mod_p c m p hp7 hpm hB hden).trans hfac))
  simpa [Fintype.card_coe, card_nodes, Fintype.card_prod] using h

/-- The determinant is nonzero when `q = 24m+1` satisfies `B_{q-3} ≡ c`. -/
theorem det_Kw_ne_zero (c : ℚ) (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (hm : 1 ≤ m)
    (hB : ((bernoulli (q - 3) : ℚ) : ZMod q) = (c : ZMod q)) (hden : (c.den : ZMod q) ≠ 0) :
    (Kw m (-(6 : ℚ)⁻¹) c).det ≠ 0 := by
  have hpm : 6 * m + 1 < q := by omega
  rw [det_Kw_eq (p := q) c m hpm]
  intro h0
  have h1 := red_det_Kwz (p := q) c m hpm
  rw [Kw_mod_p c m q (by omega) hpm hB hden, show q / 6 = 4 * m by omega, Matrix.det_smul] at h1
  have h2 : (Kwz (p := q) c m).det = 0 := Subtype.ext h0
  rw [h2, map_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hden) (det_gram_ne_zero m q hq) h1.symm

/-! ### The denominator -/

section Padic
variable {p : ℕ} [Fact p.Prime]

theorem pn_Kw_entry (c : ℚ) (m : ℕ) (i j : Idx m) (e : ℕ)
    (h : padicNorm p (Kq m i j) ≤ (p : ℚ) ^ e) :
    padicNorm p (Kw m (-(6 : ℚ)⁻¹) c i j) ≤ (p : ℚ) ^ e := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have he : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ hp1
  unfold Kw
  refine le_trans padicNorm.sub (max_le ?_ ?_)
  · rw [padicNorm.mul]
    calc padicNorm p (c.den : ℚ) * padicNorm p (K m (-(6 : ℚ)⁻¹) i j) ≤ 1 * (p : ℚ) ^ e :=
          mul_le_mul (padicNorm.of_nat _) h (padicNorm.nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [padicNorm.mul]
    have h1 : padicNorm p (((60 * c.num : ℤ)) : ℚ) ≤ 1 := padicNorm.of_int _
    have h2 : padicNorm p (Jr (R := ℚ) m i j) ≤ 1 := by
      unfold Jr; split_ifs <;> simp
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (padicNorm.nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact he

end Padic

theorem pn_det_Kw_general (c : ℚ) (m p : ℕ) [Fact p.Prime] (cc : ℕ → ℕ) (δ : ℕ)
    (hc : ∀ a, 1 ≤ a → a ≤ m → 6 * a + 1 < p ^ (cc a + 1) ∧ 2 * m + a < p ^ (cc a + 1))
    (hδ : 2 * m < p ^ (δ + 1)) (hcomp : δ = 0 ∨ ∀ a, cc a = δ) :
    padicNorm p (Kw m (-(6 : ℚ)⁻¹) c).det ≤ (p : ℚ) ^ (6 * ∑ a ∈ Icc 1 m, cc a) := by
  have h := pn_det_le (p := p) (Kw m (-(6 : ℚ)⁻¹) c)
    (fun i => ((i.2 : ℕ) + 1) * cc ((i.1 : ℕ) + 1))
    (fun i j => pn_Kw_entry c m i j _ (pn_entry_Kq m cc δ hc hδ hcomp _ _ _ _ (by omega)
      (by omega) (by omega) (by omega)))
  have hs : 2 * ∑ i : Idx m, ((i.2 : ℕ) + 1) * cc ((i.1 : ℕ) + 1) = 6 * ∑ a ∈ Icc 1 m, cc a := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    rw [Fin.sum_univ_eq_sum_range (fun a => (0 + 1) * cc (a + 1) + (1 + 1) * cc (a + 1)) m,
      ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_add' (fun a => (0 + 1) * cc a + (1 + 1) * cc a) 0 m 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [hs] at h
  exact h

theorem padicNorm_det_Kw_le (c : ℚ) (m p : ℕ) [Fact p.Prime] :
    padicNorm p (Kw m (-(6 : ℚ)⁻¹) c).det ≤ (p : ℚ) ^ (denBound m p) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  unfold denBound
  split_ifs with hpm
  · have he : 6 * m + 1 < p ^ (Nat.log p (6 * m + 1) + 1) := Nat.lt_pow_succ_log_self hp1 _
    refine le_trans (pn_det_Kw_general c m p (fun _ => Nat.log p (6 * m + 1))
      (Nat.log p (6 * m + 1)) (fun a _ ha => ⟨by omega, by omega⟩) (by omega)
      (Or.inr fun _ => rfl)) (le_of_eq ?_)
    simp only [sum_const, Nat.card_Icc, smul_eq_mul, add_tsub_cancel_right]
    ring
  · rw [not_le] at hpm
    refine le_trans (pn_det_Kw_general c m p
      (fun a => if p ≤ 2 * m + a ∨ p ≤ 6 * a + 1 then 1 else 0) 0 ?_ (by simpa using hpm)
      (Or.inl rfl)) (le_of_eq ?_)
    · intro a ha1 ham
      have hsq : 6 * m + 1 < p ^ 2 := by
        have := Nat.mul_le_mul hpm hpm
        rw [pow_two]
        nlinarith
      split_ifs with hact
      · rw [show (1 : ℕ) + 1 = 2 from rfl]
        exact ⟨by omega, by omega⟩
      · rw [not_or, not_le, not_le] at hact
        exact ⟨by simpa using hact.2, by simpa using hact.1⟩
    · rw [Finset.card_filter]

/-! ### The archimedean bound -/

theorem abs_Kw_entry_le (c : ℚ) (m : ℕ) (hm : 1 ≤ m) (i j : Idx m) :
    |Kw m (-(6 : ℚ)⁻¹) c i j| ≤ (64000 * c.den + 60 * |(c.num : ℚ)|) * m := by
  have h1 := abs_Kq_entry_le m i j
  have hJ : |Jr (R := ℚ) m i j| ≤ 1 := by
    unfold Jr; split_ifs <;> simp
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℚ) ≤ c.den := by positivity
  have hn : (0 : ℚ) ≤ |(c.num : ℚ)| := abs_nonneg _
  have e1 : |(c.den : ℚ) * K m (-(6 : ℚ)⁻¹) i j| ≤ c.den * (64000 * m) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h1 hd
  have e2 : |((60 * c.num : ℤ) : ℚ) * Jr (R := ℚ) m i j| ≤ 60 * |(c.num : ℚ)| * m := by
    rw [abs_mul]
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 60)]
    have : 60 * |(c.num : ℚ)| * |Jr (R := ℚ) m i j| ≤ 60 * |(c.num : ℚ)| * 1 :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    nlinarith
  unfold Kw
  refine le_trans (abs_sub _ _) ?_
  nlinarith

theorem abs_det_Kw_le (c : ℚ) (m : ℕ) (hm : 1 ≤ m) :
    |(Kw m (-(6 : ℚ)⁻¹) c).det| ≤
      ((2 * m : ℕ) : ℚ) ^ (2 * m) * ((64000 * c.den + 60 * |(c.num : ℚ)|) * m) ^ (2 * m) := by
  have h := Matrix.det_le (A := Kw m (-(6 : ℚ)⁻¹) c) (abv := AbsoluteValue.abs)
    (x := (64000 * c.den + 60 * |(c.num : ℚ)|) * m) (fun i j => abs_Kw_entry_le c m hm i j)
  have hc : Fintype.card (Idx m) = 2 * m := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hc, nsmul_eq_mul] at h
  have hf : (((2 * m).factorial : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) := by
    exact_mod_cast Nat.factorial_le_pow _
  calc |(Kw m (-(6 : ℚ)⁻¹) c).det| = AbsoluteValue.abs (Kw m (-(6 : ℚ)⁻¹) c).det := rfl
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

/-- The archimedean term is `o(m²)`. -/
theorem arch_small' (C : ℝ) (hC : 2 ≤ C) : ∀ᶠ m : ℕ in Filter.atTop,
    Real.log ((((2 * m : ℕ) : ℝ) ^ (2 * m)) * (C * m) ^ (2 * m)) ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
  have hC0 : 0 < C := by linarith
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (1 / (20 * C)) * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < 1 / (20 * C)),
      Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith)] at hx
    exact hx
  have h2 : Filter.Tendsto (fun m : ℕ => C * m) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hC0 tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hval : 1 / (20 * C) * (C * m) = (m : ℝ) / 20 := by field_simp
  rw [hval] at hm
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h3 : Real.log (2 * (m : ℝ)) ≤ Real.log (C * m) :=
    Real.log_le_log (by positivity) (by nlinarith)
  push_cast
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * m)
  have h5 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 4 * m)
  nlinarith

end WeightThreeAux

open NonWolstenholme WeightThreeAux in
theorem z3_irrational (c : ℚ) :
    {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ (bernoulli (p - 3) - c).num}.Infinite := by
  intro hfin
  obtain ⟨P0, hP0⟩ := hfin.bddAbove
  have hall : ∀ p, p.Prime → P0 < p → (p : ℤ) ∣ (bernoulli (p - 3) - c).num :=
    fun p hp hlt => by
      by_contra h
      exact absurd (hP0 ⟨hp, h⟩) (not_le.2 hlt)
  have hden1 : (1 : ℝ) ≤ c.den := by exact_mod_cast c.den_pos
  have hC : (2 : ℝ) ≤ 64000 * (c.den : ℝ) + 60 * |(c.num : ℝ)| := by
    nlinarith [abs_nonneg (c.num : ℝ)]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((lower_sum (1 / 20) (by norm_num)).and ((upper_sum (1 / 20) (by norm_num)).and
      (arch_small' _ hC)))
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 24) (a := 1) isUnit_one
      (24 * (M + P0 + c.den + 2))
  have hq24 : q % 24 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' q 1 24).1 (by simpa using hqmod)
    simpa using this
  set m := q / 24 with hmdef
  have hq : q = 24 * m + 1 := by omega
  have hmM : M ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmP : P0 + c.den + 7 < 6 * m + 1 := by omega
  have hgood : ∀ p, p.Prime → 6 * m + 1 < p → ∀ _ : Fact p.Prime,
      ((bernoulli (p - 3) : ℚ) : ZMod p) = (c : ZMod p) ∧ (c.den : ZMod p) ≠ 0 := by
    intro p hp hlt _
    exact ⟨cong_of_dvd c p (by omega) (by omega) (hall p hp (by omega)),
      NonWolstenholme.natCast_ne_zero_of_lt c.den_pos (by omega)⟩
  obtain ⟨hL, hU, hA⟩ := hM m hmM
  have : Fact q.Prime := ⟨hqp⟩
  set Δ := (Kw m (-(6 : ℚ)⁻¹) c).det
  have hΔ : Δ ≠ 0 := det_Kw_ne_zero c m q hq (by omega)
    (hgood q hqp (by omega) _).1 (hgood q hqp (by omega) _).2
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
      have hlt : 6 * m + 1 < p := by simp at hp'; omega
      have hg := hgood p hp'.2 hlt inferInstance
      have h := padicNorm_det_Kw_rank c m p (by omega) hlt hg.1 hg.2
      convert h using 2
      have := hdS p hp
      rw [Int.natCast_natAbs]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith)
    (fun p _ => padicNorm_det_Kw_le c m p)
    (fun p hpp hpT => denBound_eq_zero m p (by
      by_contra h
      exact hpT (mem_filter.2 ⟨mem_Iic.2 (by omega), hpp⟩)))
  have hLd : ∑ p ∈ S, (d p : ℝ) * Real.log p =
      ∑ p ∈ S, (((2 * m : ℤ) - |((p / 6 : ℕ) : ℤ) - 2 * m| : ℤ) : ℝ) * Real.log p := by
    refine sum_congr rfl fun p hp => ?_
    rw [← hdS p hp]; push_cast; ring
  have harch : Real.log |(Δ : ℝ)| ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hA
    have := abs_det_Kw_le c m (by omega)
    have h' : ((|Δ| : ℚ) : ℝ) ≤ ((((2 * m : ℕ) : ℚ) ^ (2 * m) *
        ((64000 * c.den + 60 * |(c.num : ℚ)|) * m) ^ (2 * m) : ℚ) : ℝ) := by
      exact_mod_cast this
    simpa using h'
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  linarith [hLd ▸ key]

end LinIndep
