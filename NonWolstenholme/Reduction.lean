/-
Reduction modulo `p`: the subring `ℤ_(p)` of `p`-integral rationals, the residue map to `ZMod p`,
and the naturality of `K` under ring homomorphisms.
-/
import NonWolstenholme.Basic

open Finset

namespace NonWolstenholme

variable (p : ℕ) [hp : Fact p.Prime]

/-- The rationals whose denominator is prime to `p`. -/
def Zp : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.one_lt.ne'
  add_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.one_lt.ne'
  neg_mem' {a} ha := by simpa using ha

theorem mem_Zp {q : ℚ} : q ∈ Zp p ↔ ¬ p ∣ q.den := Iff.rfl

theorem den_ne_zero_of_mem {q : ℚ} (h : q ∈ Zp p) : ((q.den : ℕ) : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- Reduction modulo `p`. -/
noncomputable def red : Zp p →+* ZMod p where
  toFun q := ((q : ℚ) : ZMod p)
  map_one' := by simp
  map_mul' a b := Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)
  map_zero' := by simp
  map_add' a b := Rat.cast_add_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)

theorem padicNorm_den_pos (q : ℚ) : 0 < padicNorm p (q.den : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rcases (padicNorm.nonneg (p := p) (q.den : ℚ)).eq_or_lt with h | h
  · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h.symm) hden
  · exact h

theorem mem_Zp_iff_padicNorm {q : ℚ} : q ∈ Zp p ↔ padicNorm p q ≤ 1 := by
  rw [mem_Zp, ← Rat.num_div_den q, padicNorm.div, Rat.num_div_den q]
  constructor
  · intro h
    rw [(padicNorm.nat_eq_one_iff (p := p) q.den).2 h, div_one]
    exact padicNorm.of_int _
  · intro h hd
    have h1 : padicNorm p (q.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff q.den).2 hd
    have h2 : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hd
      rw [q.reduced] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    have h3 := (padicNorm.int_eq_one_iff (p := p) q.num).2 h2
    rw [h3, div_le_one (padicNorm_den_pos p q)] at h
    linarith

/-- An element of `ℤ_(p)` reducing to zero has norm at most `1/p`. -/
theorem padicNorm_le_of_red_eq_zero {q : Zp p} (h : red p q = 0) :
    padicNorm p (q : ℚ) ≤ (p : ℚ)⁻¹ := by
  have hq : ((q : ℚ) : ZMod p) = 0 := h
  have hd := den_ne_zero_of_mem p q.2
  rw [Rat.cast_def, div_eq_zero_iff] at hq
  have hn : ((q : ℚ).num : ZMod p) = 0 := hq.resolve_right hd
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have h1 : padicNorm p ((q : ℚ).num : ℚ) ≤ (p : ℚ) ^ (-(1 : ℕ) : ℤ) :=
    padicNorm.dvd_iff_norm_le.1 (by simpa using hn)
  have h2 : padicNorm p (((q : ℚ).den : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (fun h' => hd (by rwa [ZMod.natCast_eq_zero_iff]))
  rw [← Rat.num_div_den (q : ℚ), padicNorm.div, h2, div_one]
  simpa using h1

variable {p}

section Nat
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_ringInverse {u : R} (hu : IsUnit u) : f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit, show f v = ((Units.map f.toMonoidHom v : Sˣ) : S) from rfl,
    Ring.inverse_unit]
  rfl

theorem coef_map (r s k : ℕ) {d : ℤ} (hd : IsUnit (d : R)) :
    f (coef r s k d) = coef r s k d := by
  simp only [coef, map_mul, map_pow, map_neg, map_one, map_natCast,
    map_ringInverse f hd, map_intCast]

theorem PF_map (g : ℤ → ℕ → R) (g' : ℤ → ℕ → S) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ)
    (hd : x ≠ y → IsUnit (((y - x : ℤ)) : R))
    (hx : ∀ k, f (g x k) = g' x k) (hy : ∀ k, f (g y k) = g' y k) :
    f (PF g x r y s) = PF g' x r y s := by
  unfold PF
  split_ifs with h
  · exact hx _
  · have h1 := hd h
    have h2 : IsUnit (((x - y : ℤ)) : R) := by
      have : (((x - y : ℤ)) : R) = -(((y - x : ℤ)) : R) := by push_cast; ring
      rw [this]; exact h1.neg
    simp only [map_add, map_sum, map_mul, coef_map f _ _ _ h1, coef_map f _ _ _ h2, hx, hy]

theorem isUnit_intCast_of {m : ℕ} (hu : ∀ n : ℕ, 0 < n → n ≤ 3 * m → IsUnit (n : R)) {d : ℤ}
    (h0 : d ≠ 0) (h1 : d.natAbs ≤ 3 * m) : IsUnit (d : R) := by
  have hn := hu d.natAbs (by omega) h1
  rcases Int.natAbs_eq d with h | h
  · rw [h]; simpa using hn
  · rw [h]; simpa using hn.neg

theorem Tf_map (m : ℕ) (z : R) (hu : ∀ n : ℕ, 0 < n → n ≤ 3 * m → IsUnit (n : R))
    (hz : ∀ j : ℤ, -(m : ℤ) < j → j ≤ m → IsUnit (z + j)) (x : ℤ) (hx1 : -(m : ℤ) ≤ x)
    (hx2 : x ≤ m) (k : ℕ) : f (Tf m z x k) = Tf m (f z) x k := by
  have hH : f (Hs k (2 * m + x).toNat : R) = Hs k (2 * m + x).toNat := by
    unfold Hs
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [map_pow, map_ringInverse f (hu n (by omega) (by omega)), map_natCast]
  unfold Tf
  rw [map_sub, hH]
  congr 1
  unfold Ds
  split_ifs with h
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hu' : IsUnit (z + (j : R)) := by
      simpa using hz (j : ℤ) (by omega) (by omega)
    rw [map_pow, map_ringInverse f hu', map_add, map_natCast]
  · rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hu' : IsUnit (z - (j : R)) := by
      have := hz (-(j : ℤ)) (by omega) (by omega)
      simpa [sub_eq_add_neg] using this
    rw [map_pow, map_ringInverse f hu', map_sub, map_natCast]

end Nat

/-- Naturality of `K` under ring homomorphisms, provided the inverted elements are units. -/
theorem K_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (z : R)
    (hu : ∀ n : ℕ, 0 < n → n ≤ 3 * m → IsUnit (n : R))
    (hz : ∀ j : ℤ, -(m : ℤ) < j → j ≤ m → IsUnit (z + j)) :
    (K m z).map f = K m (f z) := by
  ext i j
  simp only [Matrix.map_apply, K]
  have ha := i.1.2
  have hb := j.1.2
  set a : ℕ := (i.1 : ℕ) + 1 with ha'
  set b : ℕ := (j.1 : ℕ) + 1 with hb'
  have hT : ∀ x : ℤ, -(m : ℤ) ≤ x → x ≤ m → ∀ k, f (Tf m z x k) = Tf m (f z) x k :=
    fun x h1 h2 k => Tf_map f m z hu hz x h1 h2 k
  have hD : ∀ x y : ℤ, x.natAbs ≤ m → y.natAbs ≤ m → x ≠ y → IsUnit (((y - x : ℤ)) : R) :=
    fun x y hx hy hxy => isUnit_intCast_of hu (by omega) (by omega)
  have hP : ∀ x y : ℤ, x.natAbs ≤ m → y.natAbs ≤ m → ∀ r s : ℕ,
      f (PF (Tf m z) x r y s) = PF (Tf m (f z)) x r y s := fun x y hx hy r s =>
    PF_map f _ _ x r y s (hD x y hx hy) (hT x (by omega) (by omega))
      (hT y (by omega) (by omega))
  unfold entry
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one]
  rw [hP _ _ (by omega) (by omega), hP _ _ (by omega) (by omega), hP _ _ (by omega) (by omega),
    hP _ _ (by omega) (by omega)]

/-- The point `-1/6` in `ℤ_(p)`. -/
noncomputable def z6 : Zp p := -Ring.inverse 6

/-- The matrix `K_m` over `ℤ_(p)`. -/
noncomputable def Kz (m : ℕ) : Matrix (Idx m) (Idx m) (Zp p) := K m (z6 (p := p))

theorem coe_zp_natCast (n : ℕ) : ((n : Zp p) : ℚ) = n := by simp

theorem isUnit_of_padicNorm_eq_one (q : Zp p) (h : padicNorm p (q : ℚ) = 1) : IsUnit q := by
  have hq : (q : ℚ) ≠ 0 := by
    intro h0
    rw [h0, padicNorm.zero] at h
    exact zero_ne_one h
  have hinv : (q : ℚ)⁻¹ ∈ Zp p := (mem_Zp_iff_padicNorm p).2 (by
    rw [inv_eq_one_div, padicNorm.div, padicNorm.one, h]; norm_num)
  exact ⟨⟨q, ⟨_, hinv⟩, Subtype.ext (by simp [hq]), Subtype.ext (by simp [hq])⟩, rfl⟩

theorem isUnit_natCast_zp (n : ℕ) (h0 : 0 < n) (hn : n < p) : IsUnit (n : Zp p) := by
  apply isUnit_of_padicNorm_eq_one
  rw [coe_zp_natCast, padicNorm.nat_eq_one_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem coe_z6 (h6 : 6 < p) : ((z6 (p := p) : Zp p) : ℚ) = -(6 : ℚ)⁻¹ := by
  have hu : IsUnit (6 : Zp p) := by
    simpa using isUnit_natCast_zp (p := p) 6 (by norm_num) h6
  have := map_ringInverse (Zp p).subtype hu
  simp only [Subring.coe_subtype] at this
  have h6' : ((6 : Zp p) : ℚ) = 6 := by simpa using coe_zp_natCast (p := p) 6
  rw [z6, Subring.coe_neg, this, h6', Ring.inverse_eq_inv']

theorem isUnit_z6_add (m : ℕ) (hpm : 6 * m + 1 < p) (hm : 0 < m) (j : ℤ) (h1 : -(m : ℤ) < j)
    (h2 : j ≤ m) : IsUnit (z6 (p := p) + (j : Zp p)) := by
  apply isUnit_of_padicNorm_eq_one
  have hv : ((z6 (p := p) + (j : Zp p) : Zp p) : ℚ) = ((6 * j - 1 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) := by
    rw [Subring.coe_add, coe_z6 (by omega)]
    push_cast
    field_simp
    ring
  rw [hv, padicNorm.div, (padicNorm.nat_eq_one_iff _).2, (padicNorm.int_eq_one_iff _).2, div_one]
  · intro hd
    have hd' := Int.natCast_dvd.1 hd
    exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
  · intro hd
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)

/-- For `p > 6m+1` the rational matrix has `p`-integral entries: it is the image of `Kz`. -/
theorem Kz_map_subtype (m : ℕ) (hpm : 6 * m + 1 < p) : (Kz (p := p) m).map (Zp p).subtype = Kq m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    exact i.1.elim0
  · unfold Kz
    rw [K_map _ m _ (fun n h0 hn => isUnit_natCast_zp n h0 (by omega))
      (isUnit_z6_add m hpm hm)]
    simp only [Subring.coe_subtype, Kq]
    rw [coe_z6 (by omega)]

/-- For `p > 6m+1` the reduction of `Kz` is the same construction over `ZMod p`. -/
theorem Kz_map_red (m : ℕ) (hpm : 6 * m + 1 < p) :
    (Kz (p := p) m).map (red p) = K m (-(6 : ZMod p)⁻¹) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    exact i.1.elim0
  · unfold Kz
    rw [K_map _ m _ (fun n h0 hn => isUnit_natCast_zp n h0 (by omega))
      (isUnit_z6_add m hpm hm)]
    have hu : IsUnit (6 : Zp p) := by
      simpa using isUnit_natCast_zp (p := p) 6 (by norm_num) (by omega)
    rw [z6, map_neg, map_ringInverse _ hu, map_ofNat, Ring.inverse_eq_inv']

theorem det_Kq_eq (m : ℕ) (hpm : 6 * m + 1 < p) : (Kq m).det = ((Kz (p := p) m).det : ℚ) := by
  rw [← Kz_map_subtype m hpm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem red_det_Kz (m : ℕ) (hpm : 6 * m + 1 < p) :
    red p (Kz (p := p) m).det = (K m (-(6 : ZMod p)⁻¹)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Kz_map_red m hpm]

end NonWolstenholme
