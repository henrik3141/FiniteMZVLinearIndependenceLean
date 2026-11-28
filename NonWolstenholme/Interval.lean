/-
The interval identity: modulo `p`, `K_m` is the signed sum of the rank-one matrices
`E(n) O(n)^T` over `2m < n ≤ ⌊p/6⌋`, plus `2 H^{(3)}_{⌊p/6⌋} J`.
-/
import NonWolstenholme.Basic

open Finset

namespace NonWolstenholme

section Gen
variable {R : Type*} [CommRing R]

lemma inverse_neg' (u : R) : Ring.inverse (-u) = -Ring.inverse u := by
  by_cases hu : IsUnit u
  · have hu' : IsUnit (-u) := (IsUnit.neg_iff u).2 hu
    calc Ring.inverse (-u) = Ring.inverse (-u) * ((-u) * (-Ring.inverse u)) := by
          rw [neg_mul_neg, Ring.mul_inverse_cancel u hu, mul_one]
      _ = (Ring.inverse (-u) * (-u)) * (-Ring.inverse u) := by ring
      _ = -Ring.inverse u := by rw [Ring.inverse_mul_cancel _ hu', one_mul]
  · have hu' : ¬ IsUnit (-u) := fun h => hu ((IsUnit.neg_iff u).1 h)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', neg_zero]

lemma inverse_neg_pow (u : R) (k : ℕ) :
    Ring.inverse (-u) ^ k = (-1) ^ k * Ring.inverse u ^ k := by
  rw [inverse_neg', neg_pow]

lemma sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma Ds_reflect (z : R) (x : ℤ) (k : ℕ) :
    Ds (-1 - z) x k = (-1) ^ (k + 1) * Ds z (-x) k := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ (0 ≤ x) := by omega
    have h2 : 0 ≤ -x := by omega
    simp only [Ds, h1, h2, ite_false, ite_true, sum_Icc_one_eq_range, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : -1 - z - (j : R) = -(z + ((j + 1 : ℕ) : R)) := by push_cast; ring
    rw [this, inverse_neg_pow, pow_succ]; ring
  · simp [Ds]
  · have h1 : ¬ (0 ≤ -x) := by omega
    have h2 : 0 ≤ x := by omega
    simp only [Ds, h1, h2, ite_false, ite_true, sum_Icc_one_eq_range, neg_neg, mul_neg, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : -1 - z + ((j + 1 : ℕ) : R) = -(z - (j : R)) := by push_cast; ring
    rw [this, inverse_neg_pow, pow_succ]; ring

lemma coef_neg (r s k : ℕ) (d : ℤ) :
    (coef r s k (-d) : R) = (-1) ^ (r + s - k) * coef r s k d := by
  simp only [coef, Int.cast_neg, inverse_neg_pow]; ring

lemma PF_reflect (g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => (-1) ^ (k + 1) * g (-u) k) x r y s
      = (-1) ^ (r + s + 1) * PF g (-x) r (-y) s := by
  by_cases hxy : x = y
  · subst hxy; simp [PF]
  · have hxy' : ¬ (-x = -y) := by omega
    simp only [PF, hxy, hxy', ite_false, mul_add, mul_sum]
    have e1 : -y - -x = -(y - x) := by ring
    have e2 : -x - -y = -(x - y) := by ring
    rw [e1, e2]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ r := (mem_Icc.1 hk).2
      obtain ⟨e, he⟩ : ∃ e, r + s = k + e := ⟨r + s - k, by omega⟩
      rw [coef_neg, show r + s - k = e by omega, he]
      have : ((-1 : R) ^ e) * (-1) ^ e = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-(-1 : R) ^ (k + 1) * coef r s k (y - x) * g (-x) k) * this
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ s := (mem_Icc.1 hk).2
      obtain ⟨e, he⟩ : ∃ e, s + r = k + e := ⟨s + r - k, by omega⟩
      rw [coef_neg, show s + r - k = e by omega, show r + s = k + e by omega]
      have : ((-1 : R) ^ e) * (-1) ^ e = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-(-1 : R) ^ (k + 1) * coef s r k (x - y) * g (-y) k) * this

lemma PF_sub (f g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => f u k - g u k) x r y s = PF f x r y s - PF g x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_sub, sum_sub_distrib]; ring

lemma entry_sub (f g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => f u k - g u k) a r b s = entry f a r b s - entry g a r b s := by
  simp only [entry, PF_sub]; ring

lemma entry_reflect (g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => (-1) ^ (k + 1) * g (-u) k) a r b s = entry g a r b s := by
  rw [entry, entry]
  simp only [PF_reflect, neg_neg]
  simp only [pow_add, pow_one]
  rcases neg_one_pow_eq_or R r with hr | hr <;> rcases neg_one_pow_eq_or R s with hs | hs <;>
    rw [hr, hs] <;> ring


lemma PF_add (f g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => f u k + g u k) x r y s = PF f x r y s + PF g x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_add, sum_add_distrib]; ring

lemma entry_add (f g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => f u k + g u k) a r b s = entry f a r b s + entry g a r b s := by
  simp only [entry, PF_add]; ring

lemma PF_mul (c : R) (f : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => c * f u k) x r y s = c * PF f x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_add, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring

lemma entry_mul (c : R) (f : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => c * f u k) a r b s = c * entry f a r b s := by
  simp only [entry, PF_mul]; ring

lemma PF_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => ∑ n ∈ S, f n u k) x r y s = ∑ n ∈ S, PF (f n) x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_sum, sum_add_distrib]
    congr 1 <;> exact sum_comm

lemma entry_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => ∑ n ∈ S, f n u k) a r b s = ∑ n ∈ S, entry (f n) a r b s := by
  simp only [entry, PF_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]

lemma entry_congr (f g : ℤ → ℕ → R) (a r b s : ℕ) (h1 : ∀ k, f a k = g a k)
    (h2 : ∀ k, f (-a) k = g (-a) k) (h3 : ∀ k, f b k = g b k) (h4 : ∀ k, f (-b) k = g (-b) k) :
    entry f a r b s = entry g a r b s := by
  simp only [entry, PF, h1, h2, h3, h4]

lemma Hs_succ (k N : ℕ) : (Hs k (N + 1) : R) = Hs k N + Ring.inverse ((N + 1 : ℕ) : R) ^ k := by
  simp only [Hs]; rw [sum_Icc_succ_top (by omega)]

lemma Hs_add_nat (k h d : ℕ) :
    (Hs k (h + d) : R) = Hs k h + ∑ j ∈ Icc 1 d, Ring.inverse ((h : R) + j) ^ k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Hs_succ, ih, sum_Icc_succ_top (by omega)]
    push_cast; ring_nf

lemma Hs_sub_nat (k h0 v : ℕ) :
    (Hs k (h0 + v) : R) = Hs k h0 + ∑ j ∈ range v, Ring.inverse (((h0 + v : ℕ) : R) - j) ^ k := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← add_assoc, Hs_succ, ih, sum_range_succ']
    have e : ∀ j : ℕ, ((h0 + v + 1 : ℕ) : R) - ((j + 1 : ℕ) : R) = ((h0 + v : ℕ) : R) - j := by
      intro j; push_cast; ring
    simp only [e, Nat.cast_zero, sub_zero]; ring

lemma Hs_shift (k h : ℕ) (u : ℤ) (hu : -(h : ℤ) ≤ u) :
    (Hs k ((h : ℤ) + u).toNat : R) = Hs k h + Ds (h : R) u k := by
  by_cases h0 : 0 ≤ u
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, u = d := ⟨u.toNat, (Int.toNat_of_nonneg h0).symm⟩
    have : ((h : ℤ) + d).toNat = h + d := by omega
    simp only [this, Ds, h0, ite_true, Int.toNat_natCast, Hs_add_nat]
  · obtain ⟨v, hv⟩ : ∃ v : ℕ, u = -(v : ℤ) := ⟨(-u).toNat, by omega⟩
    obtain ⟨h0', rfl⟩ : ∃ h0' : ℕ, h = h0' + v := ⟨h - v, by omega⟩
    have : ((((h0' + v : ℕ) : ℤ)) + u).toNat = h0' := by omega
    have hv' : (-u).toNat = v := by omega
    simp only [this, Ds, h0, ite_false, hv', Hs_sub_nat]; ring

end Gen

section Field
variable {F : Type*} [Field F]

lemma PF_inv (t : F) (x y : ℤ) (r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (hx : t + x ≠ 0) (hy : t + y ≠ 0) (hxy : x ≠ y → (y : F) - x ≠ 0) :
    PF (fun u k => (t + u)⁻¹ ^ k) x r y s = (t + x)⁻¹ ^ r * (t + y)⁻¹ ^ s := by
  unfold PF
  split_ifs with h
  · subst h; exact pow_add _ _ _
  · have hd := hxy h
    have hd' : (x : F) - y ≠ 0 := fun h' => hd (by linear_combination -h')
    have I2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [coef, Ring.inverse_eq_inv', I2] <;> field_simp <;> ring


lemma EO_entry (t : F) (a b r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) (h3 : t + b ≠ 0) (h4 : t - b ≠ 0)
    (hd1 : a ≠ b → (b : F) - a ≠ 0) (hd2 : (b : F) + a ≠ 0) :
    Ef a r t * Of b s t = entry (fun u k => (t + u)⁻¹ ^ k) a r b s := by
  have h1' : t + ((a : ℤ) : F) ≠ 0 := by simpa using h1
  have h2' : t + ((-(a : ℤ) : ℤ) : F) ≠ 0 := by simpa [sub_eq_add_neg] using h2
  have h3' : t + ((b : ℤ) : F) ≠ 0 := by simpa using h3
  have h4' : t + ((-(b : ℤ) : ℤ) : F) ≠ 0 := by simpa [sub_eq_add_neg] using h4
  unfold entry
  rw [PF_inv t _ _ r s hr hs h1' h3', PF_inv t _ _ r s hr hs h2' h3',
    PF_inv t _ _ r s hr hs h1' h4', PF_inv t _ _ r s hr hs h2' h4']
  · simp only [Ef, Of]; push_cast; ring
  · intro h; push_cast; intro h'
    exact hd1 (by intro e; apply h; rw [e]) (by linear_combination -h')
  · intro _; push_cast; intro h'; exact hd2 (by linear_combination -h')
  · intro _; push_cast; intro h'; exact hd2 (by linear_combination h')
  · intro h; push_cast; intro h'
    exact hd1 (by intro e; apply h; rw [e]) (by linear_combination h')

lemma entry_const (c : ℕ → F) (a b r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : (a : F) ≠ 0)
    (hd1 : a ≠ b → (b : F) - a ≠ 0) (hd2 : (b : F) + a ≠ 0) :
    entry (fun _ k => c k) a r b s = if a = b ∧ r ≠ s then 2 * c 3 else 0 := by
  have I2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have n1 : (-(a : ℤ)) ≠ b := by omega
  have n2 : (a : ℤ) ≠ -b := by omega
  by_cases hab : a = b
  · subst hab
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [entry, PF, coef, Ring.inverse_eq_inv', I2, n1, n2] <;> field_simp <;> ring
  · have hd := hd1 hab
    have hab' : (a : ℤ) ≠ b := by exact_mod_cast hab
    have f1 : (a : F) - b = -((b : F) - a) := by ring
    have f2 : -(a : F) - b = -((b : F) + a) := by ring
    have f3 : (a : F) + b = (b : F) + a := by ring
    have f4 : -(b : F) - a = -((b : F) + a) := by ring
    have f5 : -(b : F) + a = -((b : F) - a) := by ring
    have f6 : -(a : F) + b = (b : F) - a := by ring
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [entry, PF, coef, Ring.inverse_eq_inv', I2, n1, n2, hab, hab'] <;>
      simp only [f1, f2, f3, f4, f5, f6] <;>
      generalize (b : F) - a = X <;> generalize (b : F) + a = Y <;> ring


lemma Hs_inv (k N : ℕ) : (Hs k N : F) = ∑ n ∈ Icc 1 N, ((n : F))⁻¹ ^ k := by
  simp [Hs, Ring.inverse_eq_inv']

lemma sum_Ioc_inv (k N1 N2 : ℕ) (hle : N1 ≤ N2) (u : ℤ) (hu : 0 ≤ (N1 : ℤ) + u) :
    ∑ n ∈ Ioc N1 N2, ((n : F) + (u : F))⁻¹ ^ k
      = Hs k ((N2 : ℤ) + u).toNat - Hs k ((N1 : ℤ) + u).toNat := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, sum_Ioc_succ_top (by omega), ih (by omega)]
    have e : (((N1 + d + 1 : ℕ) : ℤ) + u).toNat = (((N1 + d : ℕ) : ℤ) + u).toNat + 1 := by omega
    have e2 : ((((((N1 + d : ℕ) : ℤ) + u).toNat + 1 : ℕ)) : F) = ((N1 + d + 1 : ℕ) : F) + u := by
      rw [Nat.cast_succ, ← Int.cast_natCast (R := F) (((N1 + d : ℕ) : ℤ) + u).toNat,
        Int.toNat_of_nonneg (by omega)]
      push_cast; ring
    rw [e, Hs_succ, Ring.inverse_eq_inv, e2]; ring

lemma node_sum (m h : ℕ) (hmh : m ≤ h) (u : ℤ) (hu1 : -(m : ℤ) ≤ u) (hu2 : u ≤ m) (k : ℕ) :
    sgn m h * ∑ n ∈ nodes m h, ((n : F) + (u : F))⁻¹ ^ k = Tf m (h : F) u k + Hs k h := by
  have hs := Hs_shift (R := F) k h u (by omega)
  simp only [Tf]
  unfold sgn nodes
  split_ifs with hc
  · rw [sum_Ioc_inv k (2 * m) h hc u (by push_cast; omega), hs]
    push_cast; ring
  · rw [sum_Ioc_inv k h (2 * m) (by omega) u (by omega), hs]
    push_cast; ring

lemma intCast_ne_zero_of (N : ℕ) (hF : ∀ n : ℕ, 0 < n → n ≤ N → (n : F) ≠ 0) (x : ℤ) (hx : x ≠ 0)
    (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) : (x : F) ≠ 0 := by
  rcases le_or_gt 0 x with h | h
  · have := hF x.toNat (by omega) (by omega)
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg h] at this
  · have := hF (-x).toNat (by omega) (by omega)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg] at this
    exact fun h' => this (by rw [h', neg_zero])

lemma entry_Tf (m h : ℕ) (hmh : m ≤ h) (hF : ∀ n : ℕ, 0 < n → n ≤ h + 3 * m → (n : F) ≠ 0)
    (a b r s : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ m) (hb1 : 1 ≤ b) (hb : b ≤ m)
    (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    entry (Tf m (h : F)) a r b s = sgn m h * ∑ n ∈ nodes m h, Ef a r (n : F) * Of b s (n : F)
      - (if a = b ∧ r ≠ s then 2 * Hs 3 h else 0) := by
  have hZ := intCast_ne_zero_of (h + 3 * m) hF
  have hd1 : a ≠ b → (b : F) - a ≠ 0 := by
    intro hab; have := hZ ((b : ℤ) - a) (by omega) (by push_cast; omega) (by push_cast; omega)
    push_cast at this; exact this
  have hd2 : (b : F) + a ≠ 0 := by
    have := hZ ((b : ℤ) + a) (by omega) (by push_cast; omega) (by push_cast; omega)
    push_cast at this; exact this
  have ha0 : (a : F) ≠ 0 := hF a (by omega) (by omega)
  have hnode : ∀ n ∈ nodes m h, m < n ∧ n ≤ h + m := by
    intro n hn; unfold nodes at hn; split_ifs at hn <;> (rw [mem_Ioc] at hn; omega)
  have step1 : ∑ n ∈ nodes m h, Ef a r (n : F) * Of b s (n : F)
      = ∑ n ∈ nodes m h, entry (fun u k => ((n : F) + u)⁻¹ ^ k) a r b s := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := hnode n hn
    have g : ∀ v : ℤ, -(m : ℤ) ≤ v → v ≤ m → (n : F) + v ≠ 0 := by
      intro v hv1 hv2
      have := hZ ((n : ℤ) + v) (by omega) (by omega) (by push_cast; omega)
      push_cast at this; exact this
    apply EO_entry _ _ _ _ _ hr hs
    · simpa using g a (by omega) (by omega)
    · simpa [sub_eq_add_neg] using g (-(a : ℤ)) (by omega) (by omega)
    · simpa using g b (by omega) (by omega)
    · simpa [sub_eq_add_neg] using g (-(b : ℤ)) (by omega) (by omega)
    · exact hd1
    · exact hd2
  have step2 : sgn m h * ∑ n ∈ nodes m h, entry (fun u k => ((n : F) + u)⁻¹ ^ k) a r b s
      = entry (fun u k => Tf m (h : F) u k + Hs k h) a r b s := by
    rw [← entry_congr (fun u k => sgn m h * ∑ n ∈ nodes m h, ((n : F) + u)⁻¹ ^ k) _ a r b s
      (fun k => node_sum m h hmh (a : ℤ) (by omega) (by omega) k)
      (fun k => node_sum m h hmh (-(a : ℤ)) (by omega) (by omega) k)
      (fun k => node_sum m h hmh (b : ℤ) (by omega) (by omega) k)
      (fun k => node_sum m h hmh (-(b : ℤ)) (by omega) (by omega) k), entry_mul, entry_sum]
  rw [step1, step2]
  rw [entry_add, entry_const (fun k => Hs k h) a b r s hr hs ha1 hb1 ha0 hd1 hd2]
  ring

end Field

/-- The interval identity in a field, at the point `z = h`. -/
theorem K_eq_gram {F : Type*} [Field F] (m h : ℕ) (hmh : m ≤ h)
    (hF : ∀ n : ℕ, 0 < n → n ≤ h + 3 * m → (n : F) ≠ 0) :
    K m (h : F) = Gram m h - (2 * Hs 3 h : F) • Jm m := by
  ext i j
  simp only [K, Gram, Matrix.sub_apply, Matrix.smul_apply, Jm, smul_eq_mul]
  rw [entry_Tf m h hmh hF _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  have e : ((i.1 : ℕ) + 1 = (j.1 : ℕ) + 1 ∧ (i.2 : ℕ) + 1 ≠ (j.2 : ℕ) + 1) ↔
      (i.1 = j.1 ∧ i.2 ≠ j.2) := by
    simp [Fin.ext_iff]
  by_cases hc : i.1 = j.1 ∧ i.2 ≠ j.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.2 hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hc (e.1 h'))), ite_eq_right_of_eq_false _ _ (eq_false hc)]; ring


/-- The reflection `T_R(-1-z) = T_R(z)`, valid over every commutative ring. -/
theorem K_reflect {R : Type*} [CommRing R] (m : ℕ) (z : R) : K m (-1 - z) = K m z := by
  ext i j
  have h1 : Tf m (-1 - z) = fun u k => (-1) ^ (k + 1) * Ds z (-u) k - Hs k (2 * m + u).toNat := by
    funext u k; simp [Tf, Ds_reflect]
  have h2 : Tf m z = fun u k => Ds z u k - Hs k (2 * m + u).toNat := rfl
  simp only [K, h1, h2]
  rw [entry_sub, entry_sub, entry_reflect (fun u k => Ds z u k)]

/-- The interval identity modulo `p`, at the point `-1/6`, with `h = ⌊p/6⌋`. -/
theorem K_mod_p (m p : ℕ) [Fact p.Prime] (hpm : 6 * m + 1 < p) :
    K m (-(6 : ZMod p)⁻¹) = Gram m (p / 6) - (2 * Hs 3 (p / 6) : ZMod p) • Jm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact i.1.elim0
  have hp := (Fact.out : p.Prime)
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hF' : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n hn1 hn2 hn
    rw [ZMod.natCast_eq_zero_iff] at hn
    have := Nat.le_of_dvd hn1 hn
    omega
  have hF : ∀ n : ℕ, 0 < n → n ≤ p / 6 + 3 * m → (n : ZMod p) ≠ 0 :=
    fun n hn1 hn2 => hF' n hn1 (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by exact_mod_cast hF' 6 (by omega) (by omega)
  have key := K_eq_gram (F := ZMod p) m (p / 6) (by omega) hF
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod with hr | hr
  · have hpe : p = 6 * (p / 6) + 1 := by omega
    have e : -(6 : ZMod p)⁻¹ = ((p / 6 : ℕ) : ZMod p) := by
      have h' : (6 : ZMod p) * ((p / 6 : ℕ) : ZMod p) + 1 = 0 := by
        have h0 : ((6 * (p / 6) + 1 : ℕ) : ZMod p) = 0 := by
          rw [← hpe]; exact ZMod.natCast_self p
        push_cast at h0; exact h0
      field_simp; linear_combination -h'
    rw [e, key]
  · have hpe : p = 6 * (p / 6) + 5 := by omega
    have e : -(6 : ZMod p)⁻¹ = -1 - ((p / 6 : ℕ) : ZMod p) := by
      have h' : (6 : ZMod p) * ((p / 6 : ℕ) : ZMod p) + 5 = 0 := by
        have h0 : ((6 * (p / 6) + 5 : ℕ) : ZMod p) = 0 := by
          rw [← hpe]; exact ZMod.natCast_self p
        push_cast at h0; exact h0
      field_simp; linear_combination h'
    rw [e, K_reflect, key]

end NonWolstenholme
