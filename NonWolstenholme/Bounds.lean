/-
The denominator of `det K_m` and its ordinary absolute value.
-/
import NonWolstenholme.Basic

open Finset

namespace NonWolstenholme

/-- The `p`-adic cost of the denominator: `6m ⌊log_p(6m+1)⌋` for `p ≤ 2m`, six times the number
of `1 ≤ a ≤ m` with `p ≤ 2m + a` or `p ≤ 6a + 1` for `2m < p`. -/
def denBound (m p : ℕ) : ℕ :=
  if p ≤ 2 * m then 6 * m * Nat.log p (6 * m + 1)
  else 6 * ((Icc 1 m).filter (fun a => p ≤ 2 * m + a ∨ p ≤ 6 * a + 1)).card

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma pn_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    padicNorm p (∏ i ∈ s, f i) = ∏ i ∈ s, padicNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, padicNorm.mul, ih]

lemma pn_pow (q : ℚ) (n : ℕ) : padicNorm p (q ^ n) = padicNorm p q ^ n := by
  simpa using pn_prod (p := p) (range n) (fun _ => q)

omit hp in
lemma pn_neg_one_pow (n : ℕ) : padicNorm p ((-1 : ℚ) ^ n) = 1 := by
  rcases neg_one_pow_eq_or ℚ n with h | h <;> simp [h]

lemma pn_det_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) (u : n → ℕ)
    (h : ∀ i j, padicNorm p (A i j) ≤ (p : ℚ) ^ (u i + u j)) :
    padicNorm p A.det ≤ (p : ℚ) ^ (2 * ∑ i, u i) := by
  rw [Matrix.det_apply]
  refine padicNorm.sum_le' (fun σ _ => ?_) (by positivity)
  have hs : padicNorm p ((Equiv.Perm.sign σ) • ∏ i, A (σ i) i) = padicNorm p (∏ i, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1, padicNorm.neg]
  rw [hs, pn_prod]
  calc ∏ i, padicNorm p (A (σ i) i) ≤ ∏ i, (p : ℚ) ^ (u (σ i) + u i) :=
        prod_le_prod₀ (fun i _ => padicNorm.nonneg _) (fun i _ => h _ _)
    _ = (p : ℚ) ^ (2 * ∑ i, u i) := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, Equiv.sum_comp σ u, two_mul]

lemma pn_inv_int_le (d : ℤ) (c : ℕ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (c + 1)) :
    padicNorm p ((d : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
  have hp1 : 1 < p := hp.out.one_lt
  have key : ∀ n : ℕ, 0 < n → n < p ^ (c + 1) → padicNorm p ((n : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
    intro n hn hnl
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [padicNorm.eq_zpow_of_ne_zero (inv_ne_zero hn0), padicValRat.inv, neg_neg,
      padicValRat.of_nat]
    have hv : multiplicity p n ≤ c := by
      have h1 : p ^ multiplicity p n ≤ n := Nat.le_of_dvd hn (pow_multiplicity_dvd p n)
      have h2 : p ^ multiplicity p n < p ^ (c + 1) := lt_of_le_of_lt h1 hnl
      have := (Nat.pow_lt_pow_iff_right (by omega)).1 h2
      omega
    rw [zpow_natCast]
    exact pow_le_pow_right₀ (by exact_mod_cast hp1.le) hv
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simp only [Int.natAbs_natCast] at hlt
    have hn : 0 < n := by omega
    simpa only [Int.cast_natCast] using key n hn hlt
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hlt
    have hn : 0 < n := by omega
    simpa only [Int.cast_neg, Int.cast_natCast, inv_neg, padicNorm.neg] using key n hn hlt

end Padic

lemma inv_pos_shift (j : ℕ) :
    Ring.inverse (-(6 : ℚ)⁻¹ + (j : ℚ)) = 6 * (((6 * (j : ℤ) - 1 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (-(6 : ℚ)⁻¹ + j) = (6 * j - 1) / 6 by ring, inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma inv_neg_shift (j : ℕ) :
    Ring.inverse (-(6 : ℚ)⁻¹ - (j : ℚ)) = 6 * (((-(6 * (j : ℤ) + 1) : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (-(6 : ℚ)⁻¹ - j) = (-(6 * j + 1)) / 6 by ring, inv_div]
  push_cast
  rw [div_eq_mul_inv]

section Padic2
variable {p : ℕ} [hp : Fact p.Prime]

lemma pn_six_mul_inv_le (d : ℤ) (c : ℕ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (c + 1)) :
    padicNorm p (6 * (d : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
  rw [padicNorm.mul]
  have h6 : padicNorm p (6 : ℚ) ≤ 1 := by simpa using padicNorm.of_nat (p := p) 6
  have h := pn_inv_int_le d c hd hlt
  calc padicNorm p 6 * padicNorm p ((d : ℚ)⁻¹) ≤ 1 * (p : ℚ) ^ c :=
        mul_le_mul h6 h (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma pn_pow_le (q : ℚ) (k c : ℕ) (h : padicNorm p q ≤ (p : ℚ) ^ c) :
    padicNorm p (q ^ k) ≤ (p : ℚ) ^ (k * c) := by
  rw [pn_pow, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (padicNorm.nonneg _) h _

lemma pn_Ds_le (x : ℤ) (k a c : ℕ) (hx : x.natAbs ≤ a) (h1 : 6 * a + 1 < p ^ (c + 1)) :
    padicNorm p (Ds (-(6 : ℚ)⁻¹) x k) ≤ (p : ℚ) ^ (k * c) := by
  unfold Ds
  split_ifs with h0
  · refine padicNorm.sum_le' (fun j hj => ?_) (by positivity)
    rw [mem_Icc] at hj
    apply pn_pow_le
    rw [inv_pos_shift]
    exact pn_six_mul_inv_le _ c (by omega) (by omega)
  · rw [padicNorm.neg]
    refine padicNorm.sum_le' (fun j hj => ?_) (by positivity)
    rw [mem_range] at hj
    apply pn_pow_le
    rw [inv_neg_shift]
    exact pn_six_mul_inv_le _ c (by omega) (by omega)

lemma pn_Hs_le (k N c : ℕ) (hN : N < p ^ (c + 1)) :
    padicNorm p (Hs k N : ℚ) ≤ (p : ℚ) ^ (k * c) := by
  unfold Hs
  refine padicNorm.sum_le' (fun n hn => ?_) (by positivity)
  rw [mem_Icc] at hn
  apply pn_pow_le
  rw [Ring.inverse_eq_inv]
  have := pn_inv_int_le (p := p) (n : ℤ) c (by omega) (by omega)
  simpa using this

lemma pn_Tf_le (m a c k : ℕ) (x : ℤ) (hx : x.natAbs ≤ a) (h1 : 6 * a + 1 < p ^ (c + 1))
    (h2 : 2 * m + a < p ^ (c + 1)) :
    padicNorm p (Tf m (-(6 : ℚ)⁻¹) x k) ≤ (p : ℚ) ^ (k * c) := by
  unfold Tf
  refine le_trans padicNorm.sub (max_le (pn_Ds_le x k a c hx h1) (pn_Hs_le k _ c ?_))
  omega

lemma pn_coef_le (r s k δ : ℕ) (d : ℤ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (δ + 1)) :
    padicNorm p (coef r s k d : ℚ) ≤ (p : ℚ) ^ ((r + s - k) * δ) := by
  unfold coef
  rw [padicNorm.mul, padicNorm.mul, pn_neg_one_pow, one_mul, Ring.inverse_eq_inv]
  have h1 := padicNorm.of_nat (p := p) ((r + s - k - 1).choose (s - 1))
  have h2 := pn_pow_le _ (r + s - k) δ (pn_inv_int_le (p := p) d δ hd hlt)
  calc _ ≤ 1 * (p : ℚ) ^ ((r + s - k) * δ) := mul_le_mul h1 h2 (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma pn_PF_le (f : ℤ → ℕ → ℚ) (x y : ℤ) (r s : ℕ) (N : ℚ) (hN : 0 ≤ N)
    (h0 : x = y → padicNorm p (f x (r + s)) ≤ N)
    (h1 : x ≠ y → ∀ k ∈ Icc 1 r, padicNorm p (coef r s k (y - x) * f x k) ≤ N)
    (h2 : x ≠ y → ∀ k ∈ Icc 1 s, padicNorm p (coef s r k (x - y) * f y k) ≤ N) :
    padicNorm p (PF f x r y s) ≤ N := by
  unfold PF
  split_ifs with hxy
  · exact h0 hxy
  · exact le_trans padicNorm.nonarchimedean
      (max_le (padicNorm.sum_le' (h1 hxy) hN) (padicNorm.sum_le' (h2 hxy) hN))

lemma pn_entry_le (f : ℤ → ℕ → ℚ) (a r b s : ℕ) (N : ℚ)
    (h : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → padicNorm p (PF f x r y s) ≤ N) :
    padicNorm p (entry f a r b s) ≤ N := by
  unfold entry
  have e1 := h a b (Or.inl rfl) (Or.inl rfl)
  have e2 := h (-a) b (Or.inr rfl) (Or.inl rfl)
  have e3 := h a (-b) (Or.inl rfl) (Or.inr rfl)
  have e4 := h (-a) (-b) (Or.inr rfl) (Or.inr rfl)
  refine le_trans padicNorm.sub (max_le (le_trans padicNorm.sub (max_le
    (le_trans padicNorm.nonarchimedean (max_le e1 ?_)) ?_)) ?_)
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e2
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e3
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e4

lemma pn_entry_Kq (m : ℕ) (c : ℕ → ℕ) (δ : ℕ)
    (hc : ∀ a, 1 ≤ a → a ≤ m → 6 * a + 1 < p ^ (c a + 1) ∧ 2 * m + a < p ^ (c a + 1))
    (hδ : 2 * m < p ^ (δ + 1)) (hcomp : δ = 0 ∨ ∀ a, c a = δ) (a r b s : ℕ)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    padicNorm p (entry (Tf m (-(6 : ℚ)⁻¹)) a r b s) ≤ (p : ℚ) ^ (r * c a + s * c b) := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  apply pn_entry_le
  intro x y hx hy
  apply pn_PF_le _ _ _ _ _ _ (by positivity)
  · intro hxy
    have hab : a = b := by omega
    subst hab
    have := pn_Tf_le (p := p) m a (c a) (r + s) x (by omega) (hc a ha1 ham).1 (hc a ha1 ham).2
    rwa [add_mul] at this
  · intro hxy k hk
    rw [mem_Icc] at hk
    rw [padicNorm.mul]
    have e1 := pn_coef_le (p := p) r s k δ (y - x) (by omega) (by omega)
    have e2 := pn_Tf_le (p := p) m a (c a) k x (by omega) (hc a ha1 ham).1 (hc a ha1 ham).2
    calc _ ≤ (p : ℚ) ^ ((r + s - k) * δ) * (p : ℚ) ^ (k * c a) :=
          mul_le_mul e1 e2 (padicNorm.nonneg _) (by positivity)
      _ = (p : ℚ) ^ ((r + s - k) * δ + k * c a) := (pow_add _ _ _).symm
      _ ≤ _ := by
          apply pow_le_pow_right₀ hp1
          rcases hcomp with h | h
          · subst h
            have : k * c a ≤ r * c a := Nat.mul_le_mul_right _ hk.2
            omega
          · rw [h a, h b, ← add_mul (r + s - k) k δ, Nat.sub_add_cancel (by omega)]
            apply le_of_eq; ring
  · intro hxy k hk
    rw [mem_Icc] at hk
    rw [padicNorm.mul]
    have e1 := pn_coef_le (p := p) s r k δ (x - y) (by omega) (by omega)
    have e2 := pn_Tf_le (p := p) m b (c b) k y (by omega) (hc b hb1 hbm).1 (hc b hb1 hbm).2
    calc _ ≤ (p : ℚ) ^ ((s + r - k) * δ) * (p : ℚ) ^ (k * c b) :=
          mul_le_mul e1 e2 (padicNorm.nonneg _) (by positivity)
      _ = (p : ℚ) ^ ((s + r - k) * δ + k * c b) := (pow_add _ _ _).symm
      _ ≤ _ := by
          apply pow_le_pow_right₀ hp1
          rcases hcomp with h | h
          · subst h
            have : k * c b ≤ s * c b := Nat.mul_le_mul_right _ hk.2
            omega
          · rw [h a, h b, ← add_mul (s + r - k) k δ, Nat.sub_add_cancel (by omega)]
            apply le_of_eq; ring

end Padic2

lemma pn_det_Kq_general (m p : ℕ) [Fact p.Prime] (c : ℕ → ℕ) (δ : ℕ)
    (hc : ∀ a, 1 ≤ a → a ≤ m → 6 * a + 1 < p ^ (c a + 1) ∧ 2 * m + a < p ^ (c a + 1))
    (hδ : 2 * m < p ^ (δ + 1)) (hcomp : δ = 0 ∨ ∀ a, c a = δ) :
    padicNorm p (Kq m).det ≤ (p : ℚ) ^ (6 * ∑ a ∈ Icc 1 m, c a) := by
  have h := pn_det_le (p := p) (Kq m) (fun i => ((i.2 : ℕ) + 1) * c ((i.1 : ℕ) + 1))
    (fun i j => pn_entry_Kq m c δ hc hδ hcomp _ _ _ _ (by omega) (by omega) (by omega)
      (by omega))
  have hs : 2 * ∑ i : Idx m, ((i.2 : ℕ) + 1) * c ((i.1 : ℕ) + 1) = 6 * ∑ a ∈ Icc 1 m, c a := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    rw [Fin.sum_univ_eq_sum_range (fun a => (0 + 1) * c (a + 1) + (1 + 1) * c (a + 1)) m,
      ← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' (fun a => (0 + 1) * c a + (1 + 1) * c a) 0 m 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [hs] at h
  exact h

theorem padicNorm_det_Kq_le (m p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    padicNorm p (Kq m).det ≤ (p : ℚ) ^ (denBound m p) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  unfold denBound
  split_ifs with hpm
  · have he : 6 * m + 1 < p ^ (Nat.log p (6 * m + 1) + 1) := Nat.lt_pow_succ_log_self hp1 _
    refine le_trans (pn_det_Kq_general m p (fun _ => Nat.log p (6 * m + 1))
      (Nat.log p (6 * m + 1)) (fun a _ ha => ⟨by omega, by omega⟩) (by omega)
      (Or.inr fun _ => rfl)) (le_of_eq ?_)
    simp only [sum_const, Nat.card_Icc, smul_eq_mul, add_tsub_cancel_right]
    ring
  · rw [not_le] at hpm
    refine le_trans (pn_det_Kq_general m p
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

lemma abs_inv_int_le (d : ℤ) : |(d : ℚ)⁻¹| ≤ 1 := by
  rcases eq_or_ne d 0 with h | h
  · simp [h]
  · rw [abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs h

lemma abs_six_mul_inv_pow_le (d : ℤ) (k : ℕ) (hk : k ≤ 4) : |(6 * (d : ℚ)⁻¹) ^ k| ≤ 1296 := by
  rw [abs_pow, abs_mul]
  have h1 : |(6 : ℚ)| * |(d : ℚ)⁻¹| ≤ 6 := by
    have := abs_inv_int_le d
    rw [abs_of_pos (by norm_num : (0 : ℚ) < 6)]
    linarith
  calc (|(6 : ℚ)| * |(d : ℚ)⁻¹|) ^ k ≤ 6 ^ k := pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ 6 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
    _ = 1296 := by norm_num

lemma abs_Ds_le (x : ℤ) (k m : ℕ) (hk : k ≤ 4) (hx : x.natAbs ≤ m) :
    |Ds (-(6 : ℚ)⁻¹) x k| ≤ 1296 * m := by
  unfold Ds
  split_ifs with h0
  · refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ 1296 (fun j _ => ?_)) ?_
    · rw [inv_pos_shift]; exact abs_six_mul_inv_pow_le _ k hk
    · rw [Nat.card_Icc, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (by omega : x.toNat + 1 - 1 ≤ m)
  · rw [abs_neg]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ 1296 (fun j _ => ?_)) ?_
    · rw [inv_neg_shift]; exact abs_six_mul_inv_pow_le _ k hk
    · rw [card_range, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (by omega : (-x).toNat ≤ m)

lemma abs_Hs_le (k N : ℕ) : |(Hs k N : ℚ)| ≤ N := by
  unfold Hs
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_card_nsmul _ _ 1 (fun n _ => ?_)) ?_
  · rw [abs_pow, Ring.inverse_eq_inv]
    apply pow_le_one₀ (abs_nonneg _)
    simpa using abs_inv_int_le (n : ℤ)
  · simp

lemma abs_Tf_le (m k : ℕ) (x : ℤ) (hk : k ≤ 4) (hx : x.natAbs ≤ m) :
    |Tf m (-(6 : ℚ)⁻¹) x k| ≤ 1299 * m := by
  unfold Tf
  refine le_trans (abs_sub _ _) ?_
  have h1 := abs_Ds_le x k m hk hx
  have h2 := abs_Hs_le k (2 * m + x).toNat
  have h3 : (((2 * m + x).toNat : ℕ) : ℚ) ≤ 3 * m := by exact_mod_cast (by omega : (2 * m + x).toNat ≤ 3 * m)
  linarith

lemma choose_le_two (n j : ℕ) (hn : n ≤ 2) : n.choose j ≤ 2 := by
  interval_cases n <;> rcases j with _ | _ | _ | j <;> simp [Nat.choose]

lemma abs_coef_le (r s k : ℕ) (d : ℤ) (h : r + s - k - 1 ≤ 2) : |(coef r s k d : ℚ)| ≤ 2 := by
  unfold coef
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Ring.inverse_eq_inv]
  have h1 : |(((r + s - k - 1).choose (s - 1) : ℕ) : ℚ)| ≤ 2 := by
    rw [Nat.abs_cast]; exact_mod_cast choose_le_two _ _ h
  have h2 : |(d : ℚ)⁻¹| ^ (r + s - k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_inv_int_le d)
  nlinarith [abs_nonneg ((((r + s - k - 1).choose (s - 1) : ℕ) : ℚ)), abs_nonneg ((d : ℚ)⁻¹),
    pow_nonneg (abs_nonneg ((d : ℚ)⁻¹)) (r + s - k)]

lemma abs_PF_le (f : ℤ → ℕ → ℚ) (x y : ℤ) (r s : ℕ) (M : ℚ) (hr : r ≤ 2) (hs : s ≤ 2)
    (hf : ∀ u k, (u = x ∨ u = y) → k ≤ 4 → |f u k| ≤ M) :
    |PF f x r y s| ≤ 8 * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf x 0 (Or.inl rfl) (by norm_num))
  have hsum : ∀ (r s : ℕ) (u v : ℤ), r ≤ 2 → s ≤ 2 → (u = x ∨ u = y) →
      |∑ k ∈ Icc 1 r, coef r s k (v - u) * f u k| ≤ 4 * M := by
    intro r s u v hr hs hu
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ (2 * M) (fun k hk => ?_)) ?_
    · rw [mem_Icc] at hk
      rw [abs_mul]
      have h1 := abs_coef_le r s k (v - u) (by omega)
      have h2 := hf u k hu (by omega)
      nlinarith [abs_nonneg (coef r s k (v - u) : ℚ), abs_nonneg (f u k)]
    · rw [Nat.card_Icc, nsmul_eq_mul]
      have : ((r + 1 - 1 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast (by omega : r + 1 - 1 ≤ 2)
      nlinarith
  unfold PF
  split_ifs with hxy
  · have := hf x (r + s) (Or.inl rfl) (by omega)
    linarith
  · refine le_trans (abs_add_le _ _) ?_
    have h1 := hsum r s x y hr hs (Or.inl rfl)
    have h2 := hsum s r y x hs hr (Or.inr rfl)
    linarith

lemma abs_four_le (A B C D : ℚ) : |A + B - C - D| ≤ |A| + |B| + |C| + |D| := by
  have h1 := abs_sub A B
  have h2 := abs_sub (A + B - C) D
  have h3 := abs_sub (A + B) C
  have h4 := abs_add_le A B
  linarith

lemma abs_sign_mul (n : ℕ) (q : ℚ) : |(-1 : ℚ) ^ n * q| = |q| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma abs_entry_le (f : ℤ → ℕ → ℚ) (a r b s : ℕ) (N : ℚ)
    (h : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → |PF f x r y s| ≤ N) :
    |entry f a r b s| ≤ 4 * N := by
  have e1 := h a b (Or.inl rfl) (Or.inl rfl)
  have e2 := h (-a) b (Or.inr rfl) (Or.inl rfl)
  have e3 := h a (-b) (Or.inl rfl) (Or.inr rfl)
  have e4 := h (-a) (-b) (Or.inr rfl) (Or.inr rfl)
  have := abs_four_le (PF f a r b s) ((-1 : ℚ) ^ r * PF f (-a) r b s)
    ((-1 : ℚ) ^ s * PF f a r (-b) s) ((-1 : ℚ) ^ (r + s) * PF f (-a) r (-b) s)
  rw [abs_sign_mul, abs_sign_mul, abs_sign_mul] at this
  unfold entry
  linarith

lemma abs_Kq_entry_le (m : ℕ) (i j : Idx m) : |Kq m i j| ≤ 64000 * m := by
  have hM := abs_entry_le (Tf m (-(6 : ℚ)⁻¹)) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((j.1 : ℕ) + 1)
    ((j.2 : ℕ) + 1) (8 * (1299 * m)) (fun x y hx hy => abs_PF_le _ x y _ _ _ (by omega)
      (by omega) (fun u k hu hk => abs_Tf_le m k u hk (by omega)))
  have : (0 : ℚ) ≤ m := by positivity
  change |entry (Tf m (-(6 : ℚ)⁻¹)) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((j.1 : ℕ) + 1)
    ((j.2 : ℕ) + 1)| ≤ _
  linarith

theorem abs_det_Kq_le (m : ℕ) (hm : 1 ≤ m) :
    |(Kq m).det| ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) * (64000 * m) ^ (2 * m) := by
  have h := Matrix.det_le (A := Kq m) (abv := AbsoluteValue.abs) (x := 64000 * (m : ℚ))
    (fun i j => abs_Kq_entry_le m i j)
  have hc : Fintype.card (Idx m) = 2 * m := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hc, nsmul_eq_mul] at h
  have hf : (((2 * m).factorial : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) := by
    exact_mod_cast Nat.factorial_le_pow _
  calc |(Kq m).det| = AbsoluteValue.abs (Kq m).det := rfl
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

end NonWolstenholme
