/-
The size of the minors of `M_m`: their logarithm is `O(m log m)`.
-/
import LinIndep.Defs

open Finset

namespace LinIndep

open NonWolstenholme

namespace ArchimedeanAux

lemma abs_inv_int_le (d : ℤ) : |(d : ℚ)⁻¹| ≤ 1 := by
  rcases eq_or_ne d 0 with h | h
  · simp [h]
  · rw [abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs h

lemma abs_inverse_le_four (q : ℚ) (h : 1 / 4 ≤ |q|) : |Ring.inverse q| ≤ 4 := by
  rw [Ring.inverse_eq_inv, abs_inv]
  have := inv_anti₀ (by norm_num : (0 : ℚ) < 1 / 4) h
  norm_num at this
  exact this

lemma third_shift (j : ℤ) : 1 / 4 ≤ |(-(1 / 3 : ℚ)) + j| := by
  rcases le_or_gt 1 j with h | h
  · have : (1 : ℚ) ≤ j := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith
  · have : (j : ℚ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
    rw [abs_of_neg (by linarith)]
    linarith

lemma quarter_shift (j : ℤ) : 1 / 4 ≤ |(-(1 / 4 : ℚ)) + j| := by
  rcases le_or_gt 1 j with h | h
  · have : (1 : ℚ) ≤ j := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith
  · have : (j : ℚ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
    rw [abs_of_neg (by linarith)]
    linarith

lemma abs_Ds_le (z : ℚ) (hz : ∀ j : ℤ, 1 / 4 ≤ |z + j|) (x : ℤ) (k : ℕ) :
    |Ds z x k| ≤ 4 ^ k * x.natAbs := by
  have hterm : ∀ q : ℚ, 1 / 4 ≤ |q| → |Ring.inverse q ^ k| ≤ 4 ^ k := by
    intro q hq
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_inverse_le_four q hq) k
  unfold Ds
  split_ifs with h0
  · refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ (4 ^ k) (fun j _ => hterm _ ?_)) ?_
    · simpa using hz j
    · rw [Nat.card_Icc, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (by omega : x.toNat + 1 - 1 ≤ x.natAbs)
  · rw [abs_neg]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ (4 ^ k) (fun j _ => hterm _ ?_)) ?_
    · have := hz (-(j : ℤ))
      rwa [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at this
    · rw [card_range, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast (by omega : (-x).toNat ≤ x.natAbs)

lemma abs_f_le (m : ℕ) (v : ℤ) (l : ℕ) (hv : v.natAbs ≤ m) (hl : l ≤ 6) :
    |Ds (-(1 / 3 : ℚ)) v l - Ds (-(1 / 4 : ℚ)) v l| ≤ 8192 * m := by
  have h1 := abs_Ds_le _ third_shift v l
  have h2 := abs_Ds_le _ quarter_shift v l
  have h4 : (4 : ℚ) ^ l ≤ 4096 := by
    calc (4 : ℚ) ^ l ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) hl
      _ = 4096 := by norm_num
  have hv' : (v.natAbs : ℚ) ≤ m := by exact_mod_cast hv
  have h5 : (4 : ℚ) ^ l * v.natAbs ≤ 4096 * m := mul_le_mul h4 hv' (by positivity) (by norm_num)
  refine le_trans (abs_sub _ _) ?_
  linarith

lemma abs_coef_le (r s k : ℕ) (d : ℤ) : |(coef r s k d : ℚ)| ≤ 2 ^ (r + s) := by
  unfold coef
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Ring.inverse_eq_inv]
  have h1 : |(((r + s - k - 1).choose (s - 1) : ℕ) : ℚ)| ≤ 2 ^ (r + s) := by
    rw [Nat.abs_cast]
    have h3 := Nat.choose_le_two_pow (r + s - k - 1) (s - 1)
    have h4 : 2 ^ (r + s - k - 1) ≤ 2 ^ (r + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h3.trans h4
  have h2 : |(d : ℚ)⁻¹| ^ (r + s - k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_inv_int_le d)
  calc _ ≤ 2 ^ (r + s) * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := mul_one _

lemma abs_PF_le (f : ℤ → ℕ → ℚ) (x y : ℤ) (r s : ℕ) (M : ℚ) (hr : r ≤ 4) (hs : s ≤ 4)
    (hf : ∀ u k, (u = x ∨ u = y) → k ≤ r + s → |f u k| ≤ M) :
    |PF f x r y s| ≤ 2048 * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf x 0 (Or.inl rfl) (by omega))
  have hsum : ∀ (r' s' : ℕ) (u v : ℤ), r' ≤ 4 → s' ≤ 4 → r' + s' = r + s → (u = x ∨ u = y) →
      |∑ k ∈ Icc 1 r', coef r' s' k (v - u) * f u k| ≤ 1024 * M := by
    intro r' s' u v hr' hs' hrs hu
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ (256 * M) (fun k hk => ?_)) ?_
    · rw [mem_Icc] at hk
      rw [abs_mul]
      have h1 : |(coef r' s' k (v - u) : ℚ)| ≤ 256 := by
        refine (abs_coef_le r' s' k (v - u)).trans ?_
        calc (2 : ℚ) ^ (r' + s') ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 256 := by norm_num
      have h2 := hf u k hu (by omega)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    · rw [Nat.card_Icc, nsmul_eq_mul]
      have : ((r' + 1 - 1 : ℕ) : ℚ) ≤ 4 := by exact_mod_cast (by omega : r' + 1 - 1 ≤ 4)
      nlinarith
  unfold PF
  split_ifs with hxy
  · have := hf x (r + s) (Or.inl rfl) le_rfl
    linarith
  · refine le_trans (abs_add_le _ _) ?_
    have h1 := hsum r s x y hr hs rfl (Or.inl rfl)
    have h2 := hsum s r y x hs hr (add_comm s r) (Or.inr rfl)
    linarith

lemma card_poles (m : ℕ) : (poles m).card = 2 * m := by
  unfold poles
  rw [card_erase_of_mem (by simp), Int.card_Icc]
  omega

lemma natAbs_le_of_mem_poles {m : ℕ} {z : ℤ} (hz : z ∈ poles m) : z.natAbs ≤ m := by
  unfold poles at hz
  rw [mem_erase, mem_Icc] at hz
  omega

lemma abs_Umul_le (m : ℕ) (f : ℤ → ℕ → ℚ) (M : ℚ)
    (hf : ∀ v l, v.natAbs ≤ m → l ≤ 6 → |f v l| ≤ M) (u : ℤ) (k : ℕ) (hu : u.natAbs ≤ m)
    (hk : k ≤ 4) : |Umul m f u k| ≤ 2 * m * (2048 * M) := by
  unfold Umul
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_card_nsmul _ _ (2048 * M) (fun z hz => ?_)) ?_
  · have hz' := natAbs_le_of_mem_poles hz
    exact abs_PF_le f u z k 2 M hk (by norm_num) (fun v l hv hl => hf v l (by omega) (by omega))
  · rw [card_poles, nsmul_eq_mul]
    push_cast
    exact le_rfl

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

lemma abs_lam_le (m : ℕ) (b : ℤ) : |(lam m b : ℚ)| ≤ 2 * m := by
  unfold lam
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_card_nsmul _ _ 1 (fun z _ => ?_)) ?_
  · rw [abs_pow, Ring.inverse_eq_inv]
    exact pow_le_one₀ (abs_nonneg _) (abs_inv_int_le _)
  · rw [nsmul_eq_mul, mul_one]
    have := card_erase_le (s := poles m) (a := b)
    rw [card_poles] at this
    exact_mod_cast this

lemma abs_mu_le (m : ℕ) (b : ℤ) : |(mu m b : ℚ)| ≤ 4 * m := by
  unfold mu
  rw [abs_mul, abs_neg, abs_two]
  have h : |∑ z ∈ (poles m).erase b, Ring.inverse (((z - b : ℤ)) : ℚ) ^ 3| ≤ 2 * m := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ 1 (fun z _ => ?_)) ?_
    · rw [abs_pow, Ring.inverse_eq_inv]
      exact pow_le_one₀ (abs_nonneg _) (abs_inv_int_le _)
    · rw [nsmul_eq_mul, mul_one]
      have := card_erase_le (s := poles m) (a := b)
      rw [card_poles] at this
      exact_mod_cast this
  linarith

lemma abs_ent_le (m : ℕ) (hm : 1 ≤ m) (α : ℚ) (f : ℤ → ℕ → ℚ)
    (hf : ∀ v l, v.natAbs ≤ m → l ≤ 6 → |f v l| ≤ 8192 * m) (a r b s : ℕ)
    (ha : a ≤ m) (hb : b ≤ m) (hr : r ≤ 2) (hs : s ≤ 2) :
    |ent m α f a r b s| ≤ 2 ^ 40 * (1 + |α|) * m ^ 2 := by
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hX : |entry (Umul m f) a r b s| ≤ 4 * (2048 * (2 * m * (2048 * (8192 * m)))) :=
    abs_entry_le _ a r b s _ (fun x y hx hy => abs_PF_le _ x y r s _ (by omega) (by omega)
      (fun u k hu hk => abs_Umul_le m f _ hf u k (by omega) (by omega)))
  have hY : ∀ s', s' ≤ 2 → |entry f a r b s'| ≤ 4 * (2048 * (8192 * m)) := fun s' hs' =>
    abs_entry_le _ a r b s' _ (fun x y hx hy => abs_PF_le _ x y r s' _ (by omega) (by omega)
      (fun u k hu hk => hf u k (by omega) (by omega)))
  have hL := abs_lam_le m b
  have hMu := abs_mu_le m b
  have hY0 := hY s hs
  have hY1 := hY 1 (by norm_num)
  have hLY : |(lam m (b : ℤ) + 15 * α) * entry f a r b s| ≤
      (2 * m + 15 * |α|) * (4 * (2048 * (8192 * m))) := by
    rw [abs_mul]
    have : |(lam m (b : ℤ) : ℚ) + 15 * α| ≤ 2 * m + 15 * |α| := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 15)]
      linarith
    exact mul_le_mul this hY0 (abs_nonneg _) (by positivity)
  have hW : |(if s = 2 then (mu m (b : ℤ) : ℚ) * entry f a r b 1 else 0)| ≤
      4 * m * (4 * (2048 * (8192 * m))) := by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul hMu hY1 (abs_nonneg _) (by positivity)
    · rw [abs_zero]
      positivity
  have h3 : ∀ A B C : ℚ, |A - B - C| ≤ |A| + |B| + |C| := by
    intro A B C
    have := abs_sub (A - B) C
    have := abs_sub A B
    linarith
  unfold ent
  refine le_trans (h3 _ _ _) ?_
  have hαm : |α| * m ≤ |α| * m ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg α)
  have hm2 : (0 : ℚ) ≤ m ^ 2 := by positivity
  have hαm2 : 0 ≤ |α| * m ^ 2 := by positivity
  nlinarith

lemma abs_Jr_le (m : ℕ) (i j : Idx m) : |(Jr m i j : ℚ)| ≤ 1 := by
  unfold Jr
  split_ifs <;> simp

lemma abs_Mq_le (α β : ℚ) (m : ℕ) (hm : 1 ≤ m) (i j : Idx m) :
    |Mq m α β i j| ≤ 2 ^ 40 * (1 + |α| + |β|) * m ^ 2 := by
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hent := abs_ent_le m hm α _ (fun v l hv hl => abs_f_le m v l hv hl)
    ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1)
    (by omega) (by omega) (by omega) (by omega)
  have hJ := abs_Jr_le m i j
  have hβJ : |150 * β * (Jr m i j : ℚ)| ≤ 150 * |β| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 150)]
    nlinarith [abs_nonneg β, abs_nonneg (Jr m i j : ℚ)]
  have hm2 : (1 : ℚ) ≤ m ^ 2 := by nlinarith
  have hβm : |β| ≤ |β| * m ^ 2 := le_mul_of_one_le_right (abs_nonneg β) hm2
  simp only [Mq, Mz]
  refine le_trans (abs_add_le _ _) ?_
  nlinarith [abs_nonneg α, abs_nonneg β]

end ArchimedeanAux

open ArchimedeanAux in
theorem minor_abs (α β : ℚ) : ∃ K : ℚ, 1 ≤ K ∧ ∀ m : ℕ, 1 ≤ m → ∀ (n : ℕ) (I J : Fin n → Idx m),
    Function.Injective I → |((Mq m α β).submatrix I J).det| ≤ (K * (m : ℚ) ^ 4) ^ (2 * m) := by
  have hC1 : (1 : ℚ) ≤ 2 ^ 40 * (1 + |α| + |β|) := by
    nlinarith [abs_nonneg α, abs_nonneg β]
  refine ⟨2 * (2 ^ 40 * (1 + |α| + |β|)), by linarith, ?_⟩
  intro m hm n I J hI
  set C : ℚ := 2 ^ 40 * (1 + |α| + |β|) with hC
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hn : n ≤ 2 * m := by
    have := Fintype.card_le_of_injective I hI
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using this
  have hB : ∀ i j, |(Mq m α β).submatrix I J i j| ≤ C * m ^ 2 := fun i j => by
    rw [Matrix.submatrix_apply]
    exact abs_Mq_le α β m hm (I i) (J j)
  have h := Matrix.det_le (A := (Mq m α β).submatrix I J) (abv := AbsoluteValue.abs) hB
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  have hf : ((n.factorial : ℕ) : ℚ) ≤ (2 * m : ℚ) ^ n := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have h2 : n ^ n ≤ (2 * m) ^ n := Nat.pow_le_pow_left hn n
    exact_mod_cast h1.trans h2
  have hbase : 1 ≤ 2 * C * (m : ℚ) ^ 3 := by
    have : (1 : ℚ) ≤ (m : ℚ) ^ 3 := one_le_pow₀ hm1
    nlinarith
  calc |((Mq m α β).submatrix I J).det| = AbsoluteValue.abs ((Mq m α β).submatrix I J).det := rfl
    _ ≤ (n.factorial : ℚ) * (C * m ^ 2) ^ n := h
    _ ≤ (2 * m : ℚ) ^ n * (C * m ^ 2) ^ n := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = (2 * C * (m : ℚ) ^ 3) ^ n := by rw [← mul_pow]; ring
    _ ≤ (2 * C * (m : ℚ) ^ 3) ^ (2 * m) := pow_le_pow_right₀ hbase hn
    _ ≤ (2 * C * (m : ℚ) ^ 4) ^ (2 * m) := by
        apply pow_le_pow_left₀ (by positivity)
        have : (m : ℚ) ^ 3 ≤ (m : ℚ) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
        have hC0 : (0 : ℚ) ≤ 2 * C := by linarith
        exact mul_le_mul_of_nonneg_left this hC0

end LinIndep
