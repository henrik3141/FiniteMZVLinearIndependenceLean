/-
Lemma 5.1 of the note: a lower bound for the valuation of every minor of `M_m` at every prime.

With `ℓ = Nat.log p (4m+1)` every entry `(a,r),(b,s)` of `M_m` has `p`-adic norm at most
`p^{(r+s+2)ℓ + v_p(N₀)}`: inverse differences of poles have norm at most `p^ℓ`, a partial fraction
coefficient of order `k` in a product of total order `ρ` has norm at most `p^{(ρ-k)ℓ}`, and the
terms of `D_{u,k}(-1/d)` have norm at most `p^{kℓ}`. The determinant bound with row weights `rℓ`
and column weights `(s+2)ℓ + v_p(N₀)` then gives the lemma.
-/
import LinIndep.Defs
import NonWolstenholme.Bounds

open Finset

namespace LinIndep

open NonWolstenholme

namespace SmallPrimesAux

variable {p : ℕ} [hp : Fact p.Prime]

lemma one_le_p : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le

lemma pn_mul_le {x y : ℚ} {a b : ℕ} (hx : padicNorm p x ≤ (p : ℚ) ^ a)
    (hy : padicNorm p y ≤ (p : ℚ) ^ b) : padicNorm p (x * y) ≤ (p : ℚ) ^ (a + b) := by
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (by positivity)

lemma pn_mono {x : ℚ} {a b : ℕ} (hx : padicNorm p x ≤ (p : ℚ) ^ a) (hab : a ≤ b) :
    padicNorm p x ≤ (p : ℚ) ^ b :=
  hx.trans (pow_le_pow_right₀ one_le_p hab)

lemma pn_inv_nat (N : ℕ) (hN : 0 < N) :
    padicNorm p ((N : ℚ)⁻¹) = (p : ℚ) ^ padicValNat p N := by
  have hn0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [padicNorm.eq_zpow_of_ne_zero (inv_ne_zero hn0), padicValRat.inv, neg_neg,
    padicValRat.of_nat, zpow_natCast, Nat.padicValNat_def]

lemma pn_scaled (q c : ℚ) (N : ℕ) (hN : 0 < N) (h : ∃ z : ℤ, c * q * N = z) :
    padicNorm p (c * q) ≤ (p : ℚ) ^ padicValNat p N := by
  obtain ⟨z, hz⟩ := h
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : c * q = (z : ℚ) * (N : ℚ)⁻¹ := by
    rw [← hz, mul_assoc, mul_inv_cancel₀ hN', mul_one]
  rw [e, padicNorm.mul, pn_inv_nat N hN]
  calc padicNorm p (z : ℚ) * (p : ℚ) ^ padicValNat p N ≤ 1 * (p : ℚ) ^ padicValNat p N :=
        mul_le_mul_of_nonneg_right (padicNorm.of_int z) (by positivity)
    _ = _ := one_mul _

/-! ### The terms of `D_{u,k}(-1/c)` -/

lemma inv_add_shift (c : ℕ) (hc : 0 < c) (j : ℕ) :
    Ring.inverse (-(1 / (c : ℚ)) + (j : ℚ)) = c * (((((c * j : ℕ) : ℤ) - 1 : ℤ)) : ℚ)⁻¹ := by
  have hc' : (c : ℚ) ≠ 0 := by positivity
  rw [Ring.inverse_eq_inv, show (-(1 / (c : ℚ)) + j) = (c * j - 1) / c by field_simp; ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma inv_sub_shift (c : ℕ) (hc : 0 < c) (j : ℕ) :
    Ring.inverse (-(1 / (c : ℚ)) - (j : ℚ)) = c * (((-(((c * j : ℕ) : ℤ) + 1)) : ℤ) : ℚ)⁻¹ := by
  have hc' : (c : ℚ) ≠ 0 := by positivity
  rw [Ring.inverse_eq_inv, show (-(1 / (c : ℚ)) - j) = (-(c * j + 1)) / c by field_simp; ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma pn_cinv_le (c : ℕ) (d : ℤ) (ℓ : ℕ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (ℓ + 1)) :
    padicNorm p ((c : ℚ) * (d : ℚ)⁻¹) ≤ (p : ℚ) ^ ℓ := by
  rw [padicNorm.mul]
  calc padicNorm p (c : ℚ) * padicNorm p ((d : ℚ)⁻¹) ≤ 1 * (p : ℚ) ^ ℓ :=
        mul_le_mul (padicNorm.of_nat c) (pn_inv_int_le d ℓ hd hlt) (padicNorm.nonneg _)
          zero_le_one
    _ = _ := one_mul _

lemma pn_Ds_gen (c : ℕ) (hc1 : 2 ≤ c) (hc4 : c ≤ 4) (m ℓ : ℕ) (hℓ : 4 * m + 1 < p ^ (ℓ + 1))
    (x : ℤ) (hx : x.natAbs ≤ m) (k : ℕ) :
    padicNorm p (Ds (-(1 / (c : ℚ))) x k) ≤ (p : ℚ) ^ (k * ℓ) := by
  unfold Ds
  split_ifs with h0
  · refine padicNorm.sum_le' (fun j hj => ?_) (by positivity)
    rw [mem_Icc] at hj
    have hcj : c * j ≤ 4 * m := Nat.mul_le_mul hc4 (by omega)
    have hcj1 : 2 * 1 ≤ c * j := Nat.mul_le_mul hc1 hj.1
    apply pn_pow_le
    rw [inv_add_shift c (by omega)]
    generalize c * j = e at hcj hcj1 ⊢
    refine pn_cinv_le c _ ℓ ?_ ?_ <;> omega
  · rw [padicNorm.neg]
    refine padicNorm.sum_le' (fun j hj => ?_) (by positivity)
    rw [mem_range] at hj
    have hcj : c * j ≤ 4 * m := Nat.mul_le_mul hc4 (by omega)
    apply pn_pow_le
    rw [inv_sub_shift c (by omega)]
    generalize c * j = e at hcj ⊢
    refine pn_cinv_le c _ ℓ ?_ ?_ <;> omega

/-- `f u k = D_{u,k}(-1/3) - D_{u,k}(-1/4)` has norm at most `p^{kℓ}`. -/
lemma pn_f_le (m ℓ : ℕ) (hℓ : 4 * m + 1 < p ^ (ℓ + 1)) :
    ∀ u : ℤ, u.natAbs ≤ m → ∀ k, padicNorm p (Ds (-(1 / 3 : ℚ)) u k - Ds (-(1 / 4 : ℚ)) u k)
      ≤ (p : ℚ) ^ (k * ℓ + 0) := by
  intro u hu k
  have h3 := pn_Ds_gen (p := p) 3 (by norm_num) (by norm_num) m ℓ hℓ u hu k
  have h4 := pn_Ds_gen (p := p) 4 (by norm_num) (by norm_num) m ℓ hℓ u hu k
  rw [Nat.cast_ofNat] at h3 h4
  rw [add_zero]
  exact padicNorm.sub.trans (max_le h3 h4)

/-! ### Partial fractions -/

lemma pn_PF_graded (g : ℤ → ℕ → ℚ) (m ℓ C : ℕ) (hℓ : 2 * m < p ^ (ℓ + 1))
    (hg : ∀ u : ℤ, u.natAbs ≤ m → ∀ k, padicNorm p (g u k) ≤ (p : ℚ) ^ (k * ℓ + C))
    (x y : ℤ) (hx : x.natAbs ≤ m) (hy : y.natAbs ≤ m) (r s : ℕ) :
    padicNorm p (PF g x r y s) ≤ (p : ℚ) ^ ((r + s) * ℓ + C) := by
  apply pn_PF_le _ _ _ _ _ _ (by positivity)
  · intro _
    exact hg x hx (r + s)
  · intro hxy k hk
    rw [mem_Icc] at hk
    have e := pn_mul_le (pn_coef_le (p := p) r s k ℓ (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
      (by omega)) (hg x hx k)
    refine e.trans (le_of_eq ?_)
    congr 1
    rw [← add_assoc, ← add_mul, Nat.sub_add_cancel (by omega)]
  · intro hxy k hk
    rw [mem_Icc] at hk
    have e := pn_mul_le (pn_coef_le (p := p) s r k ℓ (x - y) (sub_ne_zero.mpr hxy)
      (by omega)) (hg y hy k)
    refine e.trans (le_of_eq ?_)
    congr 1
    rw [← add_assoc, ← add_mul, Nat.sub_add_cancel (by omega), add_comm s r]

lemma pn_entry_graded (g : ℤ → ℕ → ℚ) (m ℓ C : ℕ) (hℓ : 2 * m < p ^ (ℓ + 1))
    (hg : ∀ u : ℤ, u.natAbs ≤ m → ∀ k, padicNorm p (g u k) ≤ (p : ℚ) ^ (k * ℓ + C))
    (a r b s : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    padicNorm p (entry g a r b s) ≤ (p : ℚ) ^ ((r + s) * ℓ + C) :=
  pn_entry_le g a r b s _ (fun x y hx hy =>
    pn_PF_graded g m ℓ C hℓ hg x y (by omega) (by omega) r s)

lemma natAbs_le_of_mem_poles {m : ℕ} {z : ℤ} (hz : z ∈ poles m) : z.natAbs ≤ m := by
  unfold poles at hz
  rw [mem_erase, mem_Icc] at hz
  omega

lemma pn_Umul_graded (g : ℤ → ℕ → ℚ) (m ℓ C : ℕ) (hℓ : 2 * m < p ^ (ℓ + 1))
    (hg : ∀ u : ℤ, u.natAbs ≤ m → ∀ k, padicNorm p (g u k) ≤ (p : ℚ) ^ (k * ℓ + C)) :
    ∀ u : ℤ, u.natAbs ≤ m → ∀ k,
      padicNorm p (Umul m g u k) ≤ (p : ℚ) ^ (k * ℓ + (2 * ℓ + C)) := by
  intro u hu k
  unfold Umul
  refine padicNorm.sum_le' (fun z hz => ?_) (by positivity)
  refine (pn_PF_graded g m ℓ C hℓ hg u z hu (natAbs_le_of_mem_poles hz) k 2).trans
    (le_of_eq ?_)
  congr 1
  ring

/-! ### `λ_b` and `μ_b` -/

lemma pn_inv_diff_le {m ℓ : ℕ} (hℓ : 2 * m < p ^ (ℓ + 1)) {b z : ℤ} (hb : b.natAbs ≤ m)
    (hz : z ∈ (poles m).erase b) :
    padicNorm p (Ring.inverse ((z - b : ℤ) : ℚ)) ≤ (p : ℚ) ^ ℓ := by
  rw [mem_erase] at hz
  have hz' := natAbs_le_of_mem_poles hz.2
  rw [Ring.inverse_eq_inv]
  exact pn_inv_int_le _ ℓ (sub_ne_zero.mpr hz.1) (by omega)

lemma pn_lam_le {m ℓ : ℕ} (hℓ : 2 * m < p ^ (ℓ + 1)) {b : ℤ} (hb : b.natAbs ≤ m) :
    padicNorm p (lam m b : ℚ) ≤ (p : ℚ) ^ (2 * ℓ) := by
  unfold lam
  exact padicNorm.sum_le' (fun z hz => pn_pow_le _ 2 ℓ (pn_inv_diff_le hℓ hb hz))
    (by positivity)

lemma pn_mu_le {m ℓ : ℕ} (hℓ : 2 * m < p ^ (ℓ + 1)) {b : ℤ} (hb : b.natAbs ≤ m) :
    padicNorm p (mu m b : ℚ) ≤ (p : ℚ) ^ (3 * ℓ) := by
  unfold mu
  have h2 : padicNorm p (-2 : ℚ) ≤ (p : ℚ) ^ 0 := by
    rw [padicNorm.neg, pow_zero]
    simpa using padicNorm.of_nat (p := p) 2
  have hs : padicNorm p (∑ z ∈ (poles m).erase b, Ring.inverse ((z - b : ℤ) : ℚ) ^ 3)
      ≤ (p : ℚ) ^ (3 * ℓ) :=
    padicNorm.sum_le' (fun z hz => pn_pow_le _ 3 ℓ (pn_inv_diff_le hℓ hb hz)) (by positivity)
  simpa using pn_mul_le h2 hs

/-! ### The entries of `M_m` -/

lemma pn_ent_le (m ℓ v : ℕ) (hℓ : 4 * m + 1 < p ^ (ℓ + 1)) (α : ℚ)
    (hα : padicNorm p (15 * α) ≤ (p : ℚ) ^ v) (a r b s : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    padicNorm p (ent m α (fun u k => Ds (-(1 / 3 : ℚ)) u k - Ds (-(1 / 4 : ℚ)) u k) a r b s)
      ≤ (p : ℚ) ^ (r * ℓ + ((s + 2) * ℓ + v)) := by
  have h2 : 2 * m < p ^ (ℓ + 1) := by omega
  have hf := pn_f_le (p := p) m ℓ hℓ
  have hU := pn_Umul_graded _ m ℓ 0 h2 hf
  have hb' : ((b : ℤ)).natAbs ≤ m := by omega
  unfold ent
  refine padicNorm.sub.trans (max_le (padicNorm.sub.trans (max_le ?_ ?_)) ?_)
  · refine pn_mono (pn_entry_graded _ m ℓ _ h2 hU a r b s ha hb) ?_
    have : (r + s) * ℓ + (2 * ℓ + 0) = r * ℓ + (s + 2) * ℓ := by ring
    omega
  · have hl : padicNorm p (lam m (b : ℤ) + 15 * α) ≤ (p : ℚ) ^ (2 * ℓ + v) :=
      padicNorm.nonarchimedean.trans (max_le (pn_mono (pn_lam_le h2 hb') (by omega))
        (pn_mono hα (by omega)))
    refine pn_mono (pn_mul_le hl (pn_entry_graded _ m ℓ 0 h2 hf a r b s ha hb)) ?_
    have : 2 * ℓ + v + ((r + s) * ℓ + 0) = r * ℓ + ((s + 2) * ℓ + v) := by ring
    omega
  · split_ifs with hs
    · subst hs
      refine pn_mono (pn_mul_le (pn_mu_le h2 hb')
        (pn_entry_graded _ m ℓ 0 h2 hf a r b 1 ha hb)) ?_
      have : 3 * ℓ + ((r + 1) * ℓ + 0) = r * ℓ + (2 + 2) * ℓ := by ring
      omega
    · rw [padicNorm.zero]
      positivity

lemma pn_Mq_le (m ℓ v : ℕ) (hℓ : 4 * m + 1 < p ^ (ℓ + 1)) (α β : ℚ)
    (hα : padicNorm p (15 * α) ≤ (p : ℚ) ^ v) (hβ : padicNorm p (150 * β) ≤ (p : ℚ) ^ v)
    (i j : Idx m) :
    padicNorm p (Mq m α β i j)
      ≤ (p : ℚ) ^ (((i.2 : ℕ) + 1) * ℓ + ((((j.2 : ℕ) + 1) + 2) * ℓ + v)) := by
  show padicNorm p (ent m α (fun u k => Ds (-(1 / 3 : ℚ)) u k - Ds (-(1 / 4 : ℚ)) u k)
    ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) + 150 * β * Jr m i j) ≤ _
  refine padicNorm.nonarchimedean.trans
    (max_le (pn_ent_le m ℓ v hℓ α hα _ _ _ _ (by omega) (by omega)) ?_)
  unfold Jr
  split_ifs
  · rw [mul_one]
    exact pn_mono hβ (by omega)
  · rw [mul_zero, padicNorm.zero]
    positivity

/-! ### The determinant -/

lemma pn_det_le2 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) (u w : n → ℕ)
    (h : ∀ i j, padicNorm p (A i j) ≤ (p : ℚ) ^ (u i + w j)) :
    padicNorm p A.det ≤ (p : ℚ) ^ (∑ i, u i + ∑ i, w i) := by
  rw [Matrix.det_apply]
  refine padicNorm.sum_le' (fun σ _ => ?_) (by positivity)
  have hs : padicNorm p ((Equiv.Perm.sign σ) • ∏ i, A (σ i) i)
      = padicNorm p (∏ i, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1, padicNorm.neg]
  rw [hs, pn_prod]
  calc ∏ i, padicNorm p (A (σ i) i) ≤ ∏ i, (p : ℚ) ^ (u (σ i) + w i) :=
        prod_le_prod₀ (fun i _ => padicNorm.nonneg _) (fun i _ => h _ _)
    _ = (p : ℚ) ^ (∑ i, u i + ∑ i, w i) := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, Equiv.sum_comp σ u]

lemma sum_comp_inj_le {n : ℕ} {ι : Type*} [Fintype ι] (I : Fin n → ι)
    (hI : Function.Injective I) (g : ι → ℕ) : ∑ k, g (I k) ≤ ∑ i, g i := by
  classical
  calc ∑ k, g (I k) = ∑ x ∈ univ.map ⟨I, hI⟩, g x := (sum_map univ ⟨I, hI⟩ g).symm
    _ ≤ ∑ i, g i := sum_le_sum_of_subset (subset_univ _)

lemma sum_rows (m ℓ : ℕ) : ∑ i : Idx m, ((i.2 : ℕ) + 1) * ℓ = 3 * m * ℓ := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

lemma sum_cols (m ℓ v : ℕ) :
    ∑ j : Idx m, ((((j.2 : ℕ) + 1) + 2) * ℓ + v) = 7 * m * ℓ + 2 * m * v := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

end SmallPrimesAux

open SmallPrimesAux in
theorem minor_small (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (α β : ℚ) (N0 : ℕ) (hN0 : 0 < N0)
    (hα : ∃ z : ℤ, 15 * α * N0 = z) (hβ : ∃ z : ℤ, 150 * β * N0 = z)
    {n : ℕ} (I J : Fin n → Idx m) (hI : Function.Injective I) (hJ : Function.Injective J) :
    padicNorm p ((Mq m α β).submatrix I J).det
      ≤ (p : ℚ) ^ (10 * m * Nat.log p (4 * m + 1) + 2 * m * padicValNat p N0) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hℓ : 4 * m + 1 < p ^ (Nat.log p (4 * m + 1) + 1) := Nat.lt_pow_succ_log_self hp1 _
  have hα' := pn_scaled (p := p) α 15 N0 hN0 hα
  have hβ' := pn_scaled (p := p) β 150 N0 hN0 hβ
  have h := pn_det_le2 (p := p) ((Mq m α β).submatrix I J)
    (fun k => (((I k).2 : ℕ) + 1) * Nat.log p (4 * m + 1))
    (fun l => ((((J l).2 : ℕ) + 1) + 2) * Nat.log p (4 * m + 1) + padicValNat p N0)
    (fun k l => pn_Mq_le m _ _ hℓ α β hα' hβ' (I k) (J l))
  refine h.trans (pow_le_pow_right₀ one_le_p ?_)
  have h1 := sum_comp_inj_le I hI (fun i : Idx m => ((i.2 : ℕ) + 1) * Nat.log p (4 * m + 1))
  have h2 := sum_comp_inj_le J hJ
    (fun j : Idx m => (((j.2 : ℕ) + 1) + 2) * Nat.log p (4 * m + 1) + padicValNat p N0)
  rw [sum_rows] at h1
  rw [sum_cols] at h2
  calc _ ≤ 3 * m * Nat.log p (4 * m + 1)
          + (7 * m * Nat.log p (4 * m + 1) + 2 * m * padicValNat p N0) := add_le_add h1 h2
    _ = _ := by ring

end LinIndep
