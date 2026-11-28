/-
Two facts of linear algebra over `ℤ_(p)`: the valuation of the determinant of a matrix which is
congruent to a sum of few rank-one terms with controlled denominators, and the existence of a basis
of a sublattice given by divisibility conditions and linear congruences.
-/
import LinIndep.Defs
import NonWolstenholme.RankVal

open Finset Matrix

namespace LinIndep

open NonWolstenholme

namespace LatticeAux

variable {p : ℕ} [Fact p.Prime]

theorem p_ne_zero : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem one_lt_p : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem mem_of_div {q : ℚ} (h : q / p ∈ Zp p) : q ∈ Zp p := by
  have e : q = (p : ℚ) * (q / p) := by field_simp [p_ne_zero (p := p)]
  rw [e]
  exact mul_mem (natCast_mem _ _) h

theorem red_eq_zero_of_div {q : ℚ} (h : q / p ∈ Zp p) :
    red p ⟨q, mem_of_div h⟩ = 0 := by
  have e : (⟨q, mem_of_div h⟩ : Zp p) = (p : Zp p) * ⟨q / p, h⟩ := by
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_natCast]
    field_simp [p_ne_zero (p := p)]
  rw [e, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem div_mem_of_red_eq_zero {q : Zp p} (h : red p q = 0) : (q : ℚ) / p ∈ Zp p := by
  rw [mem_Zp_iff_padicNorm, padicNorm.div, padicNorm.padicNorm_p_of_prime, div_inv_eq_mul]
  have h1 := padicNorm_le_of_red_eq_zero p h
  have h2 : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc padicNorm p (q : ℚ) * p ≤ (p : ℚ)⁻¹ * p := by gcongr
    _ = 1 := inv_mul_cancel₀ (p_ne_zero (p := p))

theorem padicNorm_pow (k : ℕ) : padicNorm p ((p : ℚ) ^ k) = ((p : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

/-- Two Schur complements with diagonal invertible blocks. -/
theorem det_block3 {α : Type*} [Field α] {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (Y : Matrix n n α) (U V : Matrix n κ α) (C : Matrix κ κ α) (a b : κ → α)
    (ha : ∀ ν, a ν ≠ 0) (hb : ∀ ν, b ν ≠ 0) :
    (fromBlocks (fromBlocks Y U 0 (diagonal a)) (fromRows 0 (-C)) (fromCols (-Vᵀ) 0)
        (diagonal b)).det
      = (∏ ν, b ν) * ((∏ ν, a ν) * (Y + U * diagonal (fun ν => (a ν)⁻¹) * C
          * diagonal (fun ν => (b ν)⁻¹) * Vᵀ).det) := by
  let ib : Invertible (diagonal b) :=
    ⟨diagonal (fun ν => (b ν)⁻¹), by simp [diagonal_mul_diagonal, inv_mul_cancel₀ (hb _)],
      by simp [diagonal_mul_diagonal, mul_inv_cancel₀ (hb _)]⟩
  let ia : Invertible (diagonal a) :=
    ⟨diagonal (fun ν => (a ν)⁻¹), by simp [diagonal_mul_diagonal, inv_mul_cancel₀ (ha _)],
      by simp [diagonal_mul_diagonal, mul_inv_cancel₀ (ha _)]⟩
  rw [det_fromBlocks₂₂]
  have e1 : fromBlocks Y U 0 (diagonal a) - fromRows 0 (-C) * ⅟(diagonal b) * fromCols (-Vᵀ) 0
      = fromBlocks Y U (-(C * diagonal (fun ν => (b ν)⁻¹) * Vᵀ)) (diagonal a) := by
    show fromBlocks Y U 0 (diagonal a)
        - fromRows 0 (-C) * diagonal (fun ν => (b ν)⁻¹) * fromCols (-Vᵀ) 0 = _
    rw [fromRows_mul, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Matrix.neg_mul, Matrix.mul_neg]
  rw [e1, det_fromBlocks₂₂, det_diagonal, det_diagonal]
  congr 2
  show (Y - U * diagonal (fun ν => (a ν)⁻¹) * -(C * diagonal _ * Vᵀ)).det = _
  simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]

theorem final_ineq {D : ℚ} {E F : ℕ} {x m : ℤ} (h1 : ((p : ℚ) ^ F)⁻¹ * (((p : ℚ) ^ E)⁻¹ * D) ≤ p ^ x)
    (h2 : ((p : ℚ) ^ F)⁻¹ * (((p : ℚ) ^ E)⁻¹ * D) ≤ 1) (hm : m = max 0 (-x)) :
    D ≤ (p : ℚ) ^ (((F + E : ℕ) : ℤ) - m) := by
  have hp0 : (p : ℚ) ≠ 0 := p_ne_zero
  have key : ((p : ℚ) ^ F)⁻¹ * (((p : ℚ) ^ E)⁻¹ * D) ≤ (p : ℚ) ^ (-m) := by
    rcases le_total 0 (-x) with h | h
    · rw [hm, max_eq_right h, neg_neg]; exact h1
    · rw [hm, max_eq_left h, neg_zero, zpow_zero]; exact h2
  have hD : D = (p : ℚ) ^ F * (p : ℚ) ^ E * (((p : ℚ) ^ F)⁻¹ * (((p : ℚ) ^ E)⁻¹ * D)) := by
    field_simp
  calc D = (p : ℚ) ^ F * (p : ℚ) ^ E * (((p : ℚ) ^ F)⁻¹ * (((p : ℚ) ^ E)⁻¹ * D)) := hD
    _ ≤ (p : ℚ) ^ F * (p : ℚ) ^ E * (p : ℚ) ^ (-m) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (p : ℚ) ^ (((F + E : ℕ) : ℤ) - m) := by
        rw [zpow_sub₀ hp0, zpow_natCast, pow_add, _root_.zpow_neg, div_eq_mul_inv]

theorem form_mul {n : Type*} [Fintype n] (v : n → ℚ) (P T : Matrix n n ℚ) (j : n) :
    ∑ i, v i * (P * T) i j = ∑ l, (∑ i, v i * P i l) * T l j := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem basis_aux {n τ : Type*} [Fintype n] [DecidableEq n] (k : n → ℕ) (L : τ → n → ℚ)
    (hL : ∀ t i, L t i ∈ Zp p) (s : Finset τ) :
    ∃ P : Matrix n n ℚ, (∀ i j, P i j / (p : ℚ) ^ k i ∈ Zp p) ∧
      (∀ t ∈ s, ∀ j, (∑ i, L t i * P i j) / p ∈ Zp p) ∧ P.det ≠ 0 ∧
      (p : ℚ) ^ (-(((∑ i, k i) + s.card : ℕ) : ℤ)) ≤ padicNorm p P.det := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := p_ne_zero
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨diagonal fun i => (p : ℚ) ^ k i, ?_, by simp, ?_, ?_⟩
    · intro i j
      rw [diagonal_apply]
      split_ifs with h
      · subst h; rw [div_self (pow_ne_zero _ hp0)]; exact one_mem _
      · rw [zero_div]; exact zero_mem _
    · rw [det_diagonal]; exact prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hp0
    · rw [det_diagonal, prod_pow_eq_pow_sum, padicNorm_pow, card_empty, add_zero, _root_.zpow_neg,
        zpow_natCast]
  | insert a s ha ih =>
    obtain ⟨P, hP1, hP2, hP3, hP4⟩ := ih
    have hPz : ∀ i j, P i j ∈ Zp p := fun i j => by
      have e : P i j = (p : ℚ) ^ k i * (P i j / (p : ℚ) ^ k i) := by
        field_simp [pow_ne_zero (k i) hp0]
      rw [e]; exact mul_mem (pow_mem (natCast_mem _ _) _) (hP1 i j)
    set ℓ : n → ℚ := fun j => ∑ i, L a i * P i j with hℓdef
    have hℓ : ∀ j, ℓ j ∈ Zp p := fun j => sum_mem fun i _ => mul_mem (hL a i) (hPz i j)
    have hcard : (insert a s).card = s.card + 1 := card_insert_of_notMem ha
    by_cases h0 : ∀ j, red p ⟨ℓ j, hℓ j⟩ = 0
    · refine ⟨P, hP1, ?_, hP3, ?_⟩
      · intro t ht j
        rcases mem_insert.1 ht with h | ht
        · rw [h]; exact div_mem_of_red_eq_zero (h0 j)
        · exact hP2 t ht j
      · refine le_trans ?_ hP4
        apply zpow_le_zpow_right₀ one_lt_p.le
        rw [hcard]; push_cast; omega
    · push Not at h0
      obtain ⟨j₀, hj₀⟩ := h0
      have hn1 : padicNorm p (ℓ j₀) = 1 := padicNorm_eq_one_of_red_ne_zero hj₀
      have hne : ℓ j₀ ≠ 0 := fun h => by rw [h, padicNorm.zero] at hn1; exact zero_ne_one hn1
      have hinv : (ℓ j₀)⁻¹ ∈ Zp p := by
        rw [mem_Zp_iff_padicNorm, ← one_div, padicNorm.div, padicNorm.one, hn1]; norm_num
      set w : n → ℚ := fun j => (if j = j₀ then (p : ℚ) else 0) - ℓ j * (ℓ j₀)⁻¹ with hwdef
      set T : Matrix n n ℚ := 1 + vecMulVec (Pi.single j₀ 1) w with hTdef
      have hT : ∀ l j, T l j = (if l = j then 1 else 0) + (if l = j₀ then w j else 0) := by
        intro l j
        simp [T, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]
      have hw : ∀ j, w j ∈ Zp p := by
        intro j
        refine sub_mem ?_ (mul_mem (hℓ j) hinv)
        split_ifs
        · exact natCast_mem _ _
        · exact zero_mem _
      have hTz : ∀ l j, T l j ∈ Zp p := by
        intro l j
        rw [hT]
        refine add_mem ?_ ?_
        · split_ifs
          · exact one_mem _
          · exact zero_mem _
        · split_ifs
          · exact hw j
          · exact zero_mem _
      have hdetT : T.det = p := by
        rw [hTdef, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single,
          mul_one]
        simp [w, hne]
      refine ⟨P * T, ?_, ?_, ?_, ?_⟩
      · intro i j
        rw [Matrix.mul_apply, sum_div]
        refine sum_mem fun l _ => ?_
        rw [mul_div_right_comm]
        exact mul_mem (hP1 i l) (hTz l j)
      · intro t ht j
        rw [form_mul]
        rcases mem_insert.1 ht with h | ht
        · rw [h]
          have e : ∑ l, ℓ l * T l j = if j = j₀ then p * ℓ j₀ else 0 := by
            simp only [hT, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
              mem_univ, ite_true, w]
            split_ifs with h'
            · subst h'; field_simp; ring
            · field_simp; ring
          show (∑ l, ℓ l * T l j) / p ∈ Zp p
          rw [e]
          split_ifs
          · rw [mul_div_cancel_left₀ _ hp0]; exact hℓ j₀
          · rw [zero_div]; exact zero_mem _
        · rw [sum_div]
          refine sum_mem fun l _ => ?_
          rw [mul_div_right_comm]
          exact mul_mem (hP2 t ht l) (hTz l j)
      · rw [det_mul, hdetT]; exact mul_ne_zero hP3 hp0
      · rw [det_mul, hdetT, padicNorm.mul, padicNorm.padicNorm_p_of_prime, hcard]
        have ex : (-(((∑ i, k i) + (s.card + 1) : ℕ) : ℤ))
            = -(((∑ i, k i) + s.card : ℕ) : ℤ) + (-1) := by push_cast; ring
        rw [ex, zpow_add₀ hp0, _root_.zpow_neg_one]
        exact mul_le_mul_of_nonneg_right hP4 (by positivity)

end LatticeAux

open LatticeAux

/-- If `X = Y + U D₁ C D₂ Vᵀ` with `Y ≡ 0 (mod p)`, `U, V, C` integral and
`D₁ = diag(p^{-e})`, `D₂ = diag(p^{-f})`, then `v_p(det X) ≥ max(0, n - κ) - ∑ (e + f)`. -/
theorem det_lowrank (p : ℕ) [Fact p.Prime] {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (Y : Matrix n n ℚ) (hY : ∀ i j, Y i j / p ∈ Zp p)
    (U V : Matrix n κ ℚ) (hU : ∀ i ν, U i ν ∈ Zp p) (hV : ∀ i ν, V i ν ∈ Zp p)
    (C : Matrix κ κ ℚ) (hC : ∀ ν μ, C ν μ ∈ Zp p) (e f : κ → ℕ) :
    padicNorm p (Y + U * Matrix.diagonal (fun ν => ((p : ℚ) ^ e ν)⁻¹) * C
        * Matrix.diagonal (fun ν => ((p : ℚ) ^ f ν)⁻¹) * Vᵀ).det
      ≤ (p : ℚ) ^ (((∑ ν, (e ν + f ν) : ℕ) : ℤ) - max 0 ((Fintype.card n : ℤ) - Fintype.card κ)) := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := p_ne_zero
  let Yz : Matrix n n (Zp p) := Matrix.of fun i j => ⟨Y i j, mem_of_div (hY i j)⟩
  let Uz : Matrix n κ (Zp p) := Matrix.of fun i ν => ⟨U i ν, hU i ν⟩
  let Vz : Matrix n κ (Zp p) := Matrix.of fun i ν => ⟨V i ν, hV i ν⟩
  let Cz : Matrix κ κ (Zp p) := Matrix.of fun ν μ => ⟨C ν μ, hC ν μ⟩
  let Az : Matrix κ κ (Zp p) := diagonal fun ν => (p : Zp p) ^ e ν
  let Bz : Matrix κ κ (Zp p) := diagonal fun ν => (p : Zp p) ^ f ν
  let Mz : Matrix ((n ⊕ κ) ⊕ κ) ((n ⊕ κ) ⊕ κ) (Zp p) :=
    fromBlocks (fromBlocks Yz Uz 0 Az) (fromRows 0 (-Cz)) (fromCols (-Vzᵀ) 0) Bz
  have hMq : Mz.map (Zp p).subtype = fromBlocks (fromBlocks Y U 0 (diagonal fun ν => (p : ℚ) ^ e ν))
      (fromRows 0 (-C)) (fromCols (-Vᵀ) 0) (diagonal fun ν => (p : ℚ) ^ f ν) := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [Mz, Yz, Uz, Vz, Cz, Az, Bz, diagonal_apply] <;> split_ifs <;> simp
  let Lr : Matrix ((n ⊕ κ) ⊕ κ) ((κ ⊕ κ) ⊕ κ) (ZMod p) :=
    fromBlocks (fromBlocks 0 (Uz.map (red p)) 0 (Az.map (red p))) (fromRows 0 (-(Cz.map (red p))))
      (fromCols (-1) 0) (Bz.map (red p))
  let Rr : Matrix ((κ ⊕ κ) ⊕ κ) ((n ⊕ κ) ⊕ κ) (ZMod p) :=
    fromBlocks (fromBlocks (Vz.map (red p))ᵀ 0 0 1) 0 0 1
  have hYr : Yz.map (red p) = 0 := by
    ext i j
    exact red_eq_zero_of_div (hY i j)
  have hred : Mz.map (red p) = Lr * Rr := by
    simp [Mz, Lr, Rr, fromBlocks_map, fromRows_map, fromCols_map, hYr, fromBlocks_multiply,
      fromCols_mul_fromBlocks, transpose_map, Matrix.map_zero, Matrix.map_neg]
  have h1 := padicNorm_det_le_of_red p Mz Lr Rr hred
  have h2 := padicNorm_coe_le_one Mz.det
  have hdz : ((Mz.det : Zp p) : ℚ) = (Mz.map (Zp p).subtype).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [hdz, hMq, det_block3 _ _ _ _ _ _ (fun ν => pow_ne_zero _ hp0) (fun ν => pow_ne_zero _ hp0),
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, padicNorm.mul, padicNorm.mul, padicNorm_pow,
    padicNorm_pow] at h1 h2
  rw [sum_add_distrib, add_comm (∑ ν, e ν)]
  refine final_ineq h1 h2 ?_
  simp only [Fintype.card_sum]
  push_cast
  omega

/-- A basis `P` (as columns) of a sublattice of `ℤ_(p)^n` whose vectors `ξ` satisfy
`ξ_i ∈ p^{k_i} ℤ_(p)` and `L_t(ξ) ∈ p ℤ_(p)`, of index at most `p^{∑ k + |τ|}`. -/
theorem lattice_basis (p : ℕ) [Fact p.Prime] {n τ : Type*} [Fintype n] [DecidableEq n]
    [Fintype τ] (k : n → ℕ) (L : τ → n → ℚ) (hL : ∀ t i, L t i ∈ Zp p) :
    ∃ P : Matrix n n ℚ, (∀ i j, P i j / (p : ℚ) ^ k i ∈ Zp p) ∧
      (∀ t j, (∑ i, L t i * P i j) / p ∈ Zp p) ∧ P.det ≠ 0 ∧
      (p : ℚ) ^ (-(((∑ i, k i) + Fintype.card τ : ℕ) : ℤ)) ≤ padicNorm p P.det := by
  obtain ⟨P, h1, h2, h3, h4⟩ := basis_aux k L hL (univ : Finset τ)
  rw [card_univ] at h4
  exact ⟨P, h1, fun t j => h2 t (mem_univ t) j, h3, h4⟩

end LinIndep
