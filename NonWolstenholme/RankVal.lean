/-
If the reduction of a matrix over `ℤ_(p)` factors through `L` dimensions, its determinant is
divisible by `p^{n-L}`.
-/
import NonWolstenholme.Reduction

open Finset

namespace NonWolstenholme

section Aux
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicNorm_coe_le_one (q : Zp p) : padicNorm p (q : ℚ) ≤ 1 :=
  (mem_Zp_iff_padicNorm p).1 q.2

theorem padicNorm_eq_one_of_red_ne_zero {q : Zp p} (h : red p q ≠ 0) :
    padicNorm p (q : ℚ) = 1 := by
  have hq : ((q : ℚ) : ZMod p) ≠ 0 := h
  have hd := den_ne_zero_of_mem p q.2
  rw [Rat.cast_def] at hq
  have hn : ((q : ℚ).num : ZMod p) ≠ 0 := fun h0 => hq (by rw [h0, zero_div])
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have h1 : padicNorm p ((q : ℚ).num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hn
  have h2 : padicNorm p (((q : ℚ).den : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (fun h' => hd (by rwa [ZMod.natCast_eq_zero_iff]))
  rw [← Rat.num_div_den (q : ℚ), padicNorm.div, h1, h2, div_one]

theorem padicNorm_prod {α : Type*} (s : Finset α) (F : α → ℚ) :
    padicNorm p (∏ i ∈ s, F i) = ∏ i ∈ s, padicNorm p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, padicNorm.mul, ih]

theorem padicNorm_det_le_of_rows {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (Zp p))
    (Z : Finset n) (hZ : ∀ i ∈ Z, ∀ j, padicNorm p (M i j : ℚ) ≤ (p : ℚ)⁻¹) :
    padicNorm p (M.det : ℚ) ≤ (p : ℚ)⁻¹ ^ Z.card := by
  have hdet : ((M.det : Zp p) : ℚ) = (M.map (Zp p).subtype).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hp0 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
  rw [hdet, Matrix.det_apply']
  refine padicNorm.sum_le' (fun σ _ => ?_) (pow_nonneg hp0 _)
  rw [padicNorm.mul]
  have hs : padicNorm p (((Equiv.Perm.sign σ : ℤ) : ℚ)) ≤ 1 := padicNorm.of_int _
  have hprod : padicNorm p (∏ i, (M.map (Zp p).subtype) (σ i) i) ≤ (p : ℚ)⁻¹ ^ Z.card := by
    rw [padicNorm_prod]
    calc ∏ i, padicNorm p ((M.map (Zp p).subtype) (σ i) i)
        ≤ ∏ i, (fun k => if k ∈ Z then (p : ℚ)⁻¹ else 1) (σ i) := by
          apply Finset.prod_le_prod₀ (fun i _ => padicNorm.nonneg _)
          intro i _
          simp only [Matrix.map_apply, Subring.coe_subtype]
          split_ifs with h
          · exact hZ _ h _
          · exact padicNorm_coe_le_one _
      _ = ∏ k, (if k ∈ Z then (p : ℚ)⁻¹ else 1) :=
          Equiv.prod_comp σ (fun k => if k ∈ Z then (p : ℚ)⁻¹ else 1)
      _ = (p : ℚ)⁻¹ ^ Z.card := by rw [Finset.prod_ite_mem]; simp
  calc _ ≤ 1 * ((p : ℚ)⁻¹ ^ Z.card) := mul_le_mul hs hprod (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

end Aux

theorem padicNorm_det_le_of_red (p : ℕ) [Fact p.Prime] {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (A : Matrix n n (Zp p)) (U : Matrix n ι (ZMod p)) (V : Matrix ι n (ZMod p))
    (h : A.map (red p) = U * V) :
    padicNorm p (A.det : ℚ) ≤ (p : ℚ) ^ ((Fintype.card ι : ℤ) - Fintype.card n) := by
  classical
  let L : ZMod p → Zp p := fun x => ((x.val : ℕ) : Zp p)
  have hL : ∀ x, red p (L x) = x := fun x => by simp [L]
  obtain ⟨l, l', D, hD⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal (A.map (red p))
  set Pb := (l.map Matrix.TransvectionStruct.toMatrix).prod with hPb
  set Qb := (l'.map Matrix.TransvectionStruct.toMatrix).prod with hQb
  let P : Matrix n n (Zp p) := Pb.map L
  let Q : Matrix n n (Zp p) := Qb.map L
  have hPr : P.map (red p) = Pb := by ext i j; simp [P, hL]
  have hQr : Q.map (red p) = Qb := by ext i j; simp [Q, hL]
  have hdPb : Pb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l
  have hdQb : Qb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l'
  have hdetP : padicNorm p (P.det : ℚ) = 1 := by
    apply padicNorm_eq_one_of_red_ne_zero
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hPr, hdPb]
    exact one_ne_zero
  have hdetQ : padicNorm p (Q.det : ℚ) = 1 := by
    apply padicNorm_eq_one_of_red_ne_zero
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hQr, hdQb]
    exact one_ne_zero
  let M := P * A * Q
  have hMr : M.map (red p) = Matrix.diagonal D := by
    simp only [M, Matrix.map_mul, hPr, hQr, hD]
  have hrank : (Finset.univ.filter (fun i => D i ≠ 0)).card ≤ Fintype.card ι := by
    have h1 : (Matrix.diagonal D).rank = Fintype.card {i // D i ≠ 0} := Matrix.rank_diagonal D
    have h2 : (Matrix.diagonal D).rank = (A.map (red p)).rank := by
      rw [← hD, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [hdQb]; exact isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hdPb]; exact isUnit_one)]
    have h3 : (A.map (red p)).rank ≤ Fintype.card ι := by
      rw [h]; exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
    rw [Fintype.card_subtype] at h1
    omega
  set Z := Finset.univ.filter (fun i => D i = 0) with hZdef
  have hZc : Fintype.card n ≤ Z.card + Fintype.card ι := by
    have e : Finset.univ.filter (fun i => D i ≠ 0) = Zᶜ := by
      ext i; simp [hZdef]
    rw [e, Finset.card_compl] at hrank
    have := Finset.card_le_univ Z
    omega
  have hZ : ∀ i ∈ Z, ∀ j, padicNorm p (M i j : ℚ) ≤ (p : ℚ)⁻¹ := by
    intro i hi j
    apply padicNorm_le_of_red_eq_zero
    have := congrFun (congrFun hMr i) j
    simp only [Matrix.map_apply] at this
    rw [this, Matrix.diagonal_apply]
    rw [hZdef, Finset.mem_filter] at hi
    split_ifs with hij
    · subst hij; exact hi.2
    · rfl
  have hMdet := padicNorm_det_le_of_rows M Z hZ
  have hdetM : ((M.det : Zp p) : ℚ) = (P.det : ℚ) * A.det * Q.det := by
    simp only [M, Matrix.det_mul, Subring.coe_mul]
  rw [hdetM, padicNorm.mul, padicNorm.mul, hdetP, hdetQ, one_mul, mul_one] at hMdet
  refine hMdet.trans ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  omega

end NonWolstenholme
