/-
Lemma 4.1 of the note: modulo `q = 24m+1` the values `H_{b,s}(n)` at the nodes `6m < n ≤ 8m` have
rank at least `2m - 6`.
-/
import LinIndep.Defs
import NonWolstenholme.Interp

open Finset

namespace LinIndep

open NonWolstenholme

/-- The values `H_{b,s}(n)` at the nodes `6m < n ≤ 8m`. -/
noncomputable def Hmat (m q : ℕ) [Fact q.Prime] (α : ZMod q) :
    Matrix (Ioc (6 * m) (8 * m)) (Idx m) (ZMod q) :=
  fun n j => Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (((n : ℕ) : ZMod q))

namespace KernelAux

open Polynomial

/-! ### Integers and poles -/

lemma intCast_ne_zero {q : ℕ} (z : ℤ) (h0 : z ≠ 0) (h1 : -(q : ℤ) < z) (h2 : z < q) :
    (z : ZMod q) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h0 (Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩))

lemma mem_poles {m : ℕ} {u : ℤ} : u ∈ poles m ↔ u ≠ 0 ∧ -(m : ℤ) ≤ u ∧ u ≤ m := by
  simp [poles]

lemma card_poles (m : ℕ) : (poles m).card = 2 * m := by
  rw [poles, card_erase_of_mem (by simp), Int.card_Icc]; omega

lemma neg_mem_poles {m : ℕ} {u : ℤ} (hu : u ∈ poles m) : -u ∈ poles m := by
  rw [mem_poles] at *; omega

lemma poles_succ (m : ℕ) :
    poles (m + 1) = insert ((m : ℤ) + 1) (insert (-((m : ℤ) + 1)) (poles m)) := by
  ext u; simp only [mem_insert, mem_poles]; push_cast; omega

lemma prod_poles {M : Type*} [CommMonoid M] (f : ℤ → M) (m : ℕ) :
    ∏ u ∈ poles m, f u = ∏ i ∈ range m, (f ((i : ℤ) + 1) * f (-((i : ℤ) + 1))) := by
  induction m with
  | zero => simp [poles]
  | succ m ih =>
    have h1 : (m : ℤ) + 1 ∉ insert (-((m : ℤ) + 1)) (poles m) := by
      simp only [mem_insert, mem_poles]; omega
    have h2 : -((m : ℤ) + 1) ∉ poles m := by simp only [mem_poles]; omega
    rw [poles_succ, prod_insert h1, prod_insert h2, ih, prod_range_succ]
    ac_rfl

/-! ### Linear factors and the polynomials of the proof -/

section Poly

variable {F : Type*} [Field F]

/-- `X + u`. -/
noncomputable def lin (u : ℤ) : F[X] := X + C (u : F)

lemma lin_monic (u : ℤ) : (lin u : F[X]).Monic := monic_X_add_C _

lemma lin_natDegree (u : ℤ) : (lin u : F[X]).natDegree = 1 := natDegree_X_add_C _

lemma lin_ne_zero (u : ℤ) : (lin u : F[X]) ≠ 0 := X_add_C_ne_zero _

lemma lin_eq_sub (u : ℤ) : (lin u : F[X]) = X - C (-(u : F)) := by simp [lin]

@[simp] lemma eval_lin (u : ℤ) (t : F) : (lin u).eval t = t + u := by simp [lin]

lemma lin_comp_lin (u v : ℤ) : (lin u : F[X]).comp (lin v) = lin (u + v) := by
  simp only [lin, add_comp, X_comp, C_comp, Int.cast_add, map_add]; ring

lemma lin_comp_negX (u : ℤ) : (lin u : F[X]).comp (-X) = -lin (-u) := by
  simp only [lin, add_comp, X_comp, C_comp, Int.cast_neg, map_neg]; ring

lemma lin_sub (u v : ℤ) : (lin v : F[X]) = lin u + C ((v - u : ℤ) : F) := by
  simp only [lin, Int.cast_sub, map_sub]; ring

lemma lin_zero : (lin 0 : F[X]) = X := by simp [lin]

/-- `D = ∏_{u ∈ poles} (X+u)`. -/
noncomputable def Dp (m : ℕ) : F[X] := ∏ u ∈ poles m, lin u

/-- `D / (X+u)`. -/
noncomputable def Dx (m : ℕ) (u : ℤ) : F[X] := ∏ v ∈ (poles m).erase u, lin v

/-- `D / ((X+u)(X+v))`. -/
noncomputable def Dxx (m : ℕ) (u v : ℤ) : F[X] := ∏ w ∈ ((poles m).erase u).erase v, lin w

/-- `D² U`. -/
noncomputable def Up (m : ℕ) : F[X] := ∑ u ∈ poles m, Dx m u ^ 2

/-- `∑_{v ≠ u} (D/((X+u)(X+v)))²`. -/
noncomputable def Uu (m : ℕ) (u : ℤ) : F[X] := ∑ v ∈ (poles m).erase u, Dxx m u v ^ 2

/-- `D² O_{b,1}`. -/
noncomputable def O1 (m : ℕ) (b : ℤ) : F[X] := Dp m * (Dx m b + Dx m (-b))

/-- `D² O_{b,2}`. -/
noncomputable def O2 (m : ℕ) (b : ℤ) : F[X] := Dx m b ^ 2 - Dx m (-b) ^ 2

/-- `D² O_{b,s}`. -/
noncomputable def Ot (m : ℕ) (b : ℤ) (s : ℕ) : F[X] := if s = 2 then O2 m b else O1 m b

/-- `D⁴ H_{b,s}`. -/
noncomputable def Ht (m : ℕ) (α : F) (b : ℤ) (s : ℕ) : F[X] :=
  Up m * Ot m b s - C (lam m b + 15 * α) * Dp m ^ 2 * Ot m b s
    - (if s = 2 then C (mu m b) * Dp m ^ 2 * O1 m b else 0)

lemma Dp_eq (m : ℕ) {u : ℤ} (hu : u ∈ poles m) : (Dp m : F[X]) = lin u * Dx m u :=
  (mul_prod_erase _ _ hu).symm

lemma Dx_eq (m : ℕ) {u v : ℤ} (hv : v ∈ (poles m).erase u) :
    (Dx m u : F[X]) = lin v * Dxx m u v :=
  (mul_prod_erase _ _ hv).symm

lemma Dx_eq' (m : ℕ) {u v : ℤ} (hu : u ∈ poles m) (huv : v ≠ u) :
    (Dx m v : F[X]) = lin u * Dxx m u v := by
  rw [Dx, ← mul_prod_erase _ _ (mem_erase.2 ⟨fun h => huv h.symm, hu⟩), Dxx, erase_right_comm]

lemma Up_eq (m : ℕ) {u : ℤ} (hu : u ∈ poles m) :
    (Up m : F[X]) = Dx m u ^ 2 + lin u ^ 2 * Uu m u := by
  rw [Up, ← add_sum_erase _ _ hu, Uu, mul_sum]
  refine congrArg (fun z => Dx m u ^ 2 + z) (sum_congr rfl (fun v hv => ?_))
  rw [Dx_eq' m hu (mem_erase.1 hv).1]; ring

lemma Uu_eq (m : ℕ) (u : ℤ) (hd : ∀ v ∈ (poles m).erase u, ((v - u : ℤ) : F) ≠ 0) :
    ∃ R : F[X], Uu m u = Dx m u ^ 2 * (C (lam m u) + C (mu m u) * lin u) + lin u ^ 2 * R := by
  refine ⟨∑ v ∈ (poles m).erase u, Dxx m u v ^ 2 *
      (3 * C (((v - u : ℤ) : F))⁻¹ ^ 2 + 2 * C (((v - u : ℤ) : F))⁻¹ ^ 3 * lin u), ?_⟩
  have key : ∀ v ∈ (poles m).erase u, Dxx m u v ^ 2 =
      Dx m u ^ 2 * (C (((v - u : ℤ) : F))⁻¹ ^ 2 - 2 * C (((v - u : ℤ) : F))⁻¹ ^ 3 * lin u)
      + lin u ^ 2 * (Dxx m u v ^ 2 *
        (3 * C (((v - u : ℤ) : F))⁻¹ ^ 2 + 2 * C (((v - u : ℤ) : F))⁻¹ ^ 3 * lin u)) := by
    intro v hv
    have hC : C (((v - u : ℤ) : F)) * C (((v - u : ℤ) : F))⁻¹ = (1 : F[X]) := by
      rw [← C_mul, mul_inv_cancel₀ (hd v hv), C_1]
    rw [Dx_eq m hv, lin_sub u v]
    linear_combination (-(Dxx m u v ^ 2) * (1 + C (((v - u : ℤ) : F)) * C (((v - u : ℤ) : F))⁻¹
      - 4 * lin u ^ 2 * C (((v - u : ℤ) : F))⁻¹ ^ 2
      - 2 * C (((v - u : ℤ) : F)) * lin u * C (((v - u : ℤ) : F))⁻¹ ^ 2)) * hC
  have hlm : C (lam m u) + C (mu m u) * lin u = ∑ v ∈ (poles m).erase u,
      (C (((v - u : ℤ) : F))⁻¹ ^ 2 - 2 * C (((v - u : ℤ) : F))⁻¹ ^ 3 * lin u : F[X]) := by
    rw [lam, mu, sum_sub_distrib, ← sum_mul, ← mul_sum, map_sum, map_mul, map_sum]
    simp only [Ring.inverse_eq_inv', map_pow, map_neg, map_ofNat]
    ring
  rw [Uu, sum_congr rfl key, sum_add_distrib, ← mul_sum, ← mul_sum, hlm]

lemma lam_neg (m : ℕ) (b : ℤ) : (lam m (-b) : F) = lam m b := by
  unfold lam
  refine sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simp only [mem_erase] at hz ⊢
    exact ⟨fun h => hz.1 (by omega), neg_mem_poles hz.2⟩
  · intro z hz; simp only [mem_erase] at hz ⊢
    exact ⟨fun h => hz.1 (by omega), neg_mem_poles hz.2⟩
  · intro z _; simp
  · intro z _; simp
  · intro z _
    simp only [Ring.inverse_eq_inv']
    rw [show ((-z - b : ℤ) : F) = -((z - -b : ℤ) : F) by push_cast; ring, inv_neg, neg_sq]

lemma mu_neg (m : ℕ) (b : ℤ) : (mu m (-b) : F) = -mu m b := by
  unfold mu
  have : ∑ z ∈ (poles m).erase (-b), Ring.inverse ((z - -b : ℤ) : F) ^ 3
      = -∑ z ∈ (poles m).erase b, Ring.inverse ((z - b : ℤ) : F) ^ 3 := by
    rw [← sum_neg_distrib]
    refine sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
    · intro z hz; simp only [mem_erase] at hz ⊢
      exact ⟨fun h => hz.1 (by omega), neg_mem_poles hz.2⟩
    · intro z hz; simp only [mem_erase] at hz ⊢
      exact ⟨fun h => hz.1 (by omega), neg_mem_poles hz.2⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _
      simp only [Ring.inverse_eq_inv']
      rw [show ((-z - b : ℤ) : F) = -((z - -b : ℤ) : F) by push_cast; ring, inv_neg]
      ring
  rw [this]; ring

/-! ### Values at points away from the poles -/

lemma eval_Dp (m : ℕ) (t : F) : (Dp m).eval t = ∏ u ∈ poles m, (t + u) := by
  simp [Dp, eval_prod]

lemma eval_Dx' (m : ℕ) {u : ℤ} (hu : u ∈ poles m) {t : F} (ht : t + u ≠ 0) :
    (Dx m u).eval t = (Dp m).eval t * (t + u)⁻¹ := by
  rw [Dp_eq m hu, eval_mul, eval_lin]; field_simp

lemma eval_Up (m : ℕ) {t : F} (ht : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (Up m).eval t = (Dp m).eval t ^ 2 * Uf m t := by
  rw [Up, eval_finsetSum, Uf, mul_sum]
  refine sum_congr rfl (fun u hu => ?_)
  rw [eval_pow, eval_Dx' m hu (ht u hu)]; ring

lemma eval_O1 (m : ℕ) {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) {t : F}
    (ht : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (O1 m (b : ℤ)).eval t = (Dp m).eval t ^ 2 * Of b 1 t := by
  have hbp : (b : ℤ) ∈ poles m := by rw [mem_poles]; omega
  have hbn := neg_mem_poles hbp
  rw [O1, eval_mul, eval_add, eval_Dx' m hbp (ht _ hbp), eval_Dx' m hbn (ht _ hbn), Of]
  push_cast
  rw [show t + -(b : F) = t - b by ring]
  ring

lemma eval_O2 (m : ℕ) {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) {t : F}
    (ht : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (O2 m (b : ℤ)).eval t = (Dp m).eval t ^ 2 * Of b 2 t := by
  have hbp : (b : ℤ) ∈ poles m := by rw [mem_poles]; omega
  have hbn := neg_mem_poles hbp
  rw [O2, eval_sub, eval_pow, eval_pow, eval_Dx' m hbp (ht _ hbp), eval_Dx' m hbn (ht _ hbn), Of]
  push_cast
  rw [show t + -(b : F) = t - b by ring]
  ring

lemma eval_Ot (m : ℕ) {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) {s : ℕ} (hs : s = 1 ∨ s = 2) {t : F}
    (ht : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (Ot m (b : ℤ) s).eval t = (Dp m).eval t ^ 2 * Of b s t := by
  rcases hs with rfl | rfl
  · rw [Ot, ite_eq_right (by norm_num), eval_O1 m hb1 hbm ht]
  · rw [Ot, ite_eq_left rfl, eval_O2 m hb1 hbm ht]

lemma eval_Ht (m : ℕ) (α : F) {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) {s : ℕ} (hs : s = 1 ∨ s = 2)
    {t : F} (ht : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (Ht m α (b : ℤ) s).eval t = (Dp m).eval t ^ 4 * Hf m α b s t := by
  have hOt := eval_Ot m hb1 hbm hs ht
  rcases hs with rfl | rfl
  · rw [Ht, Hf, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, sub_zero]
    rw [eval_Up m ht, hOt]; ring
  · rw [Ht, Hf, ite_eq_left rfl, ite_eq_left rfl]
    simp only [eval_sub, eval_mul, eval_C, eval_pow]
    rw [eval_Up m ht, hOt, eval_O1 m hb1 hbm ht]; ring

/-! ### Degrees -/

lemma natDegree_prod_lin (s : Finset ℤ) : (∏ v ∈ s, (lin v : F[X])).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ (fun v _ => lin_monic v)]; simp [lin_natDegree]

lemma natDegree_Dp (m : ℕ) : (Dp m : F[X]).natDegree = 2 * m := by
  rw [Dp, natDegree_prod_lin, card_poles]

lemma natDegree_Dx (m : ℕ) {u : ℤ} (hu : u ∈ poles m) :
    (Dx m u : F[X]).natDegree = 2 * m - 1 := by
  rw [Dx, natDegree_prod_lin, card_erase_of_mem hu, card_poles]

lemma natDegree_Up (m : ℕ) : (Up m : F[X]).natDegree ≤ 4 * m - 2 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun u hu => ?_)
  refine (natDegree_pow_le_of_le 2 (natDegree_Dx m hu).le).trans ?_
  omega

lemma natDegree_O1 (m : ℕ) {b : ℤ} (hb : b ∈ poles m) : (O1 m b : F[X]).natDegree ≤ 4 * m - 1 := by
  have h1 := natDegree_Dx (F := F) m hb
  have h2 := natDegree_Dx (F := F) m (neg_mem_poles hb)
  have hm : 1 ≤ m := by rw [mem_poles] at hb; omega
  refine (natDegree_mul_le_of_le (natDegree_Dp m).le
    (natDegree_add_le_of_degree_le h1.le h2.le)).trans ?_
  omega

lemma natDegree_O2 (m : ℕ) {b : ℤ} (hb : b ∈ poles m) : (O2 m b : F[X]).natDegree ≤ 4 * m - 1 := by
  have h1 := natDegree_Dx (F := F) m hb
  have h2 := natDegree_Dx (F := F) m (neg_mem_poles hb)
  refine (natDegree_sub_le_of_le (natDegree_pow_le_of_le 2 h1.le)
    (natDegree_pow_le_of_le 2 h2.le)).trans ?_
  omega

lemma natDegree_Ot (m : ℕ) {b : ℤ} (hb : b ∈ poles m) (s : ℕ) :
    (Ot m b s : F[X]).natDegree ≤ 4 * m - 1 := by
  unfold Ot; split_ifs
  exacts [natDegree_O2 m hb, natDegree_O1 m hb]

lemma natDegree_Ht (m : ℕ) (α : F) {b : ℤ} (hb : b ∈ poles m) (s : ℕ) :
    (Ht m α b s).natDegree ≤ 8 * m - 1 := by
  have hm : 1 ≤ m := by rw [mem_poles] at hb; omega
  have hD : (Dp m ^ 2 : F[X]).natDegree ≤ 4 * m :=
    (natDegree_pow_le_of_le 2 (natDegree_Dp m).le).trans (by omega)
  have h1 : (Up m * Ot m b s : F[X]).natDegree ≤ 8 * m - 1 :=
    (natDegree_mul_le_of_le (natDegree_Up m) (natDegree_Ot m hb s)).trans (by omega)
  have h2 : (C (lam m b + 15 * α) * Dp m ^ 2 * Ot m b s : F[X]).natDegree ≤ 8 * m - 1 :=
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hD) (natDegree_Ot m hb s)).trans
      (by omega)
  have h3 : (if s = 2 then C (mu m b) * Dp m ^ 2 * O1 m b else 0 : F[X]).natDegree ≤ 8 * m - 1 := by
    split_ifs
    · exact (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hD) (natDegree_O1 m hb)).trans
        (by omega)
    · simp
  exact natDegree_sub_le_of_le (natDegree_sub_le_of_le h1 h2) h3 |>.trans (by omega)

/-! ### Parity -/

lemma prod_lin_comp_negX (s : Finset ℤ) :
    (∏ v ∈ s, (lin v : F[X])).comp (-X) = (-1) ^ s.card * ∏ v ∈ s, lin (-v) := by
  rw [Polynomial.prod_comp]
  simp only [lin_comp_negX]
  rw [show (∏ v ∈ s, -(lin (-v) : F[X])) = ∏ v ∈ s, ((-1) * lin (-v)) by simp only [neg_one_mul],
    prod_mul_distrib, prod_const]

lemma prod_lin_neg (m : ℕ) (u : ℤ) :
    ∏ v ∈ (poles m).erase u, (lin (-v) : F[X]) = ∏ v ∈ (poles m).erase (-u), lin v := by
  refine prod_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simp only [mem_erase] at hz ⊢; exact ⟨fun h => hz.1 (by omega), neg_mem_poles hz.2⟩
  · intro z hz; simp only [mem_erase] at hz ⊢; exact ⟨fun h => hz.1 (by omega), neg_mem_poles hz.2⟩
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

lemma Dp_negX (m : ℕ) : (Dp m : F[X]).comp (-X) = Dp m := by
  rw [Dp, prod_lin_comp_negX, card_poles, pow_mul, neg_one_sq, one_pow, one_mul]
  refine prod_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; exact neg_mem_poles hz
  · intro z hz; exact neg_mem_poles hz
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

lemma Dx_negX (m : ℕ) {u : ℤ} (hu : u ∈ poles m) :
    (Dx m u : F[X]).comp (-X) = -Dx m (-u) := by
  have hm : 1 ≤ m := by rw [mem_poles] at hu; omega
  rw [Dx, prod_lin_comp_negX, prod_lin_neg, card_erase_of_mem hu, card_poles, Dx,
    show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    neg_one_mul]

lemma Up_negX (m : ℕ) : (Up m : F[X]).comp (-X) = Up m := by
  rw [Up, Polynomial.sum_comp, sum_congr rfl (fun u hu => by rw [pow_comp, Dx_negX m hu, neg_sq])]
  refine sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; exact neg_mem_poles hz
  · intro z hz; exact neg_mem_poles hz
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

lemma O1_negX (m : ℕ) {b : ℤ} (hb : b ∈ poles m) : (O1 m b : F[X]).comp (-X) = -O1 m b := by
  rw [O1, mul_comp, add_comp, Dp_negX, Dx_negX m hb, Dx_negX m (neg_mem_poles hb), neg_neg]
  ring

lemma O2_negX (m : ℕ) {b : ℤ} (hb : b ∈ poles m) : (O2 m b : F[X]).comp (-X) = -O2 m b := by
  rw [O2, sub_comp, pow_comp, pow_comp, Dx_negX m hb, Dx_negX m (neg_mem_poles hb), neg_neg]
  ring

lemma Ot_negX (m : ℕ) {b : ℤ} (hb : b ∈ poles m) (s : ℕ) :
    (Ot m b s : F[X]).comp (-X) = -Ot m b s := by
  unfold Ot; split_ifs
  exacts [O2_negX m hb, O1_negX m hb]

lemma Ht_negX (m : ℕ) (α : F) {b : ℤ} (hb : b ∈ poles m) (s : ℕ) :
    (Ht m α b s).comp (-X) = -Ht m α b s := by
  unfold Ht
  split_ifs
  · rw [sub_comp, sub_comp, mul_comp, mul_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp,
      pow_comp, Up_negX, Dp_negX, Ot_negX m hb, O1_negX m hb]
    ring
  · rw [sub_comp, sub_comp, mul_comp, mul_comp, mul_comp, C_comp, pow_comp, Up_negX, Dp_negX,
      Ot_negX m hb, zero_comp]
    ring

lemma coeff_eq_zero_of_odd_poly {p : F[X]} (hp : p.comp (-X) = -p) (h2 : (2 : F) ≠ 0) {n : ℕ}
    (hn : Even n) : p.coeff n = 0 := by
  have h := congrArg (fun r => r.coeff n) hp
  rw [show (-X : F[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, hn.neg_one_pow, mul_one,
    coeff_neg] at h
  have : (2 : F) * p.coeff n = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left h2

/-! ### The local divisibility -/

lemma O_generic (m : ℕ) {u b : ℤ} (hu : u ∈ poles m) (h1 : u ≠ b) (h2 : u ≠ -b) :
    lin u ^ 2 ∣ (O1 m b : F[X]) ∧ lin u ^ 2 ∣ (O2 m b : F[X]) := by
  have d1 : lin u ∣ (Dx m b : F[X]) := dvd_prod_of_mem _ (mem_erase.2 ⟨h1, hu⟩)
  have d2 : lin u ∣ (Dx m (-b) : F[X]) := dvd_prod_of_mem _ (mem_erase.2 ⟨h2, hu⟩)
  have d0 : lin u ∣ (Dp m : F[X]) := dvd_prod_of_mem _ hu
  refine ⟨?_, ?_⟩
  · rw [O1, sq]; exact mul_dvd_mul d0 (dvd_add d1 d2)
  · rw [O2]; exact dvd_sub (pow_dvd_pow_of_dvd d1 2) (pow_dvd_pow_of_dvd d2 2)

lemma star_basis (m : ℕ) (α : F) {u : ℤ} (hu : u ∈ poles m) {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    {s : ℕ} (hs : s = 1 ∨ s = 2)
    (hd : ∀ v ∈ poles m, ∀ w ∈ poles m, v ≠ w → ((v - w : ℤ) : F) ≠ 0) :
    lin u ^ 6 ∣ Dp m ^ 2 * Ot m (b : ℤ) s
      - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * Ht m α (b : ℤ) s := by
  have hbp : (b : ℤ) ∈ poles m := by rw [mem_poles]; omega
  have hbn : -(b : ℤ) ∈ poles m := neg_mem_poles hbp
  have hne : -(b : ℤ) ≠ b := by omega
  obtain ⟨R, hR⟩ := Uu_eq (F := F) m u
    (fun v hv => hd v (mem_erase.1 hv).2 u hu (mem_erase.1 hv).1)
  have hD := Dp_eq (F := F) m hu
  have hU := Up_eq (F := F) m hu
  have hE : (lin u : F[X]) ^ 2 ∣ C (lam m (b : ℤ)) * Dx m u ^ 2 * Ot m (b : ℤ) s
      + C (if s = 2 then mu m (b : ℤ) else 0) * Dx m u ^ 2 * O1 m (b : ℤ)
      - Uu m u * Ot m (b : ℤ) s := by
    by_cases h1 : u = b
    · subst h1
      have e1 : (O1 m (b : ℤ) : F[X]) = lin b * Dx m b * (Dx m b + lin b * Dxx m b (-b)) := by
        rw [O1, Dp_eq m hbp, Dx_eq' m hbp hne]
      have e2 : (O2 m (b : ℤ) : F[X]) = Dx m b ^ 2 - lin b ^ 2 * Dxx m b (-b) ^ 2 := by
        rw [O2, Dx_eq' m hbp hne, mul_pow]
      rw [hR]
      rcases hs with rfl | rfl
      · rw [Ot, ite_eq_right (by norm_num), ite_eq_right (by norm_num), e1, map_zero]
        exact ⟨-(Dx m b ^ 2 * C (mu m (b : ℤ)) + lin b * R) * Dx m b *
          (Dx m b + lin b * Dxx m b (-b)), by ring⟩
      · rw [Ot, ite_eq_left rfl, ite_eq_left rfl, e1, e2]
        exact ⟨lin b * Dx m b ^ 2 * Dxx m b (-b) ^ 2 * C (mu m (b : ℤ)) - R * Dx m b ^ 2
          + lin b ^ 2 * R * Dxx m b (-b) ^ 2 + C (mu m (b : ℤ)) * Dx m b ^ 3 * Dxx m b (-b),
          by ring⟩
    by_cases h2 : u = -b
    · subst h2
      have hne' : (b : ℤ) ≠ -b := by omega
      have e1 : (O1 m (b : ℤ) : F[X]) =
          lin (-b) * Dx m (-b) * (lin (-b) * Dxx m (-b) b + Dx m (-b)) := by
        rw [O1, Dp_eq m hbn, Dx_eq' m hbn hne']
      have e2 : (O2 m (b : ℤ) : F[X]) = lin (-b) ^ 2 * Dxx m (-b) b ^ 2 - Dx m (-b) ^ 2 := by
        rw [O2, Dx_eq' m hbn hne', mul_pow]
      rw [hR, lam_neg, mu_neg, map_neg]
      rcases hs with rfl | rfl
      · rw [Ot, ite_eq_right (by norm_num), ite_eq_right (by norm_num), e1, map_zero]
        exact ⟨(Dx m (-b) ^ 2 * C (mu m (b : ℤ)) - lin (-b) * R) * Dx m (-b) *
          (lin (-b) * Dxx m (-b) b + Dx m (-b)), by ring⟩
      · rw [Ot, ite_eq_left rfl, ite_eq_left rfl, e1, e2]
        exact ⟨lin (-b) * Dx m (-b) ^ 2 * Dxx m (-b) b ^ 2 * C (mu m (b : ℤ))
          - lin (-b) ^ 2 * R * Dxx m (-b) b ^ 2 + R * Dx m (-b) ^ 2
          + C (mu m (b : ℤ)) * Dx m (-b) ^ 3 * Dxx m (-b) b, by ring⟩
    obtain ⟨d1, d2⟩ := O_generic (F := F) m hu h1 h2
    have dOt : lin u ^ 2 ∣ (Ot m b s : F[X]) := by
      unfold Ot; split_ifs
      exacts [d2, d1]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right dOt _) (dvd_mul_of_dvd_right d1 _))
      (dvd_mul_of_dvd_right dOt _)
  obtain ⟨K, hK⟩ := hE
  have hHt : Ht m α (b : ℤ) s = Up m * Ot m (b : ℤ) s
      - (C (lam m (b : ℤ)) + 15 * C α) * Dp m ^ 2 * Ot m (b : ℤ) s
      - C (if s = 2 then mu m (b : ℤ) else 0) * Dp m ^ 2 * O1 m (b : ℤ) := by
    rw [Ht, map_add, map_mul, map_ofNat]
    split_ifs
    · rfl
    · rw [map_zero, zero_mul, zero_mul]
  refine ⟨K + (15 * C α * (C (lam m (b : ℤ)) + 15 * C α) * Dx m u ^ 2 * Ot m (b : ℤ) s
      + 15 * C α * C (if s = 2 then mu m (b : ℤ) else 0) * Dx m u ^ 2 * O1 m (b : ℤ)
      - 15 * C α * Uu m u * Ot m (b : ℤ) s), ?_⟩
  rw [hHt, hU, hD]
  linear_combination lin u ^ 4 * hK

/-! ### Translation by one -/

lemma telescope {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    (∏ i ∈ range k, g (i + 1)) * g 0 = (∏ i ∈ range k, g i) * g k := by
  rw [← prod_range_succ', prod_range_succ]

lemma Dp_shift (m : ℕ) :
    (Dp m : F[X]).comp (lin 1) * (lin 1 * lin (-(m : ℤ))) = Dp m * (lin 0 * lin ((m : ℤ) + 1)) := by
  have T1 := telescope (fun i : ℕ => (lin ((i : ℤ) + 1) : F[X])) m
  have T2 := telescope (fun i : ℕ => (lin (-(i : ℤ)) : F[X])) m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, neg_zero] at T1 T2
  rw [Dp, prod_poles, Polynomial.prod_comp]
  simp only [mul_comp, lin_comp_lin]
  rw [prod_mul_distrib, prod_mul_distrib]
  have e2 : ∏ i ∈ range m, (lin (-((i : ℤ) + 1) + 1) : F[X]) = ∏ i ∈ range m, lin (-(i : ℤ)) := by
    refine prod_congr rfl (fun i _ => ?_); congr 1; ring
  rw [e2]
  linear_combination (∏ i ∈ range m, (lin (-(i : ℤ)) : F[X])) * lin (-(m : ℤ)) * T1
    - (∏ i ∈ range m, (lin ((i : ℤ) + 1) : F[X])) * lin ((m : ℤ) + 1) * T2

/-- `S = ∏_{6m < n ≤ 8m} (X-n)(X+n)`. -/
noncomputable def Sp (m : ℕ) : F[X] :=
  ∏ i ∈ range (2 * m), (lin (-((6 * m + 1 + i : ℕ) : ℤ)) * lin ((6 * m + 1 + i : ℕ) : ℤ))

lemma Sp_shift (m : ℕ) :
    (Sp m : F[X]).comp (lin 1) * (lin (-((8 * m : ℕ) : ℤ)) * lin ((6 * m + 1 : ℕ) : ℤ))
      = Sp m * (lin (-((6 * m : ℕ) : ℤ)) * lin ((8 * m + 1 : ℕ) : ℤ)) := by
  have T1 := telescope (fun i : ℕ => (lin (-((6 * m + i : ℕ) : ℤ)) : F[X])) (2 * m)
  have T2 := telescope (fun i : ℕ => (lin ((6 * m + 1 + i : ℕ) : ℤ) : F[X])) (2 * m)
  simp only [add_zero, show 6 * m + 2 * m = 8 * m by ring,
    show 6 * m + 1 + 2 * m = 8 * m + 1 by ring] at T1 T2
  rw [Sp, Polynomial.prod_comp]
  simp only [mul_comp, lin_comp_lin]
  rw [prod_mul_distrib, prod_mul_distrib]
  have e1 : ∏ i ∈ range (2 * m), (lin (-((6 * m + 1 + i : ℕ) : ℤ) + 1) : F[X])
      = ∏ i ∈ range (2 * m), lin (-((6 * m + i : ℕ) : ℤ)) := by
    refine prod_congr rfl (fun i _ => ?_); congr 1; push_cast; ring
  have e2 : ∏ i ∈ range (2 * m), (lin (((6 * m + 1 + i : ℕ) : ℤ) + 1) : F[X])
      = ∏ i ∈ range (2 * m), lin ((6 * m + 1 + (i + 1) : ℕ) : ℤ) := by
    refine prod_congr rfl (fun i _ => ?_); rw [show 6 * m + 1 + (i + 1) = 6 * m + 1 + i + 1 by omega]
    push_cast; rfl
  have e3 : ∏ i ∈ range (2 * m), (lin (-((6 * m + 1 + i : ℕ) : ℤ)) : F[X])
      = ∏ i ∈ range (2 * m), lin (-((6 * m + (i + 1) : ℕ) : ℤ)) := by
    refine prod_congr rfl (fun i _ => ?_); rw [show 6 * m + 1 + i = 6 * m + (i + 1) by omega]
  rw [e1, e2, e3]
  linear_combination (∏ i ∈ range (2 * m), (lin (-((6 * m + i : ℕ) : ℤ)) : F[X]))
      * lin (-((8 * m : ℕ) : ℤ)) * T2
    - (∏ i ∈ range (2 * m), (lin ((6 * m + 1 + i : ℕ) : ℤ) : F[X])) * lin ((8 * m + 1 : ℕ) : ℤ) * T1

/-! ### Roots, coprimality and degrees -/

lemma root_count (s : Finset F) (k : ℕ) (P : F[X]) (hP : P ≠ 0)
    (h : ∀ r ∈ s, (X - C r) ^ k ∣ P) : k * s.card ≤ P.natDegree := by
  classical
  have hle : k • s.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup ha, mul_one]
      exact (le_rootMultiplicity_iff hP).2 (h a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]; exact Nat.zero_le _
  calc k * s.card = Multiset.card (k • s.val) := by simp
    _ ≤ Multiset.card P.roots := Multiset.card_le_card hle
    _ ≤ P.natDegree := card_roots' P

lemma lin_coprime {u : ℤ} {p : F[X]} (hp : p.eval (-(u : F)) ≠ 0) : IsCoprime (lin u) p := by
  rw [lin_eq_sub, (irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot]
  exact hp

lemma cancel_lin {u : ℤ} {Y Z : F[X]} (hZ : Z.eval (-(u : F)) ≠ 0)
    (h : lin u ^ 6 ∣ lin u ^ 2 * (Z * Y)) : lin u ^ 4 ∣ Y := by
  have h' : lin u ^ 4 ∣ Z * Y := by
    rw [show (lin u : F[X]) ^ 6 = lin u ^ 2 * lin u ^ 4 by ring] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (lin_ne_zero u))).1 h
  exact (lin_coprime hZ).pow_left.dvd_of_dvd_mul_left h'

lemma comp_dvd_comp {p r : F[X]} (h : p ∣ r) (q : F[X]) : p.comp q ∣ r.comp q := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k.comp q, mul_comp _ _ _⟩

lemma comp_lin_natDegree (g : F[X]) (v : ℤ) : (g.comp (lin v)).natDegree = g.natDegree := by
  rw [natDegree_comp, lin_natDegree, mul_one]

lemma comp_lin_leadingCoeff (g : F[X]) (v : ℤ) :
    (g.comp (lin v)).leadingCoeff = g.leadingCoeff := by
  rw [leadingCoeff_comp (by rw [lin_natDegree]; norm_num), (lin_monic v).leadingCoeff, one_pow,
    mul_one]

lemma comp_lin_ne_zero {g : F[X]} (hg : g ≠ 0) (v : ℤ) : g.comp (lin v) ≠ 0 := by
  intro h
  apply hg
  rw [← leadingCoeff_eq_zero, ← comp_lin_leadingCoeff g v, h, leadingCoeff_zero]

lemma natDegree_delta_lt {P Q g L : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P.natDegree = Q.natDegree) (hg : g ≠ 0) (hL : L ≠ 0)
    (hΔ : P * g.comp (lin 1) * L - Q * g * L.comp (lin 1) ≠ 0) :
    (P * g.comp (lin 1) * L - Q * g * L.comp (lin 1)).natDegree
      < P.natDegree + g.natDegree + L.natDegree := by
  have hg1 := comp_lin_ne_zero hg 1
  have hL1 := comp_lin_ne_zero hL 1
  have hp0 : P * g.comp (lin 1) * L ≠ 0 := mul_ne_zero (mul_ne_zero hP.ne_zero hg1) hL
  have hq0 : Q * g * L.comp (lin 1) ≠ 0 := mul_ne_zero (mul_ne_zero hQ.ne_zero hg) hL1
  have hdp : (P * g.comp (lin 1) * L).natDegree = P.natDegree + g.natDegree + L.natDegree := by
    rw [natDegree_mul (mul_ne_zero hP.ne_zero hg1) hL, natDegree_mul hP.ne_zero hg1,
      comp_lin_natDegree]
  have hdq : (Q * g * L.comp (lin 1)).natDegree = P.natDegree + g.natDegree + L.natDegree := by
    rw [natDegree_mul (mul_ne_zero hQ.ne_zero hg) hL1, natDegree_mul hQ.ne_zero hg,
      comp_lin_natDegree, hPQ]
  have hlc : (P * g.comp (lin 1) * L).leadingCoeff = (Q * g * L.comp (lin 1)).leadingCoeff := by
    simp only [leadingCoeff_mul, hP.leadingCoeff, hQ.leadingCoeff, comp_lin_leadingCoeff]
  have hdeg : (P * g.comp (lin 1) * L).degree = (Q * g * L.comp (lin 1)).degree := by
    rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0, hdp, hdq]
  rw [← hdp]
  exact natDegree_lt_natDegree hΔ (degree_sub_lt_left hdeg hp0 hlc)

/-! ### The combinations `g̃ = D² ∑ η_j O_j` and `h̃ = D⁴ ∑ η_j H_j` -/

/-- `D² ∑ η_j O_j`. -/
noncomputable def gt (m : ℕ) (η : Idx m → F) : F[X] :=
  ∑ j, C (η j) * Ot m (((j.1 : ℕ) + 1 : ℕ) : ℤ) ((j.2 : ℕ) + 1)

/-- `D⁴ ∑ η_j H_j`. -/
noncomputable def ht (m : ℕ) (α : F) (η : Idx m → F) : F[X] :=
  ∑ j, C (η j) * Ht m α (((j.1 : ℕ) + 1 : ℕ) : ℤ) ((j.2 : ℕ) + 1)

lemma idx_b (m : ℕ) (j : Idx m) : 1 ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) + 1 ≤ m :=
  ⟨by omega, j.1.isLt⟩

lemma idx_s (m : ℕ) (j : Idx m) : (j.2 : ℕ) + 1 = 1 ∨ (j.2 : ℕ) + 1 = 2 := by
  have := j.2.isLt; omega

lemma idx_mem (m : ℕ) (j : Idx m) : ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) ∈ poles m := by
  rw [mem_poles]; have := j.1.isLt; omega

lemma eval_gt (m : ℕ) (η : Idx m → F) {t : F} (ht : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (gt m η).eval t = (Dp m).eval t ^ 2 * ∑ j, η j * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) t := by
  rw [gt, eval_finsetSum, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, eval_Ot m (idx_b m j).1 (idx_b m j).2 (idx_s m j) ht]; ring

lemma eval_ht (m : ℕ) (α : F) (η : Idx m → F) {t : F} (hpt : ∀ u ∈ poles m, t + (u : F) ≠ 0) :
    (ht m α η).eval t
      = (Dp m).eval t ^ 4 * ∑ j, η j * Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) t := by
  rw [ht, eval_finsetSum, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, eval_Ht m α (idx_b m j).1 (idx_b m j).2 (idx_s m j) hpt]; ring

lemma natDegree_gt (m : ℕ) (η : Idx m → F) : (gt m η).natDegree ≤ 4 * m - 1 :=
  natDegree_sum_le_of_forall_le _ _
    (fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_Ot m (idx_mem m j) _))

lemma natDegree_ht (m : ℕ) (α : F) (η : Idx m → F) : (ht m α η).natDegree ≤ 8 * m - 1 :=
  natDegree_sum_le_of_forall_le _ _
    (fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_Ht m α (idx_mem m j) _))

lemma ht_negX (m : ℕ) (α : F) (η : Idx m → F) : (ht m α η).comp (-X) = -ht m α η := by
  rw [ht, Polynomial.sum_comp, ← sum_neg_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_comp, C_comp, Ht_negX m α (idx_mem m j), mul_neg]

lemma star_comb (m : ℕ) (α : F) (η : Idx m → F) {u : ℤ} (hu : u ∈ poles m)
    (hd : ∀ v ∈ poles m, ∀ w ∈ poles m, v ≠ w → ((v - w : ℤ) : F) ≠ 0) :
    lin u ^ 6 ∣ Dp m ^ 2 * gt m η - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * ht m α η := by
  have e : Dp m ^ 2 * gt m η - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * ht m α η
      = ∑ j, C (η j) * (Dp m ^ 2 * Ot m (((j.1 : ℕ) + 1 : ℕ) : ℤ) ((j.2 : ℕ) + 1)
        - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * Ht m α (((j.1 : ℕ) + 1 : ℕ) : ℤ) ((j.2 : ℕ) + 1)) := by
    rw [gt, ht, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [e]
  exact dvd_sum (fun j _ => dvd_mul_of_dvd_right
    (star_basis m α hu (idx_b m j).1 (idx_b m j).2 (idx_s m j) hd) _)

lemma shift_star {A B : F[X]} (α : F) {u : ℤ}
    (h0 : lin u ^ 6 ∣ A - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * B)
    (h1 : lin (u - 1) ^ 6 ∣ A - lin (u - 1) ^ 2 * (1 + 15 * C α * lin (u - 1) ^ 2) * B) :
    lin u ^ 6 ∣ A.comp (lin 1) * B - A * B.comp (lin 1) := by
  have h1' := comp_dvd_comp h1 (lin 1)
  simp only [sub_comp, mul_comp, pow_comp, add_comp, one_comp, C_comp, lin_comp_lin, ofNat_comp,
    Nat.cast_ofNat, sub_add_cancel] at h1'
  have e : A.comp (lin 1) * B - A * B.comp (lin 1)
      = (A.comp (lin 1) - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * B.comp (lin 1)) * B
        - (A - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * B) * B.comp (lin 1) := by ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_left h1' _) (dvd_mul_of_dvd_left h0 _)

end Poly

/-! ### Small products of linear factors -/

section Lin

variable {F : Type*} [Field F]

lemma monic_lin_mul (u v : ℤ) : (lin u * lin v : F[X]).Monic := (lin_monic u).mul (lin_monic v)

lemma natDegree_lin_mul (u v : ℤ) : (lin u * lin v : F[X]).natDegree = 2 := by
  rw [(lin_monic u).natDegree_mul (lin_monic v), lin_natDegree, lin_natDegree]

lemma monic_P (a b c d : ℤ) : ((lin a * lin b) ^ 2 * (lin c * lin d) : F[X]).Monic :=
  ((monic_lin_mul a b).pow 2).mul (monic_lin_mul c d)

lemma natDegree_P (a b c d : ℤ) : ((lin a * lin b) ^ 2 * (lin c * lin d) : F[X]).natDegree = 6 := by
  rw [((monic_lin_mul a b).pow 2).natDegree_mul (monic_lin_mul c d),
    (monic_lin_mul a b).natDegree_pow, natDegree_lin_mul, natDegree_lin_mul]

lemma lin_dvd_iff (u : ℤ) (p : F[X]) : lin u ∣ p ↔ p.eval (-(u : F)) = 0 := by
  rw [lin_eq_sub, dvd_iff_isRoot, IsRoot.def]

lemma Sp_monic (m : ℕ) : (Sp m : F[X]).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_lin_mul _ _)

lemma natDegree_Sp (m : ℕ) : (Sp m : F[X]).natDegree = 4 * m := by
  rw [Sp, natDegree_prod_of_monic _ _ (fun _ _ => monic_lin_mul _ _)]
  simp only [natDegree_lin_mul, sum_const, card_range, smul_eq_mul]
  ring

end Lin

/-! ### Modulo `q` -/

section Modq

variable {q : ℕ} [Fact q.Prime]

lemma lin_eval_neg (u v : ℤ) :
    (lin v : (ZMod q)[X]).eval (-(u : ZMod q)) = ((v - u : ℤ) : ZMod q) := by
  rw [eval_lin]; push_cast; ring

/-- A polynomial `A/B` of small degree which is invariant under `t ↦ t+1` is constant. -/
lemma shift_const (A B : (ZMod q)[X]) (hB : B ≠ 0) (hA : A.natDegree < q) (hBq : B.natDegree < q)
    (h : A.comp (lin 1) * B = A * B.comp (lin 1)) : ∃ c, A = C c * B := by
  have hcomp : ∀ k : ℕ, A.comp (lin (k : ℤ)) * B = A * B.comp (lin (k : ℤ)) := by
    intro k
    induction k with
    | zero => simp [lin_zero]
    | succ k ih =>
      have h1 := congrArg (fun p => p.comp (lin (k : ℤ))) h
      simp only [mul_comp, comp_assoc, lin_comp_lin] at h1
      have hne : B.comp (lin (k : ℤ)) ≠ 0 := comp_lin_ne_zero hB _
      apply mul_left_cancel₀ hne
      rw [show (((k + 1 : ℕ) : ℤ)) = 1 + k by push_cast; ring]
      linear_combination B * h1 + B.comp (lin (1 + (k : ℤ))) * ih
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, B.eval x₀ ≠ 0 := by
    by_contra hall
    simp only [ne_eq, not_exists, not_not] at hall
    exact hB (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' B univ (fun x _ => hall x)
      (by rw [card_univ, ZMod.card]; exact hBq))
  have hP : C (B.eval x₀) * A - C (A.eval x₀) * B = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
    · intro y _
      have := congrArg (eval x₀) (hcomp (y - x₀).val)
      simp only [eval_mul, eval_comp, eval_lin, Int.cast_natCast, ZMod.natCast_zmod_val,
        add_sub_cancel] at this
      simp only [eval_sub, eval_mul, eval_C]
      linear_combination this
    · rw [card_univ, ZMod.card]
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hA
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hBq
  refine ⟨A.eval x₀ / B.eval x₀, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.2 hx₀)
  have e : C (B.eval x₀) * C (A.eval x₀ / B.eval x₀) = C (A.eval x₀) := by
    rw [← C_mul, mul_div_cancel₀ _ hx₀]
  linear_combination hP - B * e

/-- Interpolation: the `O_{b,s}` are independent on the nodes `6m < n ≤ 8m`. -/
theorem O_indep68 (m : ℕ) (hq : q = 24 * m + 1) (c : Idx m → ZMod q)
    (h : ∀ n ∈ Ioc (6 * m) (8 * m), ∑ i, c i * Of (i.1 + 1) (i.2 + 1) (n : ZMod q) = 0) :
    c = 0 := by
  classical
  have hcard : 2 * m ≤ ((Ioc (6 * m) (8 * m)).image (fun n : ℕ => (n : ZMod q) ^ 2)).card := by
    rw [card_image_of_injOn, Nat.card_Ioc]
    · omega
    intro n1 hn1 n2 hn2 h12
    simp only [coe_Ioc, Set.mem_Ioc] at hn1 hn2
    exact eq_of_sq_eq (by omega) (by omega) (by omega) (by omega) h12
  have hinj : Function.Injective (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) := by
    intro a b hab
    have := eq_of_sq_eq (q := q) (by omega) (by omega) (by omega) (by omega) hab
    exact Fin.ext (by omega)
  have hpos : ∀ n ∈ Ioc (6 * m) (8 * m), ∀ a : Fin m,
      (n : ZMod q) + (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 ∧
      (n : ZMod q) - (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro n hn a
    rw [mem_Ioc] at hn
    have := a.isLt
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
  refine key_indep (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) hinj
    (fun _ => 2) ?_
    (fun a => Polynomial.C (-4 * (((a : ℕ) + 1 : ℕ) : ZMod q)))
    (fun a => (Polynomial.natDegree_C _).le.trans zero_le_one) ?_ c _ hcard ?_
  · intro a
    have h2 : ((2 : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    exact_mod_cast h2
  · intro a
    have h4 : ((4 * ((a : ℕ) + 1) : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0; apply h4
    simp only [Polynomial.eval_C] at h0
    push_cast at h0 ⊢; linear_combination -h0
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    have hn0 := congrArg
      (· * ∏ b : Fin m, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) (h n hn)
    simp only [zero_mul, sum_mul, Fintype.sum_prod_type, Fin.sum_univ_two] at hn0
    have hnz : (n : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by rw [mem_Ioc] at hn; omega) (by rw [mem_Ioc] at hn; omega)
    refine (mul_eq_zero.1 ?_).resolve_left hnz
    rw [← hn0, mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_prod_erase univ _ (mem_univ a)]
    obtain ⟨h1, h2⟩ := hpos n hn a
    have e1 := Of_one _ _ h1 h2
    have e2 := Of_two _ _ h1 h2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, Polynomial.eval_C]
    linear_combination
      (-(c (a, 0)) * ∏ b ∈ univ.erase a,
        ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e1
      - (c (a, 1) * ∏ b ∈ univ.erase a,
        ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e2

lemma Sp_eval_ne (m : ℕ) (hq : q = 24 * m + 1) {u : ℤ} (hu : u ∈ poles m) :
    (Sp m : (ZMod q)[X]).eval (-(u : ZMod q)) ≠ 0 := by
  rw [Sp, eval_prod, prod_ne_zero_iff]
  intro i hi
  rw [mem_range] at hi
  rw [mem_poles] at hu
  rw [eval_mul, lin_eval_neg, lin_eval_neg]
  exact mul_ne_zero (intCast_ne_zero _ (by omega) (by omega) (by omega))
    (intCast_ne_zero _ (by omega) (by omega) (by omega))

lemma Sp_dvd (m : ℕ) (hq : q = 24 * m + 1) (h : (ZMod q)[X])
    (hr : ∀ i < 2 * m, h.eval ((6 * m + 1 + i : ℕ) : ZMod q) = 0 ∧
      h.eval (-((6 * m + 1 + i : ℕ) : ZMod q)) = 0) : Sp m ∣ h := by
  rw [Sp]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only [Function.onFun]
    apply IsCoprime.mul_left
    · apply lin_coprime
      rw [eval_mul, lin_eval_neg, lin_eval_neg]
      exact mul_ne_zero (intCast_ne_zero _ (by omega) (by omega) (by omega))
        (intCast_ne_zero _ (by omega) (by omega) (by omega))
    · apply lin_coprime
      rw [eval_mul, lin_eval_neg, lin_eval_neg]
      exact mul_ne_zero (intCast_ne_zero _ (by omega) (by omega) (by omega))
        (intCast_ne_zero _ (by omega) (by omega) (by omega))
  · intro i hi
    rw [mem_range] at hi
    apply IsCoprime.mul_dvd
    · apply lin_coprime
      rw [lin_eval_neg]
      exact intCast_ne_zero _ (by omega) (by omega) (by omega)
    · rw [lin_dvd_iff]
      have := (hr i hi).1
      push_cast at this ⊢
      simpa using this
    · rw [lin_dvd_iff]
      have := (hr i hi).2
      push_cast at this ⊢
      simpa using this

theorem main_contra (m : ℕ) (hm : 4 ≤ m) (hq : q = 24 * m + 1) (α : ZMod q)
    (η : Idx m → ZMod q) (hη : η ≠ 0)
    (hK : ∀ n ∈ Ioc (6 * m) (8 * m),
      ∑ j, Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) ((n : ℕ) : ZMod q) * η j = 0)
    (hC : ∀ i : Fin 6, ∑ j, (Ht m α (((j.1 : ℕ) + 1 : ℕ) : ℤ) ((j.2 : ℕ) + 1)).coeff
      (8 * m - 1 - 2 * (i : ℕ)) * η j = 0) : False := by
  classical
  have hd : ∀ v ∈ poles m, ∀ w ∈ poles m, v ≠ w → ((v - w : ℤ) : ZMod q) ≠ 0 := by
    intro v hv w hw hvw
    rw [mem_poles] at hv hw
    exact intCast_ne_zero _ (sub_ne_zero.2 hvw) (by omega) (by omega)
  have hnode : ∀ n ∈ Ioc (6 * m) (8 * m), ∀ u ∈ poles m,
      ((n : ℕ) : ZMod q) + ((u : ℤ) : ZMod q) ≠ 0 := by
    intro n hn u hu
    rw [mem_Ioc] at hn; rw [mem_poles] at hu
    have := intCast_ne_zero (q := q) ((n : ℤ) + u) (by omega) (by omega) (by omega)
    push_cast at this; exact this
  have hDn : ∀ n ∈ Ioc (6 * m) (8 * m), (Dp m : (ZMod q)[X]).eval ((n : ℕ) : ZMod q) ≠ 0 := by
    intro n hn
    rw [eval_Dp, prod_ne_zero_iff]
    exact fun u hu => hnode n hn u hu
  have inj : (∀ n ∈ Ioc (6 * m) (8 * m), (gt m η).eval ((n : ℕ) : ZMod q) = 0) → η = 0 := by
    intro h0
    apply O_indep68 m hq η
    intro n hn
    have := eval_gt m η (hnode n hn)
    rw [h0 n hn] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (hDn n hn))
  have hhn : ∀ n ∈ Ioc (6 * m) (8 * m), (ht m α η).eval ((n : ℕ) : ZMod q) = 0 := by
    intro n hn
    rw [eval_ht m α η (hnode n hn)]
    have e : ∑ j, η j * Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) ((n : ℕ) : ZMod q) = 0 := by
      rw [← hK n hn]; exact sum_congr rfl (fun j _ => mul_comm _ _)
    rw [e, mul_zero]
  have hodd := ht_negX m α η
  have hhn' : ∀ n ∈ Ioc (6 * m) (8 * m), (ht m α η).eval (-((n : ℕ) : ZMod q)) = 0 := by
    intro n hn
    have := congrArg (eval ((n : ℕ) : ZMod q)) hodd
    rw [eval_comp, eval_neg, eval_X, eval_neg, hhn n hn, neg_zero] at this
    exact this
  have h2 : (2 : ZMod q) ≠ 0 := by
    have := intCast_ne_zero (q := q) 2 (by norm_num) (by omega) (by omega)
    exact_mod_cast this
  have hhdeg : (ht m α η).natDegree ≤ 8 * m - 13 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_cases hN1 : 8 * m - 1 < N
    · exact coeff_eq_zero_of_natDegree_lt ((natDegree_ht m α η).trans_lt hN1)
    rcases Nat.even_or_odd N with he | ho
    · exact coeff_eq_zero_of_odd_poly hodd h2 he
    · obtain ⟨k, hk⟩ := ho
      have hi : 4 * m - 1 - k < 6 := by omega
      have := hC ⟨4 * m - 1 - k, hi⟩
      rw [show 8 * m - 1 - 2 * (4 * m - 1 - k) = N by omega] at this
      rw [ht, finsetSum_coeff, ← this]
      exact sum_congr rfl (fun j _ => by rw [coeff_C_mul, mul_comm])
  have hgdeg := natDegree_gt m η
  have hstar : ∀ u ∈ poles m, lin u ^ 6 ∣ Dp m ^ 2 * gt m η
      - lin u ^ 2 * (1 + 15 * C α * lin u ^ 2) * ht m α η := fun u hu => star_comb m α η hu hd
  have hDxu : ∀ u ∈ poles m, (Dx m u ^ 2 : (ZMod q)[X]).eval (-(u : ZMod q)) ≠ 0 := by
    intro u hu
    rw [eval_pow, Dx, eval_prod]
    refine pow_ne_zero _ (prod_ne_zero_iff.2 (fun v hv => ?_))
    rw [lin_eval_neg]
    exact hd v (mem_erase.1 hv).2 u hu (mem_erase.1 hv).1
  have hinj : ∀ s ⊆ poles m, Set.InjOn (fun u : ℤ => -(u : ZMod q)) s := by
    intro s hs a ha b hb hab
    by_contra hne
    apply hd a (hs ha) b (hs hb) hne
    simp only [neg_inj] at hab
    push_cast; rw [hab, sub_self]
  obtain ⟨L, hL⟩ := Sp_dvd m hq (ht m α η) (fun i hi =>
    ⟨hhn _ (by rw [mem_Ioc]; omega), hhn' _ (by rw [mem_Ioc]; omega)⟩)
  generalize gt m η = g at *
  generalize ht m α η = h at *
  subst hL
  by_cases hh0 : Sp m * L = 0
  · apply hη; apply inj
    have hg0 : g = 0 := by
      by_contra hg
      have hroot : ∀ r ∈ (poles m).image (fun u : ℤ => -(u : ZMod q)), (X - C r) ^ 4 ∣ g := by
        intro r hr
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hr
        have h6 := hstar u hu
        rw [hh0, mul_zero, sub_zero, Dp_eq m hu, mul_pow, mul_assoc] at h6
        have := cancel_lin (hDxu u hu) h6
        rwa [lin_eq_sub] at this
      have := root_count _ 4 _ hg hroot
      rw [card_image_of_injOn (hinj _ subset_rfl), card_poles] at this
      omega
    intro n hn; rw [hg0, eval_zero]
  have hL0 : L ≠ 0 := by rintro rfl; exact hh0 (mul_zero _)
  have hg0 : g ≠ 0 := fun hg => hη (inj (fun n hn => by rw [hg, eval_zero]))
  have hLdeg : L.natDegree ≤ 4 * m - 13 := by
    have := hhdeg
    rw [(Sp_monic m).natDegree_mul' hL0, natDegree_Sp] at this
    omega
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : (ZMod q)[X], Δ =
      (lin 0 * lin ((m : ℤ) + 1)) ^ 2 * (lin (-((8 * m : ℕ) : ℤ)) * lin ((6 * m + 1 : ℕ) : ℤ))
        * g.comp (lin 1) * L
      - (lin 1 * lin (-(m : ℤ))) ^ 2 * (lin (-((6 * m : ℕ) : ℤ)) * lin ((8 * m + 1 : ℕ) : ℤ))
        * g * L.comp (lin 1) := ⟨_, rfl⟩
  have hid : ((Dp m ^ 2 * g).comp (lin 1) * (Sp m * L) - Dp m ^ 2 * g * (Sp m * L).comp (lin 1))
      * ((lin 1 * lin (-(m : ℤ))) ^ 2 * (lin (-((8 * m : ℕ) : ℤ)) * lin ((6 * m + 1 : ℕ) : ℤ)))
      = Dp m ^ 2 * Sp m * Δ := by
    have hD := Dp_shift (F := ZMod q) m
    have hS := Sp_shift (F := ZMod q) m
    rw [hΔ]
    simp only [mul_comp, pow_comp]
    linear_combination ((lin (-((8 * m : ℕ) : ℤ)) * lin ((6 * m + 1 : ℕ) : ℤ)) * g.comp (lin 1)
        * Sp m * L * ((Dp m).comp (lin 1) * (lin 1 * lin (-(m : ℤ)))
          + Dp m * (lin 0 * lin ((m : ℤ) + 1)))) * hD
      - (Dp m ^ 2 * g * L.comp (lin 1) * (lin 1 * lin (-(m : ℤ))) ^ 2) * hS
  have hdiv : ∀ u ∈ ((poles m).erase 1).erase (-(m : ℤ)), lin u ^ 4 ∣ Δ := by
    intro u hu
    have hu' : u ∈ poles m := mem_of_mem_erase (mem_of_mem_erase hu)
    have hu1 : u - 1 ∈ poles m := by
      simp only [mem_erase, mem_poles] at hu ⊢; omega
    have h6 := dvd_mul_of_dvd_left (shift_star α (hstar u hu') (hstar (u - 1) hu1))
      ((lin 1 * lin (-(m : ℤ))) ^ 2 * (lin (-((8 * m : ℕ) : ℤ)) * lin ((6 * m + 1 : ℕ) : ℤ)))
    rw [hid, show Dp m ^ 2 * Sp m * Δ = lin u ^ 2 * ((Dx m u ^ 2 * Sp m) * Δ) by
      rw [Dp_eq m hu']; ring] at h6
    refine cancel_lin ?_ h6
    rw [eval_mul]
    exact mul_ne_zero (hDxu u hu') (Sp_eval_ne m hq hu')
  by_cases hΔ0 : Δ = 0
  · have hc : ((lin 1 * lin (-(m : ℤ))) ^ 2 *
        (lin (-((8 * m : ℕ) : ℤ)) * lin ((6 * m + 1 : ℕ) : ℤ)) : (ZMod q)[X]) ≠ 0 :=
      (monic_P _ _ _ _).ne_zero
    have hAB : (Dp m ^ 2 * g).comp (lin 1) * (Sp m * L)
        = Dp m ^ 2 * g * (Sp m * L).comp (lin 1) := by
      have := hid
      rw [hΔ0, mul_zero] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hc)
    have hAdeg : (Dp m ^ 2 * g).natDegree < q := by
      have := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 (natDegree_Dp (F := ZMod q) m).le)
        hgdeg
      omega
    have hBdeg : (Sp m * L).natDegree < q := by omega
    obtain ⟨c, hc'⟩ := shift_const _ _ hh0 hAdeg hBdeg hAB
    apply hη; apply inj; intro n hn
    have e : (C c * (Sp m * L)).eval ((n : ℕ) : ZMod q) = 0 := by
      rw [eval_mul, hhn n hn, mul_zero]
    rw [← hc', eval_mul, eval_pow] at e
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (hDn n hn))
  have h1 := root_count ((((poles m).erase 1).erase (-(m : ℤ))).image
    (fun u : ℤ => -(u : ZMod q))) 4 Δ hΔ0 (by
      intro r hr
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hr
      have := hdiv u hu
      rwa [lin_eq_sub] at this)
  rw [card_image_of_injOn (hinj _ ((erase_subset _ _).trans (erase_subset _ _))),
    card_erase_of_mem (by simp only [mem_erase, mem_poles]; omega),
    card_erase_of_mem (by simp only [mem_poles]; omega), card_poles] at h1
  have h2 := natDegree_delta_lt (monic_P _ _ _ _) (monic_P _ _ _ _)
    (by rw [natDegree_P, natDegree_P]) hg0 hL0 (hΔ ▸ hΔ0)
  rw [← hΔ, natDegree_P] at h2
  omega

end Modq

end KernelAux

theorem Hmat_rank (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (hq : q = 24 * m + 1) (α : ZMod q) :
    2 * m ≤ (Hmat m q α).rank + 6 := by
  classical
  by_cases hm4 : m ≤ 3
  · omega
  replace hm4 : 3 < m := Nat.lt_of_not_le hm4
  have hK : Module.finrank (ZMod q) (LinearMap.ker (Hmat m q α).mulVecLin) ≤ 6 := by
    by_contra hcon
    replace hcon : 6 < Module.finrank (ZMod q) (LinearMap.ker (Hmat m q α).mulVecLin) :=
      Nat.lt_of_not_le hcon
    let K := LinearMap.ker (Hmat m q α).mulVecLin
    let Cm : Matrix (Fin 6) (Idx m) (ZMod q) := fun i j =>
      (KernelAux.Ht m α (((j.1 : ℕ) + 1 : ℕ) : ℤ) ((j.2 : ℕ) + 1)).coeff (8 * m - 1 - 2 * (i : ℕ))
    let f : K →ₗ[ZMod q] (Fin 6 → ZMod q) := Cm.mulVecLin.comp K.subtype
    have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    have hxK : (Hmat m q α).mulVec (x : Idx m → ZMod q) = 0 := LinearMap.mem_ker.1 x.2
    have hxC : Cm.mulVec (x : Idx m → ZMod q) = 0 := LinearMap.mem_ker.1 hx
    refine KernelAux.main_contra m (by omega) hq α (x : Idx m → ZMod q) ?_ ?_ ?_
    · intro h0; exact hx0 (Subtype.ext h0)
    · intro n hn
      have := congrFun hxK ⟨n, hn⟩
      simpa [Matrix.mulVec, dotProduct, Hmat] using this
    · intro i
      have := congrFun hxC i
      simpa [Matrix.mulVec, dotProduct, Cm] using this
  have h := (Hmat m q α).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  rw [Matrix.rank]
  omega

end LinIndep
