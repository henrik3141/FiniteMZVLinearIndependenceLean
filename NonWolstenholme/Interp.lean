/-
At a prime `q = 24m+1` the matrix `Gram m (4m)` is invertible: the even functions `E_{a,r}`
and the odd functions `O_{a,r}` are independent on the `2m` integers `2m < n ≤ 4m`.
-/
import NonWolstenholme.Basic

open Finset

namespace NonWolstenholme

section Helpers

lemma natCast_ne_zero_of_lt {q : ℕ} {x : ℕ} (h0 : 0 < x) (h : x < q) : (x : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

lemma eq_of_sq_eq {q : ℕ} [Fact q.Prime] {x y : ℕ} (hx : x < q) (hy : y < q) (h0 : 0 < x + y)
    (hxy : x + y < q) (h : (x : ZMod q) ^ 2 = (y : ZMod q) ^ 2) : x = y := by
  have : ((x : ZMod q) - y) * ((x + y : ℕ) : ZMod q) = 0 := by
    push_cast; linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  · exact absurd h1 (natCast_ne_zero_of_lt h0 hxy)

variable {F : Type*} [Field F]

lemma Ef_one (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Ef a 1 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = -2 * a * (t ^ 2 - (a : F) ^ 2) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Ef; field_simp; ring

lemma Ef_two (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Ef a 2 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = 2 * (t ^ 2 + (a : F) ^ 2) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Ef; field_simp; ring

lemma Of_one (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Of a 1 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = t * (2 * (t ^ 2 - (a : F) ^ 2)) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Of; field_simp; ring

lemma Of_two (a : ℕ) (t : F) (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) :
    Of a 2 t * (t ^ 2 - (a : F) ^ 2) ^ 2 = t * (-4 * a) := by
  have : t ^ 2 - (a : F) ^ 2 = (t + a) * (t - a) := by ring
  rw [this]; unfold Of; field_simp; ring

open Polynomial in
lemma key_indep {m : ℕ} (β : Fin m → F) (hβ : Function.Injective β)
    (u : Fin m → F) (hu : ∀ a, u a ≠ 0) (L : Fin m → F[X]) (hLdeg : ∀ a, (L a).natDegree ≤ 1)
    (hL : ∀ a, (L a).eval (β a) ≠ 0) (c : Idx m → F) (Y : Finset F) (hY : 2 * m ≤ Y.card)
    (hz : ∀ y ∈ Y, ∑ a, (c (a, 0) * u a * (y - β a) + c (a, 1) * (L a).eval y) *
        ∏ b ∈ univ.erase a, (y - β b) ^ 2 = 0) : c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext i; exact i.1.elim0
  let D : Fin m → F[X] := fun a => ∏ b ∈ univ.erase a, (X - C (β b)) ^ 2
  let T : Fin m → F[X] := fun a => C (c (a, 0) * u a) * (X - C (β a)) + C (c (a, 1)) * L a
  let S : F[X] := ∑ a, T a * D a
  have hev : ∀ y, S.eval y = ∑ a, (c (a, 0) * u a * (y - β a) + c (a, 1) * (L a).eval y) *
        ∏ b ∈ univ.erase a, (y - β b) ^ 2 := by
    intro y; simp [S, T, D, eval_finsetSum, eval_prod]
  have hDdeg : ∀ a, (D a).natDegree ≤ 2 * (m - 1) := by
    intro a
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ b ∈ univ.erase a, ((X - C (β b)) ^ 2).natDegree ≤ ∑ b ∈ univ.erase a, 2 := by
          apply sum_le_sum; intro b _; compute_degree
      _ = 2 * (m - 1) := by simp [card_erase_of_mem, mul_comm]
  have hTdeg : ∀ a, (T a).natDegree ≤ 1 := by
    intro a
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · compute_degree
    · exact (natDegree_C_mul_le _ _).trans (hLdeg a)
  have hSdeg : S.natDegree < 2 * m := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 1 + 2 * (m - 1)) ?_) (by omega)
    intro a _
    exact (natDegree_mul_le).trans (add_le_add (hTdeg a) (hDdeg a))
  have hS0 : S = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' S Y
    (fun y hy => by rw [hev]; exact hz y hy) (by omega)
  have hDa : ∀ a, (D a).eval (β a) ≠ 0 := by
    intro a
    simp only [D, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [prod_ne_zero_iff]
    intro b hb
    exact pow_ne_zero _ (sub_ne_zero.2 (fun h => (mem_erase.1 hb).1 (hβ h).symm))
  have hdvd : ∀ a, (X - C (β a)) ^ 2 ∣ ∑ b ∈ univ.erase a, T b * D b := by
    intro a
    apply dvd_sum
    intro b hb
    apply dvd_mul_of_dvd_right
    exact dvd_prod_of_mem _ (mem_erase.2 ⟨fun h => (mem_erase.1 hb).1 h.symm, mem_univ a⟩)
  have hc : ∀ a, c (a, 0) = 0 ∧ c (a, 1) = 0 := by
    intro a
    obtain ⟨R, hR⟩ := hdvd a
    have hsplit : (0 : F[X]) = T a * D a + (X - C (β a)) ^ 2 * R := by
      rw [← hR, ← hS0]
      exact (add_sum_erase _ _ (mem_univ a)).symm
    have h1 : c (a, 1) = 0 := by
      have := congrArg (eval (β a)) hsplit
      simp only [T, eval_zero, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero,
        zero_add, eval_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        add_zero] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact (mul_eq_zero.1 h).resolve_right (hL a)
      · exact absurd h (hDa a)
    have h0 : c (a, 0) = 0 := by
      have hfac : (X - C (β a)) * (C (c (a, 0) * u a) * D a + (X - C (β a)) * R) = 0 := by
        rw [hsplit]; simp only [T, h1, map_zero, zero_mul, add_zero]; ring
      have := (mul_eq_zero.1 hfac).resolve_left (X_sub_C_ne_zero _)
      have := congrArg (eval (β a)) this
      simp only [eval_zero, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul,
        add_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact (mul_eq_zero.1 h).resolve_right (hu a)
      · exact absurd h (hDa a)
    exact ⟨h0, h1⟩
  funext ⟨a, r⟩
  fin_cases r
  · exact (hc a).1
  · exact (hc a).2

end Helpers

theorem E_indep (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Idx m → ZMod q)
    (h : ∀ n ∈ Ioc (2 * m) (4 * m), ∑ i, c i * Ef (i.1 + 1) (i.2 + 1) (n : ZMod q) = 0) :
    c = 0 := by
  classical
  -- the squares of the nodes are distinct
  have hcard : 2 * m ≤ ((Ioc (2 * m) (4 * m)).image (fun n : ℕ => (n : ZMod q) ^ 2)).card := by
    rw [card_image_of_injOn, Nat.card_Ioc]
    · omega
    intro n1 hn1 n2 hn2 h12
    simp only [coe_Ioc, Set.mem_Ioc] at hn1 hn2
    exact eq_of_sq_eq (by omega) (by omega) (by omega) (by omega) h12
  have hinj : Function.Injective (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) := by
    intro a b hab
    have := eq_of_sq_eq (q := q) (by omega) (by omega) (by omega) (by omega) hab
    exact Fin.ext (by omega)
  have hpos : ∀ n ∈ Ioc (2 * m) (4 * m), ∀ a : Fin m,
      (n : ZMod q) + (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 ∧
      (n : ZMod q) - (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro n hn a
    rw [mem_Ioc] at hn
    have := a.isLt
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
  have hα : ∀ a : Fin m, (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := fun a =>
    natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
  refine key_indep (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) hinj
    (fun a => -2 * (((a : ℕ) + 1 : ℕ) : ZMod q)) ?_
    (fun a => Polynomial.C 2 * (Polynomial.X + Polynomial.C ((((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2)))
    (fun a => by compute_degree) ?_ c _ hcard ?_
  · intro a
    have h2 : ((2 * ((a : ℕ) + 1) : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0; apply h2; push_cast at h0 ⊢; linear_combination -h0
  · intro a
    have h4 : ((4 : ℕ) : ZMod q) ≠ 0 :=
      natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0
    have : ((4 : ℕ) : ZMod q) * (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2 = 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X] at h0
      push_cast at h0 ⊢; linear_combination h0
    rcases mul_eq_zero.1 this with h' | h'
    · exact h4 h'
    · exact hα a (pow_eq_zero_iff (by norm_num) |>.1 h')
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    have hn0 := congrArg (· * ∏ b : Fin m, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2)
      (h n hn)
    simp only [zero_mul, sum_mul, Fintype.sum_prod_type, Fin.sum_univ_two] at hn0
    rw [← hn0]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_prod_erase univ _ (mem_univ a)]
    obtain ⟨h1, h2⟩ := hpos n hn a
    have e1 := Ef_one _ _ h1 h2
    have e2 := Ef_two _ _ h1 h2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    linear_combination
      (-(c (a, 0)) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e1
      - (c (a, 1) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e2

theorem O_indep (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Idx m → ZMod q)
    (h : ∀ n ∈ Ioc (2 * m) (4 * m), ∑ i, c i * Of (i.1 + 1) (i.2 + 1) (n : ZMod q) = 0) :
    c = 0 := by
  classical
  -- the squares of the nodes are distinct
  have hcard : 2 * m ≤ ((Ioc (2 * m) (4 * m)).image (fun n : ℕ => (n : ZMod q) ^ 2)).card := by
    rw [card_image_of_injOn, Nat.card_Ioc]
    · omega
    intro n1 hn1 n2 hn2 h12
    simp only [coe_Ioc, Set.mem_Ioc] at hn1 hn2
    exact eq_of_sq_eq (by omega) (by omega) (by omega) (by omega) h12
  have hinj : Function.Injective (fun a : Fin m => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) := by
    intro a b hab
    have := eq_of_sq_eq (q := q) (by omega) (by omega) (by omega) (by omega) hab
    exact Fin.ext (by omega)
  have hpos : ∀ n ∈ Ioc (2 * m) (4 * m), ∀ a : Fin m,
      (n : ZMod q) + (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 ∧
      (n : ZMod q) - (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro n hn a
    rw [mem_Ioc] at hn
    have := a.isLt
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
  have hα : ∀ a : Fin m, (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := fun a =>
    natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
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
    have hn0 := congrArg (· * ∏ b : Fin m, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2)
      (h n hn)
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
      (-(c (a, 0)) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e1
      - (c (a, 1) * ∏ b ∈ univ.erase a, ((n : ZMod q) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2) ^ 2) * e2

theorem det_gram_ne_zero (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) :
    (Gram m (4 * m) : Matrix (Idx m) (Idx m) (ZMod q)).det ≠ 0 := by
  classical
  have hcard : Fintype.card (Idx m) = Fintype.card (Ioc (2 * m) (4 * m)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.card_Ioc]
    omega
  let e : Idx m ≃ Ioc (2 * m) (4 * m) := Fintype.equivOfCardEq hcard
  let A : Matrix (Idx m) (Idx m) (ZMod q) := fun i k =>
    Ef (i.1 + 1) (i.2 + 1) (((e k : ℕ)) : ZMod q)
  let B : Matrix (Idx m) (Idx m) (ZMod q) := fun k j =>
    Of (j.1 + 1) (j.2 + 1) (((e k : ℕ)) : ZMod q)
  have hG : (Gram m (4 * m) : Matrix (Idx m) (Idx m) (ZMod q)) = A * B := by
    ext i j
    have h24 : 2 * m ≤ 4 * m := by omega
    simp only [Gram, nodes, sgn, h24, ↓reduceIte, one_mul, A, B]
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e (fun n : Ioc (2 * m) (4 * m) =>
      Ef (i.1 + 1) (i.2 + 1) ((n : ℕ) : ZMod q) * Of (j.1 + 1) (j.2 + 1) ((n : ℕ) : ZMod q))).symm
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    apply E_indep m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simpa [Matrix.vecMul, dotProduct, A] using this
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    apply O_indep m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simp only [Matrix.mulVec, dotProduct, B, Equiv.apply_symm_apply, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hG, Matrix.det_mul]
  exact mul_ne_zero hA hB

end NonWolstenholme
