/-
Lemma 4.2 of the note: at a prime `q = 24m+1` satisfying the relation, `M_m` has a minor of size at
least `2m - 6` which is not divisible by `q`; in particular it is nonzero.
-/
import LinIndep.MLL
import LinIndep.Kernel
import NonWolstenholme.Interp

open Finset

namespace LinIndep

open NonWolstenholme

namespace SeedAux

/-! ### A matrix of rank `r` over a field has an invertible `r × r` submatrix -/

section Minor

variable {K : Type*} [Field K]

theorem exists_rows {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N K) (r : ℕ)
    (hr : r ≤ A.rank) :
    ∃ I : Fin r → M, Function.Injective I ∧ LinearIndependent K (A.submatrix I id).row := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : A.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli]
  let g : Fin r → κ := fun k => (Fintype.equivFin κ).symm (Fin.castLE (hr.trans hcard.le) k)
  have hg : Function.Injective g := by
    intro x y hxy
    have := (Fintype.equivFin κ).symm.injective hxy
    exact Fin.castLE_injective _ this
  refine ⟨a ∘ g, ha.comp hg, ?_⟩
  exact hli.comp g hg

theorem exists_minor {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N K) :
    ∃ (I : Fin A.rank → M) (J : Fin A.rank → N), Function.Injective I ∧
      Function.Injective J ∧ (A.submatrix I J).det ≠ 0 := by
  obtain ⟨I, hI, hli⟩ := exists_rows A A.rank le_rfl
  have hB : (A.submatrix I id).rank = A.rank := by
    rw [hli.rank_matrix, Fintype.card_fin]
  obtain ⟨J, hJ, hli2⟩ := exists_rows (A.submatrix I id).transpose A.rank
    (by rw [Matrix.rank_transpose, hB])
  refine ⟨I, J, hI, hJ, ?_⟩
  have hu := Matrix.linearIndependent_row_iff_isUnit.1 hli2
  have hC : ((A.submatrix I id).transpose.submatrix J id) = (A.submatrix I J).transpose := by
    ext k l; rfl
  rw [hC, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] at hu
  exact hu.ne_zero

end Minor

/-! ### Reduction of rational values modulo `q` -/

section Red

variable {q : ℕ} [Fact q.Prime]

/-- `x` is `q`-integral and reduces to `y`. -/
def G (q : ℕ) [Fact q.Prime] (x : ℚ) (y : ZMod q) : Prop := x ∈ Zp q ∧ (x : ZMod q) = y

theorem G_add {x x' : ℚ} {y y' : ZMod q} (h : G q x y) (h' : G q x' y') :
    G q (x + x') (y + y') :=
  ⟨add_mem h.1 h'.1, by
    rw [Rat.cast_add_of_ne_zero (den_ne_zero_of_mem q h.1) (den_ne_zero_of_mem q h'.1), h.2,
      h'.2]⟩

theorem G_mul {x x' : ℚ} {y y' : ZMod q} (h : G q x y) (h' : G q x' y') :
    G q (x * x') (y * y') :=
  ⟨mul_mem h.1 h'.1, by
    rw [Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem q h.1) (den_ne_zero_of_mem q h'.1), h.2,
      h'.2]⟩

theorem G_neg {x : ℚ} {y : ZMod q} (h : G q x y) : G q (-x) (-y) :=
  ⟨neg_mem h.1, by rw [Rat.cast_neg, h.2]⟩

theorem G_sub {x x' : ℚ} {y y' : ZMod q} (h : G q x y) (h' : G q x' y') :
    G q (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using G_add h (G_neg h')

theorem G_nat (n : ℕ) : G q (n : ℚ) (n : ZMod q) := ⟨natCast_mem _ n, Rat.cast_natCast n⟩

theorem G_int (n : ℤ) : G q (n : ℚ) (n : ZMod q) := ⟨intCast_mem _ n, Rat.cast_intCast n⟩

theorem G_zero : G q 0 0 := by simpa using G_nat (q := q) 0

theorem G_one : G q 1 1 := by simpa using G_nat (q := q) 1

theorem G_two : G q 2 2 := by simpa using G_nat (q := q) 2

theorem G_fifteen : G q 15 15 := by simpa using G_nat (q := q) 15

theorem G_self {x : ℚ} (hx : x ∈ Zp q) : G q x (x : ZMod q) := ⟨hx, rfl⟩

theorem G_pow {x : ℚ} {y : ZMod q} (h : G q x y) (k : ℕ) : G q (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using G_one
  | succ k ih => simpa only [pow_succ] using G_mul ih h

theorem G_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod q)
    (h : ∀ i ∈ s, G q (f i) (g i)) : G q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact G_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem G_inv {x : ℚ} {y : ZMod q} (h : G q x y) (hy : y ≠ 0) : G q x⁻¹ y⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hy
    rw [← h.2, Rat.cast_zero]
  have hmem : x⁻¹ ∈ Zp q := by
    rw [mem_Zp, Rat.den_inv_of_ne_zero hx0]
    intro hd
    apply hy
    rw [← h.2, Rat.cast_def]
    have : (x.num : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.num q).2 (Int.natCast_dvd.2 hd)
    rw [this, zero_div]
  refine ⟨hmem, ?_⟩
  have h1 := G_mul (G_self hmem) h
  rw [inv_mul_cancel₀ hx0] at h1
  have h2 : ((x⁻¹ : ℚ) : ZMod q) * y = 1 := by
    rw [← h1.2, Rat.cast_one]
  exact eq_inv_of_mul_eq_one_left h2

theorem intCast_ne_zero {k : ℤ} (h0 : k ≠ 0) (h : k.natAbs < q) : (k : ZMod q) ≠ 0 := by
  intro hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hk
  exact absurd (Nat.le_of_dvd (by omega) hk) (by omega)

theorem G_Ef {t : ℚ} {t' : ZMod q} (ht : G q t t') (a r : ℕ) (h1 : t' + a ≠ 0)
    (h2 : t' - a ≠ 0) : G q (Ef a r t) (Ef a r t') := by
  unfold Ef
  exact G_add (G_pow (G_inv (G_add ht (G_nat a)) h1) r)
    (G_mul (G_pow (G_neg G_one) r) (G_pow (G_inv (G_sub ht (G_nat a)) h2) r))

theorem G_Of {t : ℚ} {t' : ZMod q} (ht : G q t t') (a r : ℕ) (h1 : t' + a ≠ 0)
    (h2 : t' - a ≠ 0) : G q (Of a r t) (Of a r t') := by
  unfold Of
  exact G_sub (G_pow (G_inv (G_add ht (G_nat a)) h1) r)
    (G_mul (G_pow (G_neg G_one) r) (G_pow (G_inv (G_sub ht (G_nat a)) h2) r))

theorem G_Uf (m : ℕ) {t : ℚ} {t' : ZMod q} (ht : G q t t')
    (hpol : ∀ z ∈ poles m, t' + (z : ZMod q) ≠ 0) : G q (Uf m t) (Uf m t') := by
  unfold Uf
  exact G_sum _ _ _ fun z hz => G_pow (G_inv (G_add ht (G_int z)) (hpol z hz)) 2

theorem G_lam (m : ℕ) (b : ℤ) (hd : ∀ z ∈ (poles m).erase b, ((z - b : ℤ) : ZMod q) ≠ 0) :
    G q (lam m b) (lam m b) := by
  unfold lam
  simp only [Ring.inverse_eq_inv']
  exact G_sum _ _ _ fun z hz => G_pow (G_inv (G_int _) (hd z hz)) 2

theorem G_mu (m : ℕ) (b : ℤ) (hd : ∀ z ∈ (poles m).erase b, ((z - b : ℤ) : ZMod q) ≠ 0) :
    G q (mu m b) (mu m b) := by
  unfold mu
  simp only [Ring.inverse_eq_inv']
  exact G_mul (G_neg G_two) (G_sum _ _ _ fun z hz => G_pow (G_inv (G_int _) (hd z hz)) 3)

theorem G_Hf (m : ℕ) {α : ℚ} {α' : ZMod q} (hα : G q α α') (b s : ℕ) {t : ℚ} {t' : ZMod q}
    (ht : G q t t') (hpol : ∀ z ∈ poles m, t' + (z : ZMod q) ≠ 0)
    (hd : ∀ z ∈ (poles m).erase (b : ℤ), ((z - b : ℤ) : ZMod q) ≠ 0) (h1 : t' + b ≠ 0)
    (h2 : t' - b ≠ 0) : G q (Hf m α b s t) (Hf m α' b s t') := by
  unfold Hf
  refine G_sub (G_mul (G_sub (G_sub (G_Uf m ht hpol) (G_lam m b hd)) (G_mul G_fifteen hα))
    (G_Of ht b s h1 h2)) ?_
  split_ifs
  · exact G_mul (G_mu m b hd) (G_Of ht b 1 h1 h2)
  · exact G_zero

end Red

/-! ### The even functions are independent on the nodes `6m < n ≤ 8m` -/

theorem E_indep' (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Idx m → ZMod q)
    (h : ∀ n ∈ Ioc (6 * m) (8 * m), ∑ i, c i * Ef (i.1 + 1) (i.2 + 1) (n : ZMod q) = 0) :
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

/-- The values `E_{a,r}(n)` at the nodes `6m < n ≤ 8m`. -/
noncomputable def Emat (m q : ℕ) [Fact q.Prime] :
    Matrix (Ioc (6 * m) (8 * m)) (Idx m) (ZMod q) :=
  fun n i => Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (((n : ℕ) : ZMod q))

theorem rank_EH (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (α : ZMod q) :
    ((Emat m q).transpose * Hmat m q α).rank = (Hmat m q α).rank := by
  classical
  have hcard : Fintype.card (Idx m) = Fintype.card (Ioc (6 * m) (8 * m)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.card_Ioc]
    omega
  let e : Idx m ≃ Ioc (6 * m) (8 * m) := Fintype.equivOfCardEq hcard
  let A : Matrix (Idx m) (Idx m) (ZMod q) := (Emat m q).transpose.submatrix id e
  have hsplit : (Emat m q).transpose * Hmat m q α = A * (Hmat m q α).submatrix e id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    apply E_indep' m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simpa [Matrix.vecMul, dotProduct, A, Emat] using this
  rw [hsplit, Matrix.rank_mul_eq_right_of_det_ne_zero A _ hA]
  exact Matrix.rank_submatrix _ e (Equiv.refl _)

end SeedAux

open SeedAux in
theorem seed_minor (m : ℕ) (hm : 1 ≤ m) (q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (α β : ℚ)
    (hα : α ∈ Zp q) (hβ : β ∈ Zp q) (hrel : Rel α β q) :
    ∃ (n : ℕ) (I J : Fin n → Idx m), 2 * m ≤ n + 6 ∧ Function.Injective I ∧
      Function.Injective J ∧ ((Mq m α β).submatrix I J).det ≠ 0 := by
  classical
  have hq7 : 7 ≤ q := by omega
  have hmq : m < q := by omega
  -- the index sets of Lemma 3.3 at `p = q`
  have hpairs : pairs m q = ∅ := by
    ext a
    simp only [pairs, mem_filter, mem_Icc, Finset.notMem_empty, iff_false]
    omega
  have hS4 : Sset m q 4 = ∅ := by
    ext a
    simp only [Sset, mem_filter, mem_Icc, Finset.notMem_empty, iff_false]
    omega
  have hS3 : Sset m q 3 = ∅ := by
    ext a
    simp only [Sset, mem_filter, mem_Icc, Finset.notMem_empty, iff_false]
    omega
  have hN : Nset m q = Ioc (6 * m) (8 * m) := by
    ext n
    simp only [Nset, mem_filter, mem_Ioc]
    omega
  -- the unit vectors lie in the lattices
  have hsingle : ∀ i i' : Idx m, (Pi.single i (1 : ℚ) : Idx m → ℚ) i' ∈ Zp q := by
    intro i i'
    rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hcoll : ∀ i : Idx m, ¬ q ≤ m + ((i.1 : ℕ) + 1) := fun i => by
    have := i.1.isLt
    omega
  have hL : ∀ i : Idx m, InLam m q (Pi.single i 1) := fun i =>
    ⟨⟨hsingle i, fun i' h => absurd h (hcoll i')⟩, by simp [hpairs]⟩
  have hLO : ∀ j : Idx m, InLamO m q (Pi.single j 1) := fun j =>
    ⟨⟨hsingle j, fun j' h => absurd h (hcoll j')⟩, by simp [hpairs]⟩
  -- the reduction of the sample sum
  set α' : ZMod q := (α : ZMod q) with hα'
  set P := (Emat m q).transpose * Hmat m q α' with hP
  have hS : ∀ i j : Idx m, G q (∑ n ∈ Ioc (6 * m) (8 * m),
      Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (n : ℚ) * Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (n : ℚ))
      (P i j) := by
    intro i j
    have hPij : P i j = ∑ n ∈ Ioc (6 * m) (8 * m), Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
        ((n : ℕ) : ZMod q) * Hf m α' ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) ((n : ℕ) : ZMod q) := by
      simp only [hP, Matrix.mul_apply, Matrix.transpose_apply, Emat, Hmat]
      exact Finset.sum_coe_sort (Ioc (6 * m) (8 * m)) (fun n => Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
        ((n : ℕ) : ZMod q) * Hf m α' ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) ((n : ℕ) : ZMod q))
    rw [hPij]
    refine G_sum _ _ _ fun n hn => ?_
    rw [mem_Ioc] at hn
    have ha := i.1.isLt
    have hb := j.1.isLt
    refine G_mul (G_Ef (G_nat n) _ _ ?_ ?_) (G_Hf m (G_self hα) _ _ (G_nat n) ?_ ?_ ?_ ?_)
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · intro z hz
      simp only [poles, mem_erase, mem_Icc] at hz
      have : ((n : ℕ) : ZMod q) + (z : ZMod q) = (((n : ℤ) + z : ℤ) : ZMod q) := by push_cast; ring
      rw [this]
      exact intCast_ne_zero (by omega) (by omega)
    · intro z hz
      simp only [poles, mem_erase, mem_Icc] at hz
      exact intCast_ne_zero (by omega) (by omega)
    · rw [← Nat.cast_add]; exact natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]; exact natCast_ne_zero_of_lt (by omega) (by omega)
  -- Lemma 3.3 at `p = q` for the unit vectors
  have hM : ∀ i j : Idx m, G q (Mq m α β i j) (P i j) := by
    intro i j
    have h := mll m q hq7 hmq α β hα hβ hrel _ _ (hL i) (hLO j)
    have hbil : bil (Mq m α β) (Pi.single i 1) (Pi.single j 1) = Mq m α β i j := by
      simp [bil, Pi.single_apply]
    have hpair : pairSum m q (Pi.single i 1) (Pi.single j 1) = 0 := by
      simp [pairSum, hpairs]
    have hsamp : sampleSum m q α (Pi.single i 1) (Pi.single j 1) = ∑ n ∈ Ioc (6 * m) (8 * m),
        Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (n : ℚ) *
          Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (n : ℚ) := by
      simp [sampleSum, hS4, hS3, hN, fE, gH, Pi.single_apply]
    rw [hbil, hpair, hsamp, sub_zero] at h
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have heq : Mq m α β i j = (∑ n ∈ Ioc (6 * m) (8 * m),
        Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (n : ℚ) *
          Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (n : ℚ)) + (q : ℚ) * ((Mq m α β i j -
        ∑ n ∈ Ioc (6 * m) (8 * m), Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (n : ℚ) *
          Hf m α ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (n : ℚ)) / q) := by
      field_simp
      ring
    rw [heq]
    have := G_add (hS i j) (G_mul (G_nat q) (G_self h))
    rwa [ZMod.natCast_self, zero_mul, add_zero] at this
  -- `M_m` over `ℤ_(q)`
  let Mz : Matrix (Idx m) (Idx m) (Zp q) := fun i j => ⟨Mq m α β i j, (hM i j).1⟩
  have hsub : Mz.map (Zp q).subtype = Mq m α β := by
    ext i j
    rfl
  have hred : Mz.map (red q) = P := by
    ext i j
    exact (hM i j).2
  obtain ⟨I, J, hI, hJ, hdet⟩ := exists_minor P
  refine ⟨P.rank, I, J, ?_, hI, hJ, ?_⟩
  · rw [hP, rank_EH m q hq α']
    exact Hmat_rank m q hm hq α'
  · have h1 : ((Mq m α β).submatrix I J).det = (((Mz.submatrix I J).det : Zp q) : ℚ) := by
      rw [← hsub, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have h2 : red q (Mz.submatrix I J).det = (P.submatrix I J).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hred]
    rw [h1]
    intro h0
    apply hdet
    have h3 : (Mz.submatrix I J).det = 0 := Subtype.ext h0
    rw [← h2, h3, map_zero]

end LinIndep
