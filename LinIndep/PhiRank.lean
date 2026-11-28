/-
Lemma 3.2 of the note: the bilinear form `Φ` has rank at most four, with an explicit factorization
whose entries have denominators dividing a power of `6`.
-/
import LinIndep.Defs

open Finset Matrix

namespace LinIndep

/-- The left factor: rows `5, 6` of `Φ` are combinations of rows `1, …, 4`. -/
def PhiA : Matrix (Fin 6) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1;
    -47 / 144, -1 / 24, 47 / 144, -1 / 24; -1 / 24, 0, -53 / 144, 1 / 24]

/-- The right factor: the first four rows of `Φ`. -/
noncomputable def PhiB (e3 e4 : Bool) : Matrix (Fin 6) (Fin 4) ℚ :=
  fun j l => Phi e3 e4 (Fin.castLE (by norm_num) l) j

/-! ### Auxiliary computations

The four values of `Phi e3 e4` as explicit rational tables, computed entry by entry. -/

namespace PhiRankAux

def tab_ff : Matrix (Fin 6) (Fin 6) ℚ :=
  !![-295 / 36, 325 / 36, 9365 / 216, 280525 / 1296, 265 / 36, -235 / 36;
    325 / 36, -355 / 36, -11135 / 216, -347335 / 1296, -295 / 36, 265 / 36;
    9365 / 216, -10775 / 216, -226495 / 1296, -6066215 / 7776, -7955 / 216, 6545 / 216;
    282685 / 1296, -330415 / 1296, -6167735 / 7776,
      -157890655 / 46656, -234955 / 1296, 187225 / 1296;
    265 / 36, -295 / 36, -7775 / 216, -224335 / 1296, -235 / 36, 205 / 36;
    -235 / 36, 265 / 36, 6365 / 216, 177685 / 1296, 205 / 36, -175 / 36]

def tab_ft : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1041 / 4, -4131 / 4, -369 / 8, 1725 / 16, -255 / 4, 45 / 4;
    -4259 / 4, 16629 / 4, 2451 / 8, 2665 / 16, 1105 / 4, -255 / 4;
    -369 / 8, 2379 / 8, -2319 / 16, -23805 / 32, -105 / 8, 195 / 8;
    1581 / 16, 3329 / 16, -24109 / 32, -213495 / 64, -2395 / 16, 2185 / 16;
    -239 / 4, 1009 / 4, -109 / 8, -2335 / 16, 45 / 4, 5 / 4;
    41 / 4, -231 / 4, 191 / 8, 2085 / 16, 5 / 4, -15 / 4]

def tab_tf : Matrix (Fin 6) (Fin 6) ℚ :=
  !![-904 / 9, 2410 / 9, 2416 / 27, 22408 / 81, 370 / 9, -160 / 9;
    2572 / 9, -7075 / 9, -5128 / 27, -36334 / 81, -985 / 9, 370 / 9;
    2416 / 27, -4840 / 27, -16024 / 81, -196882 / 243, -1450 / 27, 970 / 27;
    23272 / 81, -36370 / 81, -201148 / 243, -2499949 / 729, -16735 / 81, 12385 / 81;
    343 / 9, -850 / 9, -1387 / 27, -15646 / 81, -160 / 9, 85 / 9;
    -151 / 9, 325 / 9, 934 / 27, 11647 / 81, 85 / 9, -55 / 9]

def tab_tt : Matrix (Fin 6) (Fin 6) ℚ :=
  !![168, -774, 0, 168, -30, 0;
    -788, 3381, 168, -14, 175, -30;
    0, 168, -168, -774, -30, 30;
    168, 14, -788, -3381, -175, 145;
    -29, 166, -29, -166, 0, 5;
    0, -29, 29, 137, 5, -5]

theorem Phi_ff_0 (j : Fin 6) : Phi false false 0 j = tab_ff 0 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ff] <;> norm_num

theorem Phi_ff_1 (j : Fin 6) : Phi false false 1 j = tab_ff 1 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ff] <;> norm_num

theorem Phi_ff_2 (j : Fin 6) : Phi false false 2 j = tab_ff 2 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ff] <;> norm_num

theorem Phi_ff_3 (j : Fin 6) : Phi false false 3 j = tab_ff 3 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ff] <;> norm_num

theorem Phi_ff_4 (j : Fin 6) : Phi false false 4 j = tab_ff 4 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ff] <;> norm_num

theorem Phi_ff_5 (j : Fin 6) : Phi false false 5 j = tab_ff 5 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ff] <;> norm_num

theorem Phi_ff : Phi false false = tab_ff := by
  ext i j
  fin_cases i
  exacts [Phi_ff_0 j, Phi_ff_1 j, Phi_ff_2 j, Phi_ff_3 j, Phi_ff_4 j, Phi_ff_5 j]

theorem Phi_ft_0 (j : Fin 6) : Phi false true 0 j = tab_ft 0 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ft] <;> norm_num

theorem Phi_ft_1 (j : Fin 6) : Phi false true 1 j = tab_ft 1 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ft] <;> norm_num

theorem Phi_ft_2 (j : Fin 6) : Phi false true 2 j = tab_ft 2 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ft] <;> norm_num

theorem Phi_ft_3 (j : Fin 6) : Phi false true 3 j = tab_ft 3 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ft] <;> norm_num

theorem Phi_ft_4 (j : Fin 6) : Phi false true 4 j = tab_ft 4 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ft] <;> norm_num

theorem Phi_ft_5 (j : Fin 6) : Phi false true 5 j = tab_ft 5 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_ft] <;> norm_num

theorem Phi_ft : Phi false true = tab_ft := by
  ext i j
  fin_cases i
  exacts [Phi_ft_0 j, Phi_ft_1 j, Phi_ft_2 j, Phi_ft_3 j, Phi_ft_4 j, Phi_ft_5 j]

theorem Phi_tf_0 (j : Fin 6) : Phi true false 0 j = tab_tf 0 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tf] <;> norm_num

theorem Phi_tf_1 (j : Fin 6) : Phi true false 1 j = tab_tf 1 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tf] <;> norm_num

theorem Phi_tf_2 (j : Fin 6) : Phi true false 2 j = tab_tf 2 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tf] <;> norm_num

theorem Phi_tf_3 (j : Fin 6) : Phi true false 3 j = tab_tf 3 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tf] <;> norm_num

theorem Phi_tf_4 (j : Fin 6) : Phi true false 4 j = tab_tf 4 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tf] <;> norm_num

theorem Phi_tf_5 (j : Fin 6) : Phi true false 5 j = tab_tf 5 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tf] <;> norm_num

theorem Phi_tf : Phi true false = tab_tf := by
  ext i j
  fin_cases i
  exacts [Phi_tf_0 j, Phi_tf_1 j, Phi_tf_2 j, Phi_tf_3 j, Phi_tf_4 j, Phi_tf_5 j]

theorem Phi_tt_0 (j : Fin 6) : Phi true true 0 j = tab_tt 0 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tt] <;> norm_num

theorem Phi_tt_1 (j : Fin 6) : Phi true true 1 j = tab_tt 1 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tt] <;> norm_num

theorem Phi_tt_2 (j : Fin 6) : Phi true true 2 j = tab_tt 2 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tt] <;> norm_num

theorem Phi_tt_3 (j : Fin 6) : Phi true true 3 j = tab_tt 3 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tt] <;> norm_num

theorem Phi_tt_4 (j : Fin 6) : Phi true true 4 j = tab_tt 4 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tt] <;> norm_num

theorem Phi_tt_5 (j : Fin 6) : Phi true true 5 j = tab_tt 5 j := by
  fin_cases j <;> simp [Phi, Fin.sum_univ_six, kap0, kap1, val1, tab_tt] <;> norm_num

theorem Phi_tt : Phi true true = tab_tt := by
  ext i j
  fin_cases i
  exacts [Phi_tt_0 j, Phi_tt_1 j, Phi_tt_2 j, Phi_tt_3 j, Phi_tt_4 j, Phi_tt_5 j]

theorem castLE_vals (h : (4 : ℕ) ≤ 6) :
    Fin.castLE h (0 : Fin 4) = (0 : Fin 6) ∧ Fin.castLE h (1 : Fin 4) = (1 : Fin 6) ∧
      Fin.castLE h (2 : Fin 4) = (2 : Fin 6) ∧ Fin.castLE h (3 : Fin 4) = (3 : Fin 6) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A `6 × 6` matrix whose rows `5, 6` are the combinations given by `PhiA` of rows `1, …, 4`
factors through `PhiA`. -/
theorem factor_of_rows (T : Matrix (Fin 6) (Fin 6) ℚ) (B : Matrix (Fin 6) (Fin 4) ℚ)
    (h : (4 : ℕ) ≤ 6) (hB : ∀ j l, B j l = T (Fin.castLE h l) j)
    (h4 : ∀ j, T 4 j = -47 / 144 * T 0 j - 1 / 24 * T 1 j + 47 / 144 * T 2 j - 1 / 24 * T 3 j)
    (h5 : ∀ j, T 5 j = -1 / 24 * T 0 j - 53 / 144 * T 2 j + 1 / 24 * T 3 j) :
    T = PhiA * Bᵀ := by
  obtain ⟨c0, c1, c2, c3⟩ := castLE_vals h
  ext i j
  fin_cases i <;>
    simp [PhiA, Matrix.mul_apply, Fin.sum_univ_four, hB, c0, c1, c2, c3, h4, h5] <;>
    ring

theorem int_of_den {q : ℚ} (h : q.den = 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, ((Rat.den_eq_one_iff q).1 h).symm⟩

end PhiRankAux

open PhiRankAux

theorem Phi_factor (e3 e4 : Bool) : Phi e3 e4 = PhiA * (PhiB e3 e4)ᵀ := by
  cases e3 <;> cases e4
  · refine factor_of_rows _ _ (by norm_num) (fun j l => rfl) ?_ ?_ <;>
      (intro j; rw [Phi_ff]; fin_cases j <;> simp [tab_ff] <;> norm_num)
  · refine factor_of_rows _ _ (by norm_num) (fun j l => rfl) ?_ ?_ <;>
      (intro j; rw [Phi_ft]; fin_cases j <;> simp [tab_ft] <;> norm_num)
  · refine factor_of_rows _ _ (by norm_num) (fun j l => rfl) ?_ ?_ <;>
      (intro j; rw [Phi_tf]; fin_cases j <;> simp [tab_tf] <;> norm_num)
  · refine factor_of_rows _ _ (by norm_num) (fun j l => rfl) ?_ ?_ <;>
      (intro j; rw [Phi_tt]; fin_cases j <;> simp [tab_tt] <;> norm_num)

theorem PhiA_den (i : Fin 6) (l : Fin 4) : ∃ z : ℤ, PhiA i l * 6 ^ 12 = z := by
  apply int_of_den
  fin_cases i <;> fin_cases l <;> norm_num [PhiA]

theorem PhiB_den (e3 e4 : Bool) (j : Fin 6) (l : Fin 4) : ∃ z : ℤ, PhiB e3 e4 j l * 6 ^ 12 = z := by
  apply int_of_den
  obtain ⟨c0, c1, c2, c3⟩ := castLE_vals (by norm_num)
  unfold PhiB
  cases e3 <;> cases e4
  · rw [Phi_ff]
    fin_cases j <;> fin_cases l <;> norm_num [tab_ff, c0, c1, c2, c3]
  · rw [Phi_ft]
    fin_cases j <;> fin_cases l <;> norm_num [tab_ft, c0, c1, c2, c3]
  · rw [Phi_tf]
    fin_cases j <;> fin_cases l <;> norm_num [tab_tf, c0, c1, c2, c3]
  · rw [Phi_tt]
    fin_cases j <;> fin_cases l <;> norm_num [tab_tt, c0, c1, c2, c3]

end LinIndep
