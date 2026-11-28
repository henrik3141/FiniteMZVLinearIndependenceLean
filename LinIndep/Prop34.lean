/-
Proposition 3.4 of the note: the valuation of the minors of `M_m` at a prime `p > m` satisfying the
relation.
-/
import LinIndep.MLL
import LinIndep.Samples
import LinIndep.Lattice
import LinIndep.PhiRank

open Finset

namespace LinIndep

open NonWolstenholme

namespace Prop34Aux

open Matrix

variable {p : ℕ} [Fact p.Prime]

/-! ### Elementary `p`-integrality -/

theorem inv_nat_mem {k : ℕ} (h0 : 0 < k) (hk : k < p) : ((k : ℚ))⁻¹ ∈ Zp p := by
  rw [mem_Zp_iff_padicNorm, inv_eq_one_div, padicNorm.div, padicNorm.one,
    (padicNorm.nat_eq_one_iff k).2 (fun h => absurd (Nat.le_of_dvd h0 h) (by omega))]
  norm_num

theorem div_nat_mem (z : ℤ) {d : ℕ} (hd : ¬ p ∣ d) : (z : ℚ) / d ∈ Zp p := by
  rw [mem_Zp_iff_padicNorm, padicNorm.div, (padicNorm.nat_eq_one_iff d).2 hd, div_one]
  exact padicNorm.of_int z

theorem not_dvd_pow {d k : ℕ} (hd : 0 < d) (hd' : d < p) : ¬ p ∣ d ^ k := by
  intro h
  have := (Fact.out : p.Prime).dvd_of_dvd_pow h
  exact absurd (Nat.le_of_dvd hd this) (by omega)

theorem mem_of_six_pow (hp : 7 ≤ p) {x : ℚ} {z : ℤ} (h : x * 6 ^ 12 = z) : x ∈ Zp p := by
  have hx : x = (z : ℚ) / ((6 ^ 12 : ℕ) : ℚ) := by
    rw [← h, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, div_self (by norm_num), mul_one]
  rw [hx]
  exact div_nat_mem z (not_dvd_pow (by norm_num) (by omega))

theorem p_mem : (p : ℚ) ∈ Zp p := natCast_mem _ p

theorem Ef_mem {a b r : ℕ} (hb0 : 0 < b) (hba : b < a) (hab : a + b < p) :
    Ef b r (a : ℚ) ∈ Zp p := by
  unfold Ef
  have h1 : ((a : ℚ) + b)⁻¹ ∈ Zp p := by
    have := inv_nat_mem (p := p) (k := a + b) (by omega) hab
    push_cast at this
    exact this
  have h2 : ((a : ℚ) - b)⁻¹ ∈ Zp p := by
    have := inv_nat_mem (p := p) (k := a - b) (by omega) (by omega)
    rw [Nat.cast_sub hba.le] at this
    exact this
  exact add_mem (pow_mem h1 _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem h2 _))

theorem Of_mem {a b r : ℕ} (hb0 : 0 < b) (hba : b < a) (hab : a + b < p) :
    Of b r (a : ℚ) ∈ Zp p := by
  unfold Of
  have h1 : ((a : ℚ) + b)⁻¹ ∈ Zp p := by
    have := inv_nat_mem (p := p) (k := a + b) (by omega) hab
    push_cast at this
    exact this
  have h2 : ((a : ℚ) - b)⁻¹ ∈ Zp p := by
    have := inv_nat_mem (p := p) (k := a - b) (by omega) (by omega)
    rw [Nat.cast_sub hba.le] at this
    exact this
  exact sub_mem (pow_mem h1 _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem h2 _))

/-! ### Extension by zero along an injective map -/

theorem sum_extend {α β : Type*} [Fintype α] [Fintype β] {I : α → β}
    (hI : Function.Injective I) (g : α → ℚ) (F : β → ℚ) :
    ∑ b, Function.extend I g 0 b * F b = ∑ a, g a * F (I a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨I, hI⟩)), Finset.sum_map]
  · simp [hI.extend_apply]
  · intro b _ hb
    have : ¬ ∃ a, I a = b := by simpa using hb
    rw [Function.extend_apply' _ _ _ this]
    simp

/-! ### The lattices of rows and columns -/

/-- The exponents of condition (i) for the selected rows. -/
def kf (m p : ℕ) {n : ℕ} (I : Fin n → Idx m) (l : Fin n) : ℕ :=
  if p ≤ m + (((I l).1 : ℕ) + 1) then ((I l).2 : ℕ) + 2 else 0

/-- The linear forms of condition (ii) for the rows. -/
noncomputable def LE (m p : ℕ) {n : ℕ} (I : Fin n → Idx m) (t : ↥(pairs m p)) (l : Fin n) : ℚ :=
  if p ≤ m + (((I l).1 : ℕ) + 1) then 0
  else Ef (((I l).1 : ℕ) + 1) (((I l).2 : ℕ) + 1) (((t : ℕ)) : ℚ)

/-- The linear forms of condition (ii) for the columns. -/
noncomputable def LO (m p : ℕ) {n : ℕ} (I : Fin n → Idx m) (t : ↥(pairs m p)) (l : Fin n) : ℚ :=
  if p ≤ m + (((I l).1 : ℕ) + 1) then 0
  else Of (((I l).1 : ℕ) + 1) (((I l).2 : ℕ) + 1) (((t : ℕ)) : ℚ)

theorem LE_mem {m n : ℕ} (I : Fin n → Idx m) (t : ↥(pairs m p)) (l : Fin n) :
    LE m p I t l ∈ Zp p := by
  unfold LE
  split_ifs with h
  · exact zero_mem _
  · have ht := t.2
    simp only [pairs, Finset.mem_filter, Finset.mem_Icc] at ht
    exact Ef_mem (by omega) (by omega) (by omega)

theorem LO_mem {m n : ℕ} (I : Fin n → Idx m) (t : ↥(pairs m p)) (l : Fin n) :
    LO m p I t l ∈ Zp p := by
  unfold LO
  split_ifs with h
  · exact zero_mem _
  · have ht := t.2
    simp only [pairs, Finset.mem_filter, Finset.mem_Icc] at ht
    exact Of_mem (by omega) (by omega) (by omega)

theorem ext_inLamI {m n : ℕ} {I : Fin n → Idx m} (hI : Function.Injective I)
    (P : Matrix (Fin n) (Fin n) ℚ) (hP : ∀ i j, P i j / (p : ℚ) ^ kf m p I i ∈ Zp p)
    (l : Fin n) : InLamI m p (Function.extend I (fun l1 => P l1 l) 0) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · intro i
    by_cases h : ∃ l1, I l1 = i
    · obtain ⟨l1, rfl⟩ := h
      rw [hI.extend_apply]
      have h1 := mul_mem (hP l1 l) (pow_mem (p_mem (p := p)) (kf m p I l1))
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hp0)] at h1
    · rw [Function.extend_apply' _ _ _ h]
      exact zero_mem _
  · intro i hi
    by_cases h : ∃ l1, I l1 = i
    · obtain ⟨l1, rfl⟩ := h
      rw [hI.extend_apply]
      have h1 := hP l1 l
      simp only [kf, hi, ↓reduceIte] at h1
      exact h1
    · rw [Function.extend_apply' _ _ _ h]
      simp

omit [Fact p.Prime] in
theorem f0_ext {m n : ℕ} {I : Fin n → Idx m} (hI : Function.Injective I)
    (P : Matrix (Fin n) (Fin n) ℚ) (l : Fin n) (t : ↥(pairs m p)) :
    f0 m p (Function.extend I (fun l1 => P l1 l) 0) ((t : ℕ) : ℚ) = ∑ l1, LE m p I t l1 * P l1 l := by
  unfold f0
  have h : ∀ i : Idx m, (if p ≤ m + ((i.1 : ℕ) + 1) then 0
      else Function.extend I (fun l1 => P l1 l) 0 i * Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((t : ℕ) : ℚ))
      = Function.extend I (fun l1 => P l1 l) 0 i * (if p ≤ m + ((i.1 : ℕ) + 1) then 0
        else Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((t : ℕ) : ℚ)) := by
    intro i
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h i, sum_extend hI]
  refine Finset.sum_congr rfl fun l1 _ => ?_
  rw [mul_comm]
  rfl

omit [Fact p.Prime] in
theorem g0_ext {m n : ℕ} {I : Fin n → Idx m} (hI : Function.Injective I)
    (P : Matrix (Fin n) (Fin n) ℚ) (l : Fin n) (t : ↥(pairs m p)) :
    g0 m p (Function.extend I (fun l1 => P l1 l) 0) ((t : ℕ) : ℚ) = ∑ l1, LO m p I t l1 * P l1 l := by
  unfold g0
  have h : ∀ i : Idx m, (if p ≤ m + ((i.1 : ℕ) + 1) then 0
      else Function.extend I (fun l1 => P l1 l) 0 i * Of ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((t : ℕ) : ℚ))
      = Function.extend I (fun l1 => P l1 l) 0 i * (if p ≤ m + ((i.1 : ℕ) + 1) then 0
        else Of ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((t : ℕ) : ℚ)) := by
    intro i
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h i, sum_extend hI]
  refine Finset.sum_congr rfl fun l1 _ => ?_
  rw [mul_comm]
  rfl

theorem ext_inLam {m n : ℕ} {I : Fin n → Idx m} (hI : Function.Injective I)
    (P : Matrix (Fin n) (Fin n) ℚ) (hP : ∀ i j, P i j / (p : ℚ) ^ kf m p I i ∈ Zp p)
    (hL : ∀ t j, (∑ i, LE m p I t i * P i j) / p ∈ Zp p)
    (l : Fin n) : InLam m p (Function.extend I (fun l1 => P l1 l) 0) := by
  refine ⟨ext_inLamI hI P hP l, fun a ha => ?_⟩
  have := f0_ext hI P l ⟨a, ha⟩
  simp only at this
  rw [this]
  exact hL _ l

theorem ext_inLamO {m n : ℕ} {I : Fin n → Idx m} (hI : Function.Injective I)
    (P : Matrix (Fin n) (Fin n) ℚ) (hP : ∀ i j, P i j / (p : ℚ) ^ kf m p I i ∈ Zp p)
    (hL : ∀ t j, (∑ i, LO m p I t i * P i j) / p ∈ Zp p)
    (l : Fin n) : InLamO m p (Function.extend I (fun l1 => P l1 l) 0) := by
  refine ⟨ext_inLamI hI P hP l, fun a ha => ?_⟩
  have := g0_ext hI P l ⟨a, ha⟩
  simp only at this
  rw [this]
  exact hL _ l

/-- The columns of `P`, extended by zero from the selected indices to all of `Idx m`. -/
noncomputable def ext {m n : ℕ} (I : Fin n → Idx m) (P : Matrix (Fin n) (Fin n) ℚ) :
    Fin n → Idx m → ℚ :=
  fun l => Function.extend I (fun l1 => P l1 l) 0

/-- The bilinear form on extended vectors is an entry of `Pᵀ A' Q`. -/
theorem bil_ext {m n : ℕ} {I J : Fin n → Idx m} (hI : Function.Injective I)
    (hJ : Function.Injective J) (A : Matrix (Idx m) (Idx m) ℚ) (P Q : Matrix (Fin n) (Fin n) ℚ)
    (l l' : Fin n) :
    bil A (Function.extend I (fun l1 => P l1 l) 0) (Function.extend J (fun l2 => Q l2 l') 0)
      = (Pᵀ * A.submatrix I J * Q) l l' := by
  unfold bil
  have h1 : ∀ i, ∑ j, Function.extend I (fun l1 => P l1 l) 0 i * A i j
      * Function.extend J (fun l2 => Q l2 l') 0 j
      = Function.extend I (fun l1 => P l1 l) 0 i
        * ∑ j, Function.extend J (fun l2 => Q l2 l') 0 j * A i j := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, sum_extend hI]
  simp only [sum_extend hJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l2 _ => Finset.sum_congr rfl fun l1 _ => ?_
  ring

/-! ### Counting -/

omit [Fact p.Prime] in
theorem collCard_eq (m : ℕ) :
    collCard m p = #(univ.filter (fun a : Fin m => p ≤ m + ((a : ℕ) + 1))) := by
  unfold collCard
  symm
  refine Finset.card_bij (fun a _ => (a : ℕ) + 1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := a.2
    omega
  · intro a _ b _ h
    exact Fin.ext (by simpa using h)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    refine ⟨⟨b - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp only
      omega

omit [Fact p.Prime] in
theorem sum_kf_le {m n : ℕ} {I : Fin n → Idx m} (hI : Function.Injective I) :
    ∑ l, kf m p I l ≤ 5 * collCard m p := by
  classical
  let g : Idx m → ℕ := fun i => if p ≤ m + ((i.1 : ℕ) + 1) then (i.2 : ℕ) + 2 else 0
  have h1 : ∑ l, kf m p I l = ∑ i ∈ univ.map ⟨I, hI⟩, g i := by
    rw [Finset.sum_map]
    rfl
  have h2 : ∑ i ∈ univ.map ⟨I, hI⟩, g i ≤ ∑ i, g i := Finset.sum_le_sum_of_subset (subset_univ _)
  have h3 : ∑ i, g i = ∑ a : Fin m, 5 * (if p ≤ m + ((a : ℕ) + 1) then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [g, Fin.sum_univ_two]
    split_ifs <;> simp
  have h4 : ∑ a : Fin m, 5 * (if p ≤ m + ((a : ℕ) + 1) then 1 else 0) = 5 * collCard m p := by
    rw [← Finset.mul_sum, Finset.sum_boole, collCard_eq, Nat.cast_id]
  omega

omit [Fact p.Prime] in
theorem two_pairs_le (m : ℕ) : 2 * #(pairs m p) ≤ collCard m p := by
  classical
  have hsub : pairs m p ∪ (pairs m p).image (fun a => p - a)
      ⊆ (Icc 1 m).filter (fun a => p ≤ m + a) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, pairs, Finset.mem_filter,
      Finset.mem_Icc] at hx ⊢
    rcases hx with h | ⟨a, ha, rfl⟩ <;> omega
  have hdisj : Disjoint (pairs m p) ((pairs m p).image (fun a => p - a)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, pairs, Finset.mem_filter, Finset.mem_Icc] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx'
    omega
  have hinj : Set.InjOn (fun a => p - a) (pairs m p : Set ℕ) := by
    intro a ha b hb h
    simp only [pairs, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
    simp only at h
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at this
  unfold collCard
  omega

/-! ### The block structure of the rank-one terms -/

/-- The `2 × 2` block of a double sample. -/
def C0 : Matrix (Fin 2) (Fin 2) ℚ := !![3367 / 4096, -9 / 4096; -81 / 4096, -1 / 4096]

/-- The middle matrix of the low rank part, block diagonal. -/
def Cm (A B S D : Type) [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq D] :
    Matrix (A ⊕ (B ⊕ ((S × Fin 2) ⊕ D))) (A ⊕ (B ⊕ ((S × Fin 2) ⊕ D))) ℚ :=
  fromBlocks 1 0 0 (fromBlocks 1 0 0
    (fromBlocks (Matrix.of fun x y => if x.1 = y.1 then C0 x.2 y.2 else 0) 0 0 1))

theorem C0_mem (hp : 7 ≤ p) (i j : Fin 2) : C0 i j ∈ Zp p := by
  have h : ∀ z : ℤ, (z : ℚ) / ((4096 : ℕ) : ℚ) ∈ Zp p := fun z => div_nat_mem z (by
    have := not_dvd_pow (p := p) (d := 2) (k := 12) (by norm_num) (by omega)
    norm_num at this ⊢
    exact this)
  fin_cases i <;> fin_cases j
  · simpa [C0] using h 3367
  · simpa [C0, neg_div] using h (-9)
  · simpa [C0, neg_div] using h (-81)
  · simpa [C0, neg_div] using h (-1)

theorem Cm_mem (hp : 7 ≤ p) {A B S D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq S]
    [DecidableEq D] (ν μ : A ⊕ (B ⊕ ((S × Fin 2) ⊕ D))) : Cm A B S D ν μ ∈ Zp p := by
  rcases ν with a | b | x | d <;> rcases μ with a' | b' | x' | d' <;>
    simp only [Cm, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply] <;>
    first | exact zero_mem _ | (split_ifs <;>
      first | exact zero_mem _ | exact one_mem _ | exact C0_mem hp _ _)

theorem blockS_sum {S : Type} [Fintype S] [DecidableEq S] (u v : S × Fin 2 → ℚ) :
    ∑ x, ∑ y, u x * (if x.1 = y.1 then C0 x.2 y.2 else 0) * v y
      = ∑ s, ∑ i, ∑ j, u (s, i) * C0 i j * v (s, j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem sum_one_mul {A : Type} [Fintype A] [DecidableEq A] (u v : A → ℚ) :
    ∑ a, ∑ a', u a * (1 : Matrix A A ℚ) a a' * v a' = ∑ a, u a * v a := by
  simp [Matrix.one_apply]

theorem Cm_sum {A B S D : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype D] [DecidableEq A]
    [DecidableEq B] [DecidableEq S] [DecidableEq D] (u v : A ⊕ (B ⊕ ((S × Fin 2) ⊕ D)) → ℚ) :
    ∑ ν, ∑ μ, u ν * Cm A B S D ν μ * v μ
      = ∑ a, u (Sum.inl a) * v (Sum.inl a)
        + ∑ b, u (Sum.inr (Sum.inl b)) * v (Sum.inr (Sum.inl b))
        + ∑ s, ∑ i, ∑ j, u (Sum.inr (Sum.inr (Sum.inl (s, i)))) * C0 i j
            * v (Sum.inr (Sum.inr (Sum.inl (s, j))))
        + ∑ d, u (Sum.inr (Sum.inr (Sum.inr d))) * v (Sum.inr (Sum.inr (Sum.inr d))) := by
  simp only [Fintype.sum_sum_type, Cm, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Matrix.of_apply]
  rw [sum_one_mul, sum_one_mul, sum_one_mul, blockS_sum]
  ring

theorem prod_apply {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ] (U V : Matrix n κ ℚ)
    (C : Matrix κ κ ℚ) (d1 d2 : κ → ℚ) (l l' : n) :
    (U * diagonal d1 * C * diagonal d2 * Vᵀ) l l'
      = ∑ ν, ∑ μ, (U l ν * d1 ν) * C ν μ * (d2 μ * V l' μ) := by
  have h1 : U * diagonal d1 = Matrix.of (fun i j => U i j * d1 j) := by
    ext i j
    simp [Matrix.mul_diagonal]
  have h2 : diagonal d2 * Vᵀ = Matrix.of (fun i j => d2 i * V j i) := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [Matrix.mul_assoc (U * diagonal d1 * C) (diagonal d2) Vᵀ, h2, h1]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### The rank-one terms of `M_m` modulo `p` -/

/-- The index set of the rank-one terms: four per pair, one per single sample, two per double
sample, one per `n ∈ Nset`. -/
abbrev Kap (m p : ℕ) : Type :=
  (↥(pairs m p) × Fin 4) ⊕ (↥(Sset m p 4 \ Sset m p 3) ⊕ ((↥(Sset m p 3) × Fin 2) ⊕ ↥(Nset m p)))

/-- The left vectors, before the powers of `p` are split off. -/
noncomputable def uvec (m p : ℕ) (ξ : Idx m → ℚ) : Kap m p → ℚ :=
  Sum.elim (fun x => ∑ i, PhiA i x.2 * xv m p ξ x.1 i)
    (Sum.elim (fun a => fE m ξ (((a : ℕ) : ℚ) - (p : ℚ) / 4))
      (Sum.elim (fun x => ![fE m ξ (((x.1 : ℕ) : ℚ) - (p : ℚ) / 4),
          16 * fE m ξ (((x.1 : ℕ) : ℚ) - (p : ℚ) / 3) - 9 * fE m ξ (((x.1 : ℕ) : ℚ) - (p : ℚ) / 4)]
          x.2)
        (fun n => fE m ξ ((n : ℕ) : ℚ))))

/-- The right vectors, before the powers of `p` are split off. -/
noncomputable def vvec (m p : ℕ) (α : ℚ) (η : Idx m → ℚ) : Kap m p → ℚ :=
  Sum.elim
    (fun x => ∑ j, PhiB (decide (p / 3 < (x.1 : ℕ))) (decide (p / 4 < (x.1 : ℕ))) j x.2
      * yv m p η x.1 j)
    (Sum.elim (fun a => gH m α η (((a : ℕ) : ℚ) - (p : ℚ) / 4))
      (Sum.elim (fun x => ![gH m α η (((x.1 : ℕ) : ℚ) - (p : ℚ) / 4),
          256 * gH m α η (((x.1 : ℕ) : ℚ) - (p : ℚ) / 3)
            - 81 * gH m α η (((x.1 : ℕ) : ℚ) - (p : ℚ) / 4)] x.2)
        (fun n => gH m α η ((n : ℕ) : ℚ))))

/-- The exponents of the left denominators. -/
def ee (m p : ℕ) : Kap m p → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (Sum.elim (fun x => ![2, 1] x.2) (fun _ => 0)))

/-- The exponents of the right denominators. -/
def ff (m p : ℕ) : Kap m p → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 4) (Sum.elim (fun x => ![4, 3] x.2) (fun _ => 0)))

/-- The middle matrix for `Kap m p`. -/
def CK (m p : ℕ) : Matrix (Kap m p) (Kap m p) ℚ :=
  Cm (↥(pairs m p) × Fin 4) ↥(Sset m p 4 \ Sset m p 3) ↥(Sset m p 3) ↥(Nset m p)

/-- The integral left matrix. -/
noncomputable def Um (m p : ℕ) {n : ℕ} (ξ : Fin n → Idx m → ℚ) : Matrix (Fin n) (Kap m p) ℚ :=
  fun l ν => uvec m p (ξ l) ν * (p : ℚ) ^ ee m p ν

/-- The integral right matrix. -/
noncomputable def Vm (m p : ℕ) (α : ℚ) {n : ℕ} (η : Fin n → Idx m → ℚ) :
    Matrix (Fin n) (Kap m p) ℚ :=
  fun l ν => vvec m p α (η l) ν * (p : ℚ) ^ ff m p ν

omit [Fact p.Prime] in
theorem pair_part (m : ℕ) (ξ η : Idx m → ℚ) :
    ∑ x : ↥(pairs m p) × Fin 4, (∑ i, PhiA i x.2 * xv m p ξ x.1 i)
      * (∑ j, PhiB (decide (p / 3 < (x.1 : ℕ))) (decide (p / 4 < (x.1 : ℕ))) j x.2
        * yv m p η x.1 j) = pairSum m p ξ η := by
  rw [Fintype.sum_prod_type]
  unfold pairSum
  rw [← Finset.sum_coe_sort (pairs m p)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Phi_factor]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit [Fact p.Prime] in
theorem uv_sum (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) :
    ∑ ν, ∑ μ, uvec m p ξ ν * CK m p ν μ * vvec m p α η μ
      = sampleSum m p α ξ η + pairSum m p ξ η := by
  rw [CK, Cm_sum]
  simp only [uvec, vvec, Sum.elim_inl, Sum.elim_inr]
  rw [pair_part]
  have hS : ∀ s : ↥(Sset m p 3), ∑ i, ∑ j, ![fE m ξ (((s : ℕ) : ℚ) - (p : ℚ) / 4),
          16 * fE m ξ (((s : ℕ) : ℚ) - (p : ℚ) / 3) - 9 * fE m ξ (((s : ℕ) : ℚ) - (p : ℚ) / 4)] i
        * C0 i j * ![gH m α η (((s : ℕ) : ℚ) - (p : ℚ) / 4),
          256 * gH m α η (((s : ℕ) : ℚ) - (p : ℚ) / 3)
            - 81 * gH m α η (((s : ℕ) : ℚ) - (p : ℚ) / 4)] j
      = fE m ξ (((s : ℕ) : ℚ) - (p : ℚ) / 4) * gH m α η (((s : ℕ) : ℚ) - (p : ℚ) / 4)
        - fE m ξ (((s : ℕ) : ℚ) - (p : ℚ) / 3) * gH m α η (((s : ℕ) : ℚ) - (p : ℚ) / 3) := by
    intro s
    simp only [Fin.sum_univ_two, C0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  simp only [hS]
  rw [Finset.sum_coe_sort (Sset m p 4 \ Sset m p 3)
      (fun a => fE m ξ ((a : ℚ) - (p : ℚ) / 4) * gH m α η ((a : ℚ) - (p : ℚ) / 4)),
    Finset.sum_coe_sort (Sset m p 3)
      (fun a => fE m ξ ((a : ℚ) - (p : ℚ) / 4) * gH m α η ((a : ℚ) - (p : ℚ) / 4)
        - fE m ξ ((a : ℚ) - (p : ℚ) / 3) * gH m α η ((a : ℚ) - (p : ℚ) / 3)),
    Finset.sum_coe_sort (Nset m p) (fun n => fE m ξ (n : ℚ) * gH m α η (n : ℚ))]
  unfold sampleSum
  rw [← Finset.sum_sdiff (Sset_three_sub m p), Finset.sum_sub_distrib]
  ring

omit [Fact p.Prime] in
theorem sum_ef (m : ℕ) :
    ∑ ν : Kap m p, (ee m p ν + ff m p ν) = 6 * #(Sset m p 4) + 4 * #(Sset m p 3) := by
  have h := Finset.card_sdiff_add_card_eq_card (Sset_three_sub m p)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, ee, ff, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, add_zero]
  omega

omit [Fact p.Prime] in
theorem card_kap (m : ℕ) :
    Fintype.card (Kap m p) = 4 * #(pairs m p) + #(Sset m p 4) + #(Sset m p 3) + #(Nset m p) := by
  have h := Finset.card_sdiff_add_card_eq_card (Sset_three_sub m p)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  omega

theorem PhiA_mem (hp : 7 ≤ p) (i : Fin 6) (l : Fin 4) : PhiA i l ∈ Zp p := by
  obtain ⟨z, hz⟩ := PhiA_den i l
  exact mem_of_six_pow hp hz

theorem PhiB_mem (hp : 7 ≤ p) (e3 e4 : Bool) (j : Fin 6) (l : Fin 4) :
    PhiB e3 e4 j l ∈ Zp p := by
  obtain ⟨z, hz⟩ := PhiB_den e3 e4 j l
  exact mem_of_six_pow hp hz

theorem uvec_mem {m : ℕ} (hp : 7 ≤ p) (hmp : m < p) (ξ : Idx m → ℚ) (hξ : InLam m p ξ)
    (ν : Kap m p) : uvec m p ξ ν * (p : ℚ) ^ ee m p ν ∈ Zp p := by
  rcases ν with ⟨⟨a, ha⟩, k⟩ | ⟨a, ha⟩ | ⟨⟨a, ha⟩, i⟩ | ⟨n, hn⟩
  · simp only [uvec, ee, Sum.elim_inl, pow_zero, mul_one]
    exact sum_mem fun i _ => mul_mem (PhiA_mem hp i k) (xv_mem hp hmp ξ hξ a ha i)
  · simp only [uvec, ee, Sum.elim_inl, Sum.elim_inr]
    have := sample_f hp hmp ξ hξ.1 4 (Or.inr rfl) a (Finset.mem_sdiff.1 ha).1
    simpa only [Nat.cast_ofNat] using this
  · have ha4 := Sset_three_sub m p ha
    fin_cases i
    · simp only [uvec, ee, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero]
      have := sample_f hp hmp ξ hξ.1 4 (Or.inr rfl) a ha4
      simpa only [Nat.cast_ofNat] using this
    · simp only [uvec, ee, Sum.elim_inl, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, pow_one]
      exact sample_f_pair hp hmp ξ hξ.1 a ha
  · simp only [uvec, ee, Sum.elim_inr, pow_zero, mul_one]
    exact (sample_N hp hmp 0 (zero_mem _) ξ ξ hξ.1 hξ.1 n hn).1

theorem vvec_mem {m : ℕ} (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (η : Idx m → ℚ)
    (hη : InLamO m p η) (ν : Kap m p) : vvec m p α η ν * (p : ℚ) ^ ff m p ν ∈ Zp p := by
  rcases ν with ⟨⟨a, ha⟩, k⟩ | ⟨a, ha⟩ | ⟨⟨a, ha⟩, i⟩ | ⟨n, hn⟩
  · simp only [vvec, ff, Sum.elim_inl, pow_zero, mul_one]
    exact sum_mem fun j _ => mul_mem (PhiB_mem hp _ _ j k) (yv_mem hp hmp η hη a ha j)
  · simp only [vvec, ff, Sum.elim_inl, Sum.elim_inr]
    have := sample_g hp hmp α hα η hη.1 4 (Or.inr rfl) a (Finset.mem_sdiff.1 ha).1
    simpa only [Nat.cast_ofNat] using this
  · have ha4 := Sset_three_sub m p ha
    fin_cases i
    · simp only [vvec, ff, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero]
      have := sample_g hp hmp α hα η hη.1 4 (Or.inr rfl) a ha4
      simpa only [Nat.cast_ofNat] using this
    · simp only [vvec, ff, Sum.elim_inl, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact sample_g_pair hp hmp α hα η hη.1 a ha
  · simp only [vvec, ff, Sum.elim_inr, pow_zero, mul_one]
    exact (sample_N hp hmp α hα η η hη.1 hη.1 n hn).2

theorem W_apply {m n : ℕ} (α : ℚ) (ξ η : Fin n → Idx m → ℚ) (l l' : Fin n) :
    (Um m p ξ * diagonal (fun ν => ((p : ℚ) ^ ee m p ν)⁻¹) * CK m p
      * diagonal (fun ν => ((p : ℚ) ^ ff m p ν)⁻¹) * (Vm m p α η)ᵀ) l l'
      = sampleSum m p α (ξ l) (η l') + pairSum m p (ξ l) (η l') := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [prod_apply, ← uv_sum]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  simp only [Um, Vm]
  rw [mul_inv_cancel_right₀ (pow_ne_zero _ hp0), mul_comm ((p : ℚ) ^ ff m p μ)⁻¹,
    mul_inv_cancel_right₀ (pow_ne_zero _ hp0)]

end Prop34Aux

theorem minor_val (m p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (hmp : m < p) (α β : ℚ) (hα : α ∈ Zp p)
    (hβ : β ∈ Zp p) (hrel : Rel α β p) {n : ℕ} (I J : Fin n → Idx m)
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    padicNorm p ((Mq m α β).submatrix I J).det ≤ (p : ℚ) ^ (-(L3 m p n)) := by
  classical
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hppos : (0 : ℚ) < p := lt_of_lt_of_le one_pos hp1
  -- bases of the lattices of rows and columns
  obtain ⟨P, hP1, hP2, -, hPn⟩ := lattice_basis p (Prop34Aux.kf m p I) (Prop34Aux.LE m p I)
    (fun t i => Prop34Aux.LE_mem I t i)
  obtain ⟨Q, hQ1, hQ2, -, hQn⟩ := lattice_basis p (Prop34Aux.kf m p J) (Prop34Aux.LO m p J)
    (fun t i => Prop34Aux.LO_mem J t i)
  rw [Fintype.card_coe] at hPn hQn
  have hξ : ∀ l, InLam m p (Prop34Aux.ext I P l) := fun l => Prop34Aux.ext_inLam hI P hP1 hP2 l
  have hη : ∀ l, InLamO m p (Prop34Aux.ext J Q l) :=
    fun l => Prop34Aux.ext_inLamO hJ Q hQ1 hQ2 l
  -- the matrix of the bilinear form on the two bases and its low rank part
  obtain ⟨X, hX⟩ : ∃ X, X = P.transpose * (Mq m α β).submatrix I J * Q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Prop34Aux.Um m p (Prop34Aux.ext I P)
      * Matrix.diagonal (fun ν => ((p : ℚ) ^ Prop34Aux.ee m p ν)⁻¹) * Prop34Aux.CK m p
      * Matrix.diagonal (fun ν => ((p : ℚ) ^ Prop34Aux.ff m p ν)⁻¹)
      * (Prop34Aux.Vm m p α (Prop34Aux.ext J Q)).transpose := ⟨_, rfl⟩
  have hY : ∀ l l', (X - W) l l' / p ∈ Zp p := by
    intro l l'
    rw [Matrix.sub_apply, hX, ← Prop34Aux.bil_ext hI hJ, hW, Prop34Aux.W_apply]
    have := mll m p hp hmp α β hα hβ hrel _ _ (hξ l) (hη l')
    convert this using 2
    unfold Prop34Aux.ext
    ring
  have hdet := det_lowrank p (X - W) hY (Prop34Aux.Um m p (Prop34Aux.ext I P))
    (Prop34Aux.Vm m p α (Prop34Aux.ext J Q))
    (fun l ν => Prop34Aux.uvec_mem hp hmp _ (hξ l) ν)
    (fun l ν => Prop34Aux.vvec_mem hp hmp α hα _ (hη l) ν)
    (Prop34Aux.CK m p) (fun ν μ => Prop34Aux.Cm_mem hp ν μ) (Prop34Aux.ee m p) (Prop34Aux.ff m p)
  rw [← hW, sub_add_cancel, hX, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    padicNorm.mul, padicNorm.mul, Prop34Aux.sum_ef, Prop34Aux.card_kap, Fintype.card_fin] at hdet
  -- divide by the determinants of the bases
  set N := ((Mq m α β).submatrix I J).det with hN
  set K1 : ℤ := (((∑ i, Prop34Aux.kf m p I i) + #(pairs m p) : ℕ) : ℤ) with hK1
  set K2 : ℤ := (((∑ i, Prop34Aux.kf m p J i) + #(pairs m p) : ℕ) : ℤ) with hK2
  set E : ℤ := (((6 * #(Sset m p 4) + 4 * #(Sset m p 3) : ℕ) : ℤ)
    - max 0 ((n : ℤ) - ((4 * #(pairs m p) + #(Sset m p 4) + #(Sset m p 3) + #(Nset m p) : ℕ) : ℤ)))
    with hE
  have hN0 : 0 ≤ padicNorm p N := padicNorm.nonneg _
  have h1 : (p : ℚ) ^ (-K1) * padicNorm p N * (p : ℚ) ^ (-K2) ≤ (p : ℚ) ^ E :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hPn hN0) hQn (zpow_pos hppos _).le
      (mul_nonneg (padicNorm.nonneg _) hN0)) hdet
  have h2 : padicNorm p N ≤ (p : ℚ) ^ (E + K1 + K2) := by
    calc padicNorm p N
        = ((p : ℚ) ^ (-K1) * padicNorm p N * (p : ℚ) ^ (-K2)) * ((p : ℚ) ^ K1 * (p : ℚ) ^ K2) := by
          rw [zpow_neg, zpow_neg]
          field_simp
      _ ≤ (p : ℚ) ^ E * ((p : ℚ) ^ K1 * (p : ℚ) ^ K2) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (zpow_pos hppos _).le (zpow_pos hppos _).le)
      _ = (p : ℚ) ^ (E + K1 + K2) := by
          rw [zpow_add₀ hp0, zpow_add₀ hp0]
          ring
  refine h2.trans (zpow_le_zpow_right₀ hp1 ?_)
  -- the bookkeeping of the exponents
  have hk1 := Prop34Aux.sum_kf_le (p := p) hI
  have hk2 := Prop34Aux.sum_kf_le (p := p) hJ
  have hpc := Prop34Aux.two_pairs_le (p := p) m
  have h43 := Finset.card_sdiff_add_card_eq_card (Sset_three_sub m p)
  unfold L3
  rw [hE, hK1, hK2]
  generalize (∑ i, Prop34Aux.kf m p I i) = s1 at hk1 ⊢
  generalize (∑ i, Prop34Aux.kf m p J i) = s2 at hk2 ⊢
  push_cast
  omega

end LinIndep
