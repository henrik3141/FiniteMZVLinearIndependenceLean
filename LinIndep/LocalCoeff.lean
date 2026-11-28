/-
Lemma 3.1 of the note: the local structure of `f_ξ g*_η` at a colliding pair `{a, p-a}`, for `ξ` in
the lattice `Λ` and `η` in `Λ'`, and the integrality of the coefficients at the other poles.
-/
import LinIndep.PFIdentity

open Finset

namespace LinIndep.LocalCoeffAux

/-!
### Method

All local statements are derived from one algebraic decomposition, carried out in an abstract
`Setting`: a field `L` of characteristic zero, a subring `S` containing `ℤ_(p)`, and an element
`W` playing the role of `w`, with `t = a + p W`. Writing `Ik p S k x` for `x ∈ p^k S`, we show
`f(t) - p f̄ ∈ p² S`, `p g*(t) - h̄ ∈ p S` and hence `f(t) g*(t) - f̄ h̄ ∈ p S`, where `f̄`, `h̄`
are the combinations of `F_i`, `H_j` (`Fb`, `Hb`) with coordinates `xv`, `yv`.

* `L = ℚ((X))`, `S` = series with `p`-integral coefficients, `W = X` (resp. `W = X - 1`):
  comparing the coefficients of `X^{-k}` gives `cc_at_a` (resp. `cc_at_pa`), via the evaluation
  identity `cc_eval_L` (from `ent_eval`, `ent_expand`) and the partial fraction identity `pf_id`
  for `F_i H_j`, whose coefficients are the tables `kap0`, `kap1`.
* `L = ℚ`, `S = ℤ_(p)`, `W = 1`: this is `val_at_ap`.
* `cc_noncoll` uses `t = -u + X` and the integrality of `f_ξ`, `g*_η` there.
-/

open NonWolstenholme

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

theorem zp_natCast (n : ℕ) : (n : ℚ) ∈ Zp p := natCast_mem (Zp p) n
theorem zp_intCast (n : ℤ) : (n : ℚ) ∈ Zp p := intCast_mem (Zp p) n

theorem zp_inv_int (d : ℤ) (h : ¬ (p : ℤ) ∣ d) : ((d : ℚ))⁻¹ ∈ Zp p := by
  have hd : d ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  rw [mem_Zp, Rat.inv_intCast_den]
  simp only [hd, ite_false]
  intro h'
  exact h (Int.natCast_dvd.2 h')

theorem not_dvd_of_bounds (x : ℤ) (h1 : -(p:ℤ) < x) (h2 : x < 2 * p) (h3 : x ≠ 0)
    (h4 : x ≠ p) : ¬ (p : ℤ) ∣ x := by
  rintro ⟨k, rfl⟩
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · nlinarith
  · simp at h3
  · rcases lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this; simp at h4
    · nlinarith

variable {L : Type*} [Field L] [CharZero L]

/-- The abstract local setting. -/
structure Setting (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharZero L] where
  S : Subring L
  W : L
  hZ : ∀ q : ℚ, q ∈ Zp p → (q : L) ∈ S
  hW : W ∈ S
  hW0 : W ≠ 0
  hW1 : W + 1 ≠ 0
  hWi : W⁻¹ ∈ S
  hW1i : (W + 1)⁻¹ ∈ S
  hu : ∀ c : ℤ, ¬ (p : ℤ) ∣ c → ((c : L) + p * W) ≠ 0 ∧ ((c : L) + p * W)⁻¹ ∈ S

/-- `x ∈ p^k S`. -/
def Ik (p : ℕ) (S : Subring L) (k : ℕ) (x : L) : Prop := ∃ s ∈ S, x = (p : L) ^ k * s

section Ik
variable (S : Subring L)

theorem Ik_zero (k : ℕ) : Ik p S k 0 := ⟨0, S.zero_mem, by simp⟩

theorem Ik_add {k : ℕ} {x y : L} (hx : Ik p S k x) (hy : Ik p S k y) : Ik p S k (x + y) := by
  obtain ⟨s, hs, rfl⟩ := hx; obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨s + t, S.add_mem hs ht, by ring⟩

theorem Ik_neg {k : ℕ} {x : L} (hx : Ik p S k x) : Ik p S k (-x) := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨-s, S.neg_mem hs, by ring⟩

theorem Ik_sub {k : ℕ} {x y : L} (hx : Ik p S k x) (hy : Ik p S k y) : Ik p S k (x - y) := by
  rw [sub_eq_add_neg]; exact Ik_add S hx (Ik_neg S hy)

theorem Ik_sum {ι : Type*} (s : Finset ι) (f : ι → L) {k : ℕ} (h : ∀ i ∈ s, Ik p S k (f i)) :
    Ik p S k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Ik_zero S k
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact Ik_add S (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem Ik_mul_left {k : ℕ} {x y : L} (hx : x ∈ S) (hy : Ik p S k y) : Ik p S k (x * y) := by
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨x * s, S.mul_mem hx hs, by ring⟩

theorem Ik_mul_right {k : ℕ} {x y : L} (hx : Ik p S k x) (hy : y ∈ S) : Ik p S k (x * y) := by
  rw [mul_comm]; exact Ik_mul_left S hy hx

theorem Ik_mono {j k : ℕ} {x : L} (hjk : j ≤ k) (hx : Ik p S k x) : Ik p S j x := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨(p : L) ^ (k - j) * s, S.mul_mem (S.pow_mem (natCast_mem S p) _) hs, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]

theorem Ik_mul {j k : ℕ} {x y : L} (hx : Ik p S j x) (hy : Ik p S k y) : Ik p S (j + k) (x * y) := by
  obtain ⟨s, hs, rfl⟩ := hx; obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨s * t, S.mul_mem hs ht, by ring⟩

theorem Ik_of_mem {x : L} (hx : x ∈ S) : Ik p S 0 x := ⟨x, hx, by simp⟩

theorem mem_of_Ik {k : ℕ} {x : L} (hx : Ik p S k x) : x ∈ S := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact S.mul_mem (S.pow_mem (natCast_mem S p) _) hs

theorem Ik_div {k : ℕ} {x : L} (hx : Ik p S (k + 1) x) : Ik p S k (x / p) := by
  obtain ⟨s, hs, rfl⟩ := hx
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact ⟨s, hs, by field_simp; ring⟩

theorem Ik_p_mul {k : ℕ} {x : L} (hx : Ik p S k x) : Ik p S (k + 1) (p * x) := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact ⟨s, hs, by ring⟩

end Ik

/-- Membership in a subring for expressions built from members. -/
local macro "smem" : tactic => `(tactic| apply_rules (maxDepth := 40) [add_mem, mul_mem,
  sub_mem, neg_mem, pow_mem, one_mem, zero_mem, natCast_mem, intCast_mem])

section Local
variable (σ : Setting p L)

theorem p_ne_L : (p : L) ≠ 0 := by exact_mod_cast hp.out.ne_zero

theorem Setting.zp {q : ℚ} (h : q ∈ Zp p) : (q : L) ∈ σ.S := σ.hZ q h

theorem V_pow_dec (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    Ik p σ.S 2 (((c : L) + p * σ.W)⁻¹ ^ r - (((c : ℚ)⁻¹ ^ r : ℚ) : L)
      + (r : L) * p * (((c : ℚ)⁻¹ ^ (r + 1) : ℚ) : L) * σ.W) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
  have hcL : (c : L) ≠ 0 := by exact_mod_cast hc0
  have hv := σ.hu c hc
  have he : (((c : ℚ)⁻¹ : ℚ) : L) ∈ σ.S := σ.zp (zp_inv_int c hc)
  have hW := σ.hW
  have hv2 := hv.2
  rcases hr with rfl | rfl
  · refine ⟨σ.W ^ 2 * (((c : ℚ)⁻¹ : ℚ) : L) ^ 2 * ((c : L) + p * σ.W)⁻¹, by smem, ?_⟩
    have := hv.1
    push_cast
    field_simp
    ring
  · refine ⟨σ.W ^ 2 * (3 * c + 2 * p * σ.W) * (((c : ℚ)⁻¹ : ℚ) : L) ^ 3 *
      ((c : L) + p * σ.W)⁻¹ ^ 2, by smem, ?_⟩
    have := hv.1
    push_cast
    field_simp
    ring


/-- `t = a + p w`. -/
def Tl (a : ℕ) : L := (a : L) + p * σ.W

end Local

/-- The two-pole function `(t+a)^{-r} + ε (t-a)^{-r}`. -/
def Qf {F : Type*} [Field F] (a r : ℕ) (ε t : F) : F := (t + a)⁻¹ ^ r + ε * (t - a)⁻¹ ^ r

/-- Its derivative. -/
def dQf {F : Type*} [Field F] (a r : ℕ) (ε t : F) : F :=
  -(r : F) * (t + a)⁻¹ ^ (r + 1) - (r : F) * ε * (t - a)⁻¹ ^ (r + 1)

theorem pairs_spec {m p a : ℕ} (ha : a ∈ pairs m p) : 1 ≤ a ∧ a ≤ m ∧ p ≤ m + a ∧ 2 * a < p := by
  simp only [pairs, Finset.mem_filter, Finset.mem_Icc] at ha
  omega

/-- The contribution of one term `ζ (t+a')^{-r} + ζ ε (t-a')^{-r}` to the reduction. -/
def Aterm (m p a a' r : ℕ) (ε ζ : ℚ) (W : L) : L :=
  (((if p ≤ m + a' then 0 else ζ * Qf a' r ε (a : ℚ)) / p : ℚ) : L)
  + (((if p ≤ m + a' then 0 else ζ * dQf a' r ε (a : ℚ)) : ℚ) : L) * W
  + (if a' = a then ((ε * ζ / (p : ℚ) ^ (r + 1) : ℚ) : L) * W⁻¹ ^ r else 0)
  + (if a' = p - a then ((ζ / (p : ℚ) ^ (r + 1) : ℚ) : L) * (W + 1)⁻¹ ^ r else 0)

section Local2
variable (σ : Setting p L) {m : ℕ}

theorem term_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (a' r : ℕ) (ha' : 1 ≤ a' ∧ a' ≤ m)
    (hr : r = 1 ∨ r = 2) (ε ζ : ℚ) (hε : ε ∈ Zp p) (hζ : ζ ∈ Zp p)
    (hζc : p ≤ m + a' → ζ / (p : ℚ) ^ (r + 1) ∈ Zp p) :
    Ik p σ.S 2 ((ζ : L) * Qf a' r (ε : L) (Tl σ a) - p * Aterm m p a a' r ε ζ σ.W) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have hp0 : (p : L) ≠ 0 := p_ne_L
  have hW0 := σ.hW0
  have hW1 := σ.hW1
  have hWS := σ.hW
  have hWi := σ.hWi
  have hW1i := σ.hW1i
  have hεS := σ.zp hε
  have hζS := σ.zp hζ
  by_cases hc : p ≤ m + a'
  · obtain ⟨ζ', hζ', rfl⟩ : ∃ ζ' ∈ Zp p, ζ = (p : ℚ) ^ (r + 1) * ζ' :=
      ⟨ζ / (p : ℚ) ^ (r + 1), hζc hc, by
        have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hpq)]⟩
    have hζ'S := σ.zp hζ'
    by_cases h1 : a' = a
    · subst h1
      have hne : a' ≠ p - a' := by omega
      have hc1 : ¬ (p : ℤ) ∣ ((2 * a' : ℕ) : ℤ) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV := (σ.hu _ hc1).2
      have hT1 : Tl σ a' + (a' : L) = (((2 * a' : ℕ) : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      have hT2 : Tl σ a' - (a' : L) = p * σ.W := by unfold Tl; ring
      simp only [Aterm, hc, hne, ite_true, ite_false, add_zero]
      unfold Qf
      rw [hT1, hT2]
      generalize ((((2 * a' : ℕ) : ℤ) : L) + p * σ.W)⁻¹ = V at hV ⊢
      rcases hr with rfl | rfl
      · refine ⟨(ζ' : L) * V, by smem, ?_⟩
        push_cast
        field_simp
        ring
      · refine ⟨(ζ' : L) * p * V ^ 2, by smem, ?_⟩
        push_cast
        field_simp
        ring
    by_cases h2 : a' = p - a
    · subst h2
      have hc2 : ¬ (p : ℤ) ∣ (2 * (a : ℤ) - p) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV := (σ.hu _ hc2).2
      have hT1 : Tl σ a + ((p - a : ℕ) : L) = p * (σ.W + 1) := by
        unfold Tl; rw [Nat.cast_sub (by omega)]; ring
      have hT2 : Tl σ a - ((p - a : ℕ) : L) = ((2 * (a : ℤ) - p : ℤ) : L) + p * σ.W := by
        unfold Tl; rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp only [Aterm, hc, h1, ite_true, ite_false, add_zero, zero_div, Rat.cast_zero, zero_mul]
      unfold Qf
      rw [hT1, hT2]
      generalize (((2 * (a : ℤ) - p : ℤ) : L) + p * σ.W)⁻¹ = V at hV ⊢
      rcases hr with rfl | rfl
      · refine ⟨(ζ' : L) * (ε : L) * V, by smem, ?_⟩
        push_cast
        field_simp
        ring
      · refine ⟨(ζ' : L) * p * (ε : L) * V ^ 2, by smem, ?_⟩
        push_cast
        field_simp
        ring
    · have hc1 : ¬ (p : ℤ) ∣ ((a + a' : ℕ) : ℤ) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hc2 : ¬ (p : ℤ) ∣ ((a : ℤ) - a') :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV1 := (σ.hu _ hc1).2
      have hV2 := (σ.hu _ hc2).2
      have hT1 : Tl σ a + (a' : L) = (((a + a' : ℕ) : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      have hT2 : Tl σ a - (a' : L) = (((a : ℤ) - a' : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      simp only [Aterm, hc, h1, h2, ite_true, ite_false, add_zero, zero_div, Rat.cast_zero, zero_mul]
      unfold Qf
      rw [hT1, hT2]
      generalize ((((a + a' : ℕ) : ℤ) : L) + p * σ.W)⁻¹ = V1 at hV1 ⊢
      generalize ((((a : ℤ) - a' : ℤ) : L) + p * σ.W)⁻¹ = V2 at hV2 ⊢
      refine ⟨(p : L) ^ (r - 1) * (ζ' : L) * (V1 ^ r + (ε : L) * V2 ^ r), by smem, ?_⟩
      rcases hr with rfl | rfl
      · push_cast; ring
      · push_cast; ring
  · have hne1 : a' ≠ a := by omega
    have hne2 : a' ≠ p - a := by omega
    simp only [Aterm, hc, hne1, hne2, ite_false, add_zero]
    have hc1 : ¬ (p : ℤ) ∣ ((a + a' : ℕ) : ℤ) :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have hc2 : ¬ (p : ℤ) ∣ ((a : ℤ) - a') :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have X1 := V_pow_dec σ _ hc1 r hr
    have X2 := V_pow_dec σ _ hc2 r hr
    have hT1 : Tl σ a + (a' : L) = (((a + a' : ℕ) : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    have hT2 : Tl σ a - (a' : L) = (((a : ℤ) - a' : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    have key : (ζ : L) * Qf a' r (ε : L) (Tl σ a) - p * ((((ζ * Qf a' r ε (a : ℚ)) / p : ℚ) : L)
        + (((ζ * dQf a' r ε (a : ℚ)) : ℚ) : L) * σ.W) =
        (ζ : L) * (((((a + a' : ℕ) : ℤ) : L) + p * σ.W)⁻¹ ^ r - ((((a + a' : ℕ) : ℤ) : ℚ)⁻¹ ^ r : ℚ)
          + (r : L) * p * ((((a + a' : ℕ) : ℤ) : ℚ)⁻¹ ^ (r + 1) : ℚ) * σ.W)
        + (ζ : L) * (ε : L) * (((((a : ℤ) - a' : ℤ) : L) + p * σ.W)⁻¹ ^ r
          - ((((a : ℤ) - a' : ℤ) : ℚ)⁻¹ ^ r : ℚ)
          + (r : L) * p * ((((a : ℤ) - a' : ℤ) : ℚ)⁻¹ ^ (r + 1) : ℚ) * σ.W) := by
      unfold Qf dQf
      rw [hT1, hT2]
      push_cast
      field_simp
      ring
    rw [key]
    exact Ik_add _ (Ik_mul_left _ hζS X1) (Ik_mul_left _ (mul_mem hζS hεS) X2)


end Local2

/-! ### Sums over the index set -/

theorem sum_at {M : Type*} [AddCommMonoid M] (m a : ℕ) (ha : 1 ≤ a ∧ a ≤ m) (g : Idx m → M) :
    ∑ i : Idx m, (if (i.1 : ℕ) + 1 = a then g i else 0) =
      g (⟨a - 1, by omega⟩, 0) + g (⟨a - 1, by omega⟩, 1) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨a - 1, by omega⟩ : Fin m)]
  · have : a - 1 + 1 = a := by omega
    simp [Fin.sum_univ_two, this]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right_iff]
    intro h
    simp only at h
    exact absurd (Fin.ext (show (b : ℕ) = a - 1 by omega)) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem xiAt_eq (m : ℕ) (ζ : Idx m → ℚ) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ m) (r : Fin 2) :
    xiAt m ζ a r = ζ (⟨a - 1, by omega⟩, r) := by
  simp [xiAt, ha]

/-- `∑ ζ_i (t+a_i)^{-r_i} + ζ_i ε_{r_i} (t-a_i)^{-r_i}`. -/
def rowF (m : ℕ) (ζ : Idx m → ℚ) (ε : ℕ → ℚ) (t : L) : L :=
  ∑ i : Idx m, (ζ i : L) * Qf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (ε ((i.2 : ℕ) + 1) : L) t

section Local3
variable (σ : Setting p L) {m : ℕ}

theorem row_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (ζ : Idx m → ℚ) (ε : ℕ → ℚ)
    (hε : ∀ r, ε r ∈ Zp p) (hζ : InLamI m p ζ) :
    Ik p σ.S 2 (rowF m ζ ε (Tl σ a) - p * ∑ i : Idx m,
      Aterm m p a ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (ε ((i.2 : ℕ) + 1)) (ζ i) σ.W) := by
  unfold rowF
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Ik_sum _ _ _ fun i _ => ?_
  have h1 := i.1.isLt
  have h2 := i.2.isLt
  refine term_dec σ hmp a ha _ _ ⟨by omega, by omega⟩ (by omega) _ _ (hε _) (hζ.1 i) ?_
  intro hc
  have := hζ.2 i hc
  rwa [show (i.2 : ℕ) + 1 + 1 = (i.2 : ℕ) + 2 by ring]

end Local3

theorem sum_Aterm {m : ℕ} (a : ℕ) (ha : a ∈ pairs m p) (ζ : Idx m → ℚ) (ε : ℕ → ℚ) (W : L) :
    ∑ i : Idx m, Aterm m p a ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (ε ((i.2 : ℕ) + 1)) (ζ i) W =
      (((∑ i : Idx m, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else
          ζ i * Qf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (ε ((i.2 : ℕ) + 1)) (a : ℚ)) / p : ℚ) : L)
      + (((∑ i : Idx m, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else
          ζ i * dQf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (ε ((i.2 : ℕ) + 1)) (a : ℚ)) : ℚ) : L) * W
      + ((ε 1 * xiAt m ζ a 0 / (p : ℚ) ^ 2 : ℚ) : L) * W⁻¹
      + ((ε 2 * xiAt m ζ a 1 / (p : ℚ) ^ 3 : ℚ) : L) * W⁻¹ ^ 2
      + ((xiAt m ζ (p - a) 0 / (p : ℚ) ^ 2 : ℚ) : L) * (W + 1)⁻¹
      + ((xiAt m ζ (p - a) 1 / (p : ℚ) ^ 3 : ℚ) : L) * (W + 1)⁻¹ ^ 2 := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  simp only [Aterm, Finset.sum_add_distrib]
  rw [sum_at m a ⟨ha1, ha2⟩, sum_at m (p - a) ⟨by omega, by omega⟩, xiAt_eq m ζ a ⟨ha1, ha2⟩,
    xiAt_eq m ζ a ⟨ha1, ha2⟩, xiAt_eq m ζ (p - a) ⟨by omega, by omega⟩,
    xiAt_eq m ζ (p - a) ⟨by omega, by omega⟩]
  push_cast [Finset.sum_div, Finset.sum_mul]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one]
  ring


/-! ### The reduced functions -/

/-- `F = (w^{-1}, w^{-2}, (w+1)^{-1}, (w+1)^{-2}, 1, w)`. -/
def Fb (W : L) : Fin 6 → L := ![W⁻¹, W⁻¹ ^ 2, (W + 1)⁻¹, (W + 1)⁻¹ ^ 2, 1, W]

/-- `Ū = w^{-2} + (w+1)^{-2}`. -/
def Ub (W : L) : L := W⁻¹ ^ 2 + (W + 1)⁻¹ ^ 2

/-- The functions `H_1, …, H_6`. -/
def Hb (W : L) : Fin 6 → L :=
  ![(Ub W - 1) * W⁻¹, (Ub W - 1) * W⁻¹ ^ 2 + 2 * W⁻¹, (Ub W - 1) * (W + 1)⁻¹,
    (Ub W - 1) * (W + 1)⁻¹ ^ 2 - 2 * (W + 1)⁻¹, Ub W, W * Ub W]

/-- `f̄`. -/
noncomputable def Fbar (m p : ℕ) (ξ : Idx m → ℚ) (a : ℕ) (W : L) : L := ∑ l : Fin 6, (xv m p ξ a l : L) * Fb W l

/-- `ḡ`. -/
noncomputable def Gbar (m p : ℕ) (η : Idx m → ℚ) (a : ℕ) (W : L) : L := ∑ l : Fin 6, (yv m p η a l : L) * Fb W l

/-- `h̄`. -/
noncomputable def Hbar (m p : ℕ) (η : Idx m → ℚ) (a : ℕ) (W : L) : L := ∑ l : Fin 6, (yv m p η a l : L) * Hb W l

/-- `f_ξ` over `L`. -/
def fEL (m : ℕ) (ξ : Idx m → ℚ) (t : L) : L := ∑ i : Idx m, (ξ i : L) * Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) t

/-- `g_η` over `L`. -/
def gL (m : ℕ) (η : Idx m → ℚ) (t : L) : L := ∑ j : Idx m, (η j : L) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) t

/-- `g*_η` over `L`. -/
noncomputable def gHL (m : ℕ) (α : ℚ) (η : Idx m → ℚ) (t : L) : L :=
  ∑ j : Idx m, (η j : L) * Hf m (α : L) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) t

theorem fEL_eq (m : ℕ) (ξ : Idx m → ℚ) (t : L) : fEL m ξ t = rowF m ξ (fun r => (-1) ^ r) t := by
  simp [fEL, rowF, Qf, Ef]

theorem gL_eq (m : ℕ) (η : Idx m → ℚ) (t : L) : gL m η t = rowF m η (fun r => -(-1) ^ r) t := by
  simp only [gL, rowF, Qf, Of]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem sum_Aterm_E {m : ℕ} (a : ℕ) (ha : a ∈ pairs m p) (ξ : Idx m → ℚ) (W : L) :
    ∑ i : Idx m, Aterm m p a ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) ((fun r : ℕ => (-1 : ℚ) ^ r) ((i.2 : ℕ) + 1))
      (ξ i) W = Fbar m p ξ a W := by
  rw [sum_Aterm a ha]
  simp only [Fbar, Fin.sum_univ_six, xv, Fb, f0, df0, Qf, dQf, Ef, dEf]
  simp
  ring

theorem sum_Aterm_O {m : ℕ} (a : ℕ) (ha : a ∈ pairs m p) (η : Idx m → ℚ) (W : L) :
    ∑ i : Idx m, Aterm m p a ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
      ((fun r : ℕ => -(-1 : ℚ) ^ r) ((i.2 : ℕ) + 1)) (η i) W = Gbar m p η a W := by
  rw [sum_Aterm (ε := fun r : ℕ => -(-1 : ℚ) ^ r) a ha]
  have e1 : (∑ i : Idx m, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else
      η i * Qf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (-(-1 : ℚ) ^ ((i.2 : ℕ) + 1)) (a : ℚ)) = g0 m p η a := by
    simp only [g0, Qf, Of]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have e2 : (∑ i : Idx m, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else
      η i * dQf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) (-(-1 : ℚ) ^ ((i.2 : ℕ) + 1)) (a : ℚ)) = dg0 m p η a := by
    simp only [dg0, dQf, dOf]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e1, e2]
  simp only [Gbar, Fin.sum_univ_six, yv, Fb]
  simp
  ring


/-! ### `λ_b` and `μ_b` -/

theorem lam_cast (m : ℕ) (b : ℤ) : (lam m b : L) = ((lam m b : ℚ) : L) := by
  simp only [lam, Ring.inverse_eq_inv', Rat.cast_sum, Rat.cast_pow, Rat.cast_inv, Rat.cast_intCast]

theorem mu_cast (m : ℕ) (b : ℤ) : (mu m b : L) = ((mu m b : ℚ) : L) := by
  simp only [mu, Ring.inverse_eq_inv', Rat.cast_sum, Rat.cast_pow, Rat.cast_inv, Rat.cast_intCast,
    Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat]

theorem inv_diff_mem {m : ℕ} (hmp : m < p) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m) (z : ℤ)
    (hz : z ∈ (poles m).erase (b : ℤ)) (hz' : z ≠ (b : ℤ) - p) :
    ((((z - b : ℤ)) : ℚ))⁻¹ ∈ Zp p := by
  simp only [poles, Finset.mem_erase, Finset.mem_Icc] at hz
  apply zp_inv_int
  intro hd
  have : ¬ (p : ℤ) ∣ ((b : ℤ) - z) :=
    not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
  exact this (by have := dvd_neg.2 hd; simpa using this)

theorem lam_coll {m : ℕ} (hmp : m < p) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m) (hc : p ≤ m + b) :
    (lam m (b : ℤ) : ℚ) - ((p : ℚ)⁻¹) ^ 2 ∈ Zp p := by
  have hz : (b : ℤ) - p ∈ (poles m).erase (b : ℤ) := by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega
  unfold lam
  rw [← Finset.add_sum_erase _ _ hz]
  have e : Ring.inverse ((((b : ℤ) - p - b : ℤ)) : ℚ) ^ 2 = ((p : ℚ)⁻¹) ^ 2 := by
    rw [Ring.inverse_eq_inv']; push_cast; ring
  rw [e, add_sub_cancel_left]
  refine sum_mem fun z hz' => ?_
  rw [Ring.inverse_eq_inv']
  exact pow_mem (inv_diff_mem hmp b hb z (Finset.mem_of_mem_erase hz') (Finset.ne_of_mem_erase hz')) 2

theorem mu_coll {m : ℕ} (hmp : m < p) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m) (hc : p ≤ m + b) :
    (mu m (b : ℤ) : ℚ) - 2 * ((p : ℚ)⁻¹) ^ 3 ∈ Zp p := by
  have hz : (b : ℤ) - p ∈ (poles m).erase (b : ℤ) := by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega
  unfold mu
  rw [← Finset.add_sum_erase _ _ hz]
  have e : Ring.inverse ((((b : ℤ) - p - b : ℤ)) : ℚ) ^ 3 = -((p : ℚ)⁻¹) ^ 3 := by
    rw [Ring.inverse_eq_inv']; push_cast; ring
  rw [e, show -2 * (-((p : ℚ)⁻¹) ^ 3 + ∑ x ∈ ((poles m).erase (b : ℤ)).erase ((b : ℤ) - p),
      Ring.inverse (((x - b : ℤ)) : ℚ) ^ 3) - 2 * ((p : ℚ)⁻¹) ^ 3 =
      -2 * ∑ x ∈ ((poles m).erase (b : ℤ)).erase ((b : ℤ) - p),
      Ring.inverse (((x - b : ℤ)) : ℚ) ^ 3 by ring]
  refine mul_mem (by simp) (sum_mem fun z hz' => ?_)
  rw [Ring.inverse_eq_inv']
  exact pow_mem (inv_diff_mem hmp b hb z (Finset.mem_of_mem_erase hz') (Finset.ne_of_mem_erase hz')) 3

theorem lam_nc {m : ℕ} (hmp : m < p) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m) (hnc : ¬ p ≤ m + b) :
    (lam m (b : ℤ) : ℚ) ∈ Zp p := by
  unfold lam
  refine sum_mem fun z hz => ?_
  rw [Ring.inverse_eq_inv']
  exact pow_mem (inv_diff_mem hmp b hb z hz (by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc] at hz; omega)) 2

theorem mu_nc {m : ℕ} (hmp : m < p) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m) (hnc : ¬ p ≤ m + b) :
    (mu m (b : ℤ) : ℚ) ∈ Zp p := by
  unfold mu
  refine mul_mem (by simp) (sum_mem fun z hz => ?_)
  rw [Ring.inverse_eq_inv']
  exact pow_mem (inv_diff_mem hmp b hb z hz (by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc] at hz; omega)) 3


/-- The contribution of `p η (λ_b + 15α) O_{b,s}` to the reduction. -/
def B2 (p a b s : ℕ) (η : ℚ) (W : L) : L :=
  (if b = a then ((-(-1) ^ s * η / (p : ℚ) ^ (s + 1) : ℚ) : L) * W⁻¹ ^ s else 0)
  + (if b = p - a then ((η / (p : ℚ) ^ (s + 1) : ℚ) : L) * (W + 1)⁻¹ ^ s else 0)

/-- The contribution of `p η μ_b O_{b,1}` to the reduction. -/
def B3 (p a b s : ℕ) (η : ℚ) (W : L) : L :=
  (if b = a then (if s = 2 then ((2 * η / (p : ℚ) ^ 3 : ℚ) : L) * W⁻¹ else 0) else 0)
  + (if b = p - a then (if s = 2 then ((2 * η / (p : ℚ) ^ 3 : ℚ) : L) * (W + 1)⁻¹ else 0) else 0)

section Local4
variable (σ : Setting p L) {m : ℕ}

theorem term2_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (b s : ℕ) (hb : 1 ≤ b ∧ b ≤ m)
    (hs : s = 1 ∨ s = 2) (α η : ℚ) (hα : α ∈ Zp p) (hη : η ∈ Zp p)
    (hηc : p ≤ m + b → η / (p : ℚ) ^ (s + 1) ∈ Zp p) :
    Ik p σ.S 1 ((p : L) * (η : L) * ((lam m (b : ℤ) : L) + 15 * (α : L)) * Of b s (Tl σ a)
      - B2 p a b s η σ.W) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have hp0 : (p : L) ≠ 0 := p_ne_L
  have hW0 := σ.hW0
  have hW1 := σ.hW1
  have hWS := σ.hW
  have hWi := σ.hWi
  have hW1i := σ.hW1i
  have hαS := σ.zp hα
  have hηS := σ.zp hη
  rw [lam_cast]
  by_cases hc : p ≤ m + b
  · obtain ⟨ζ', hζ', rfl⟩ : ∃ ζ' ∈ Zp p, η = (p : ℚ) ^ (s + 1) * ζ' :=
      ⟨η / (p : ℚ) ^ (s + 1), hηc hc, by
        have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hpq)]⟩
    have hζ'S := σ.zp hζ'
    obtain ⟨l', hl', hl⟩ : ∃ l' ∈ Zp p, (lam m (b : ℤ) : ℚ) = ((p : ℚ)⁻¹) ^ 2 + l' :=
      ⟨_, lam_coll hmp b hb hc, by ring⟩
    have hl'S := σ.zp hl'
    rw [hl]
    by_cases h1 : b = a
    · subst h1
      have hne : b ≠ p - b := by omega
      have hc1 : ¬ (p : ℤ) ∣ ((2 * b : ℕ) : ℤ) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV := (σ.hu _ hc1).2
      have hT1 : Tl σ b + (b : L) = (((2 * b : ℕ) : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      have hT2 : Tl σ b - (b : L) = p * σ.W := by unfold Tl; ring
      simp only [B2, hne, ite_true, ite_false, add_zero]
      unfold Of
      rw [hT1, hT2]
      generalize ((((2 * b : ℕ) : ℤ) : L) + p * σ.W)⁻¹ = V at hV ⊢
      rcases hs with rfl | rfl
      · refine ⟨(ζ' : L) * V + (ζ' : L) * p * ((l' : L) + 15 * α) * (p * V + σ.W⁻¹), by smem, ?_⟩
        push_cast; field_simp; ring
      · refine ⟨(ζ' : L) * p * V ^ 2 + (ζ' : L) * p * ((l' : L) + 15 * α) *
          (p ^ 2 * V ^ 2 - σ.W⁻¹ ^ 2), by smem, ?_⟩
        push_cast; field_simp; ring
    by_cases h2 : b = p - a
    · subst h2
      have hc2 : ¬ (p : ℤ) ∣ (2 * (a : ℤ) - p) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV := (σ.hu _ hc2).2
      have hT1 : Tl σ a + ((p - a : ℕ) : L) = p * (σ.W + 1) := by
        unfold Tl; rw [Nat.cast_sub (by omega)]; ring
      have hT2 : Tl σ a - ((p - a : ℕ) : L) = ((2 * (a : ℤ) - p : ℤ) : L) + p * σ.W := by
        unfold Tl; rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp only [B2, h1, ite_true, ite_false, zero_add]
      unfold Of
      rw [hT1, hT2]
      generalize (((2 * (a : ℤ) - p : ℤ) : L) + p * σ.W)⁻¹ = V at hV ⊢
      rcases hs with rfl | rfl
      · refine ⟨(ζ' : L) * p * ((l' : L) + 15 * α) * (σ.W + 1)⁻¹
          + (ζ' : L) * (1 + p ^ 2 * ((l' : L) + 15 * α)) * V, by smem, ?_⟩
        push_cast; field_simp; ring
      · refine ⟨(ζ' : L) * p * ((l' : L) + 15 * α) * (σ.W + 1)⁻¹ ^ 2
          - (ζ' : L) * (1 + p ^ 2 * ((l' : L) + 15 * α)) * p * V ^ 2, by smem, ?_⟩
        push_cast; field_simp; ring
    · have hc1 : ¬ (p : ℤ) ∣ ((a + b : ℕ) : ℤ) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hc2 : ¬ (p : ℤ) ∣ ((a : ℤ) - b) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV1 := (σ.hu _ hc1).2
      have hV2 := (σ.hu _ hc2).2
      have hT1 : Tl σ a + (b : L) = (((a + b : ℕ) : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      have hT2 : Tl σ a - (b : L) = (((a : ℤ) - b : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      simp only [B2, h1, h2, ite_false, add_zero, sub_zero]
      unfold Of
      rw [hT1, hT2]
      generalize ((((a + b : ℕ) : ℤ) : L) + p * σ.W)⁻¹ = V1 at hV1 ⊢
      generalize ((((a : ℤ) - b : ℤ) : L) + p * σ.W)⁻¹ = V2 at hV2 ⊢
      refine ⟨(ζ' : L) * (1 + p ^ 2 * ((l' : L) + 15 * α)) * p ^ (s - 1) *
        (V1 ^ s - (-1) ^ s * V2 ^ s), by smem, ?_⟩
      rcases hs with rfl | rfl
      · push_cast; field_simp; ring
      · push_cast; field_simp; ring
  · have hne1 : b ≠ a := by omega
    have hne2 : b ≠ p - a := by omega
    simp only [B2, hne1, hne2, ite_false, add_zero, sub_zero]
    have hc1 : ¬ (p : ℤ) ∣ ((a + b : ℕ) : ℤ) :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have hc2 : ¬ (p : ℤ) ∣ ((a : ℤ) - b) :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have hV1 := (σ.hu _ hc1).2
    have hV2 := (σ.hu _ hc2).2
    have hT1 : Tl σ a + (b : L) = (((a + b : ℕ) : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    have hT2 : Tl σ a - (b : L) = (((a : ℤ) - b : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    have hlS := σ.zp (lam_nc hmp b hb hc)
    unfold Of
    rw [hT1, hT2]
    refine ⟨(η : L) * (((lam m (b : ℤ) : ℚ) : L) + 15 * α) *
      (((((a + b : ℕ) : ℤ) : L) + p * σ.W)⁻¹ ^ s
        - (-1) ^ s * ((((a : ℤ) - b : ℤ) : L) + p * σ.W)⁻¹ ^ s), by smem, ?_⟩
    ring

theorem term3_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (b s : ℕ) (hb : 1 ≤ b ∧ b ≤ m)
    (hs : s = 1 ∨ s = 2) (η : ℚ) (hη : η ∈ Zp p)
    (hηc : p ≤ m + b → η / (p : ℚ) ^ (s + 1) ∈ Zp p) :
    Ik p σ.S 1 ((if s = 2 then (p : L) * (η : L) * (mu m (b : ℤ) : L) * Of b 1 (Tl σ a) else 0)
      - B3 p a b s η σ.W) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  rcases hs with rfl | rfl
  · simp only [B3, show (1 : ℕ) ≠ 2 by omega, ite_false, ite_self, add_zero, sub_zero]
    exact Ik_zero _ 1
  have hp0 : (p : L) ≠ 0 := p_ne_L
  have hW0 := σ.hW0
  have hW1 := σ.hW1
  have hWS := σ.hW
  have hWi := σ.hWi
  have hW1i := σ.hW1i
  have hηS := σ.zp hη
  rw [mu_cast]
  simp only [ite_true]
  by_cases hc : p ≤ m + b
  · obtain ⟨ζ', hζ', rfl⟩ : ∃ ζ' ∈ Zp p, η = (p : ℚ) ^ 3 * ζ' :=
      ⟨η / (p : ℚ) ^ 3, hηc hc, by
        have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hpq)]⟩
    have hζ'S := σ.zp hζ'
    obtain ⟨l', hl', hl⟩ : ∃ l' ∈ Zp p, (mu m (b : ℤ) : ℚ) = 2 * ((p : ℚ)⁻¹) ^ 3 + l' :=
      ⟨_, mu_coll hmp b hb hc, by ring⟩
    have hl'S := σ.zp hl'
    rw [hl]
    by_cases h1 : b = a
    · subst h1
      have hne : b ≠ p - b := by omega
      have hc1 : ¬ (p : ℤ) ∣ ((2 * b : ℕ) : ℤ) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV := (σ.hu _ hc1).2
      have hT1 : Tl σ b + (b : L) = (((2 * b : ℕ) : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      have hT2 : Tl σ b - (b : L) = p * σ.W := by unfold Tl; ring
      simp only [B3, hne, ite_true, ite_false, add_zero]
      unfold Of
      rw [hT1, hT2]
      generalize ((((2 * b : ℕ) : ℤ) : L) + p * σ.W)⁻¹ = V at hV ⊢
      refine ⟨2 * (ζ' : L) * V + (ζ' : L) * p ^ 2 * (l' : L) * (p * V + σ.W⁻¹), by smem, ?_⟩
      push_cast; field_simp; ring
    by_cases h2 : b = p - a
    · subst h2
      have hc2 : ¬ (p : ℤ) ∣ (2 * (a : ℤ) - p) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV := (σ.hu _ hc2).2
      have hT1 : Tl σ a + ((p - a : ℕ) : L) = p * (σ.W + 1) := by
        unfold Tl; rw [Nat.cast_sub (by omega)]; ring
      have hT2 : Tl σ a - ((p - a : ℕ) : L) = ((2 * (a : ℤ) - p : ℤ) : L) + p * σ.W := by
        unfold Tl; rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp only [B3, h1, ite_true, ite_false, zero_add]
      unfold Of
      rw [hT1, hT2]
      generalize (((2 * (a : ℤ) - p : ℤ) : L) + p * σ.W)⁻¹ = V at hV ⊢
      refine ⟨2 * (ζ' : L) * V + (ζ' : L) * p ^ 2 * (l' : L) * ((σ.W + 1)⁻¹ + p * V),
        by smem, ?_⟩
      push_cast; field_simp; ring
    · have hc1 : ¬ (p : ℤ) ∣ ((a + b : ℕ) : ℤ) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hc2 : ¬ (p : ℤ) ∣ ((a : ℤ) - b) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      have hV1 := (σ.hu _ hc1).2
      have hV2 := (σ.hu _ hc2).2
      have hT1 : Tl σ a + (b : L) = (((a + b : ℕ) : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      have hT2 : Tl σ a - (b : L) = (((a : ℤ) - b : ℤ) : L) + p * σ.W := by
        unfold Tl; push_cast; ring
      simp only [B3, h1, h2, ite_false, add_zero, sub_zero]
      unfold Of
      rw [hT1, hT2]
      generalize ((((a + b : ℕ) : ℤ) : L) + p * σ.W)⁻¹ = V1 at hV1 ⊢
      generalize ((((a : ℤ) - b : ℤ) : L) + p * σ.W)⁻¹ = V2 at hV2 ⊢
      refine ⟨(ζ' : L) * (2 + p ^ 3 * (l' : L)) * (V1 + V2), by smem, ?_⟩
      push_cast; field_simp; ring
  · have hne1 : b ≠ a := by omega
    have hne2 : b ≠ p - a := by omega
    simp only [B3, hne1, hne2, ite_false, add_zero, sub_zero]
    have hc1 : ¬ (p : ℤ) ∣ ((a + b : ℕ) : ℤ) :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have hc2 : ¬ (p : ℤ) ∣ ((a : ℤ) - b) :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have hV1 := (σ.hu _ hc1).2
    have hV2 := (σ.hu _ hc2).2
    have hT1 : Tl σ a + (b : L) = (((a + b : ℕ) : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    have hT2 : Tl σ a - (b : L) = (((a : ℤ) - b : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    have hlS := σ.zp (mu_nc hmp b hb hc)
    unfold Of
    rw [hT1, hT2]
    refine ⟨(η : L) * (((mu m (b : ℤ) : ℚ) : L)) *
      (((((a + b : ℕ) : ℤ) : L) + p * σ.W)⁻¹ ^ 1
        - (-1) ^ 1 * ((((a : ℤ) - b : ℤ) : L) + p * σ.W)⁻¹ ^ 1), by smem, ?_⟩
    ring

end Local4


theorem sum_B2 {m : ℕ} (a : ℕ) (ha : a ∈ pairs m p) (η : Idx m → ℚ) (W : L) :
    ∑ j : Idx m, B2 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) W =
      (yv m p η a 0 : L) * W⁻¹ + (yv m p η a 1 : L) * W⁻¹ ^ 2
        + (yv m p η a 2 : L) * (W + 1)⁻¹ + (yv m p η a 3 : L) * (W + 1)⁻¹ ^ 2 := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  simp only [B2, Finset.sum_add_distrib]
  rw [sum_at m a ⟨ha1, ha2⟩, sum_at m (p - a) ⟨by omega, by omega⟩]
  simp only [yv, xiAt_eq m η a ⟨ha1, ha2⟩, xiAt_eq m η (p - a) ⟨by omega, by omega⟩]
  simp
  ring

theorem sum_B3 {m : ℕ} (a : ℕ) (ha : a ∈ pairs m p) (η : Idx m → ℚ) (W : L) :
    ∑ j : Idx m, B3 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) W =
      -2 * (yv m p η a 1 : L) * W⁻¹ + 2 * (yv m p η a 3 : L) * (W + 1)⁻¹ := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  simp only [B3, Finset.sum_add_distrib]
  rw [sum_at m a ⟨ha1, ha2⟩, sum_at m (p - a) ⟨by omega, by omega⟩]
  simp only [yv, xiAt_eq m η a ⟨ha1, ha2⟩, xiAt_eq m η (p - a) ⟨by omega, by omega⟩]
  simp
  ring

theorem gHL_split (m : ℕ) (α : ℚ) (η : Idx m → ℚ) (t : L) :
    (p : L) * gHL m α η t = ((p : L) ^ 2 * Uf m t) * (gL m η t / p)
      - ∑ j : Idx m, (p : L) * (η j : L) * ((lam m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) + 15 * (α : L))
          * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) t
      - ∑ j : Idx m, (if (j.2 : ℕ) + 1 = 2 then (p : L) * (η j : L) *
          (mu m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) * Of ((j.1 : ℕ) + 1) 1 t else 0) := by
  have hp0 : (p : L) ≠ 0 := p_ne_L
  simp only [gHL, gL, Hf, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · field_simp; ring
  · field_simp; ring

theorem Hbar_eq {m : ℕ} (a : ℕ) (ha : a ∈ pairs m p) (η : Idx m → ℚ) (W : L) :
    Ub W * Gbar m p η a W - ∑ j : Idx m, B2 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) W
      - ∑ j : Idx m, B3 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) W = Hbar m p η a W := by
  rw [sum_B2 a ha, sum_B3 a ha]
  simp only [Gbar, Hbar, Fin.sum_univ_six, Fb, Hb]
  simp
  ring

/-! ### Integrality of the coordinates -/

theorem inv_add_mem (a a' : ℕ) (h : ¬ (p : ℤ) ∣ ((a + a' : ℕ) : ℤ)) :
    ((a : ℚ) + (a' : ℚ))⁻¹ ∈ Zp p := by
  have := zp_inv_int (p := p) _ h
  push_cast at this
  exact this

theorem inv_sub_mem (a a' : ℕ) (h : ¬ (p : ℤ) ∣ ((a : ℤ) - a')) :
    ((a : ℚ) - (a' : ℚ))⁻¹ ∈ Zp p := by
  have := zp_inv_int (p := p) _ h
  push_cast at this
  exact this

theorem df0_mem {m : ℕ} (hmp : m < p) (ξ : Idx m → ℚ) (hξ : ∀ i, ξ i ∈ Zp p) (a : ℕ)
    (ha : a ∈ pairs m p) : df0 m p ξ a ∈ Zp p := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  refine sum_mem fun i _ => ?_
  split_ifs with hc
  · exact zero_mem _
  have h1 := i.1.isLt
  have e1 := inv_add_mem (p := p) a ((i.1 : ℕ) + 1)
    (not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega))
  have e2 := inv_sub_mem (p := p) a ((i.1 : ℕ) + 1)
    (not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega))
  have hx := hξ i
  unfold dEf
  push_cast at e1 e2 ⊢
  apply_rules (maxDepth := 40) [add_mem, mul_mem, sub_mem, neg_mem, pow_mem, one_mem, zero_mem,
    natCast_mem, intCast_mem]

theorem dg0_mem {m : ℕ} (hmp : m < p) (η : Idx m → ℚ) (hη : ∀ i, η i ∈ Zp p) (a : ℕ)
    (ha : a ∈ pairs m p) : dg0 m p η a ∈ Zp p := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  refine sum_mem fun i _ => ?_
  split_ifs with hc
  · exact zero_mem _
  have h1 := i.1.isLt
  have e1 := inv_add_mem (p := p) a ((i.1 : ℕ) + 1)
    (not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega))
  have e2 := inv_sub_mem (p := p) a ((i.1 : ℕ) + 1)
    (not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega))
  have hx := hη i
  unfold dOf
  push_cast at e1 e2 ⊢
  apply_rules (maxDepth := 40) [add_mem, mul_mem, sub_mem, neg_mem, pow_mem, one_mem, zero_mem,
    natCast_mem, intCast_mem]

theorem coll_mem {m : ℕ} (ζ : Idx m → ℚ) (hζ : InLamI m p ζ) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m)
    (hc : p ≤ m + b) (r : Fin 2) : xiAt m ζ b r / (p : ℚ) ^ ((r : ℕ) + 2) ∈ Zp p := by
  rw [xiAt_eq m ζ b hb]
  exact hζ.2 _ (by simp only; omega)

theorem xv_mem_aux {m : ℕ} (hmp : m < p) (ξ : Idx m → ℚ) (hξ : InLam m p ξ) (a : ℕ)
    (ha : a ∈ pairs m p) (i : Fin 6) : xv m p ξ a i ∈ Zp p := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have c0 := coll_mem ξ hξ.1 a ⟨ha1, ha2⟩ ha3 0
  have c1 := coll_mem ξ hξ.1 a ⟨ha1, ha2⟩ ha3 1
  have c2 := coll_mem ξ hξ.1 (p - a) ⟨by omega, by omega⟩ (by omega) 0
  have c3 := coll_mem ξ hξ.1 (p - a) ⟨by omega, by omega⟩ (by omega) 1
  simp only [Fin.val_zero, Fin.val_one, zero_add] at c0 c1 c2 c3
  fin_cases i
  · simp only [xv]; simpa [neg_div] using neg_mem c0
  · simpa [xv] using c1
  · simpa [xv] using c2
  · simpa [xv] using c3
  · simpa [xv] using hξ.2 a ha
  · simpa [xv] using df0_mem hmp ξ hξ.1.1 a ha

theorem yv_mem_aux {m : ℕ} (hmp : m < p) (η : Idx m → ℚ) (hη : InLamO m p η) (a : ℕ)
    (ha : a ∈ pairs m p) (i : Fin 6) : yv m p η a i ∈ Zp p := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have c0 := coll_mem η hη.1 a ⟨ha1, ha2⟩ ha3 0
  have c1 := coll_mem η hη.1 a ⟨ha1, ha2⟩ ha3 1
  have c2 := coll_mem η hη.1 (p - a) ⟨by omega, by omega⟩ (by omega) 0
  have c3 := coll_mem η hη.1 (p - a) ⟨by omega, by omega⟩ (by omega) 1
  simp only [Fin.val_zero, Fin.val_one, zero_add] at c0 c1 c2 c3
  fin_cases i
  · simpa [yv] using c0
  · simp only [yv]; simpa [neg_div] using neg_mem c1
  · simpa [yv] using c2
  · simpa [yv] using c3
  · simpa [yv] using hη.2 a ha
  · simpa [yv] using dg0_mem hmp η hη.1.1 a ha

section Local5
variable (σ : Setting p L) {m : ℕ}

theorem Fb_mem (l : Fin 6) : Fb σ.W l ∈ σ.S := by
  have hWS := σ.hW
  have hWi := σ.hWi
  have hW1i := σ.hW1i
  fin_cases l <;> simp [Fb, -inv_pow] <;> smem

theorem Ub_mem : Ub σ.W ∈ σ.S := by
  have hWi := σ.hWi
  have hW1i := σ.hW1i
  unfold Ub; smem

theorem Hb_mem (l : Fin 6) : Hb σ.W l ∈ σ.S := by
  have hWS := σ.hW
  have hWi := σ.hWi
  have hW1i := σ.hW1i
  have hU := Ub_mem σ
  fin_cases l <;> simp [Hb, -inv_pow] <;> smem

theorem U_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) :
    Ik p σ.S 2 ((p : L) ^ 2 * Uf m (Tl σ a) - Ub σ.W) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have hp0 : (p : L) ≠ 0 := p_ne_L
  have hW0 := σ.hW0
  have hW1 := σ.hW1
  have h1 : (-(a : ℤ)) ∈ poles m := by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega
  have h2 : ((p : ℤ) - a) ∈ (poles m).erase (-(a : ℤ)) := by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega
  unfold Uf
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  have e1 : Tl σ a + (((-(a : ℤ)) : ℤ) : L) = p * σ.W := by unfold Tl; push_cast; ring
  have e2 : Tl σ a + ((((p : ℤ) - a) : ℤ) : L) = p * (σ.W + 1) := by unfold Tl; push_cast; ring
  rw [e1, e2]
  refine ⟨∑ z ∈ ((poles m).erase (-(a : ℤ))).erase ((p : ℤ) - a), (Tl σ a + (z : L))⁻¹ ^ 2,
    sum_mem fun z hz => ?_, ?_⟩
  · simp only [poles, Finset.mem_erase, Finset.mem_Icc] at hz
    have hc : ¬ (p : ℤ) ∣ ((a : ℤ) + z) :=
      not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
    have e : Tl σ a + (z : L) = ((((a : ℤ) + z) : ℤ) : L) + p * σ.W := by
      unfold Tl; push_cast; ring
    rw [e]
    exact pow_mem (σ.hu _ hc).2 2
  · unfold Ub
    field_simp
    ring

theorem gH_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (α : ℚ) (hα : α ∈ Zp p)
    (η : Idx m → ℚ) (hη : InLamO m p η) :
    Ik p σ.S 1 ((p : L) * gHL m α η (Tl σ a) - Hbar m p η a σ.W) := by
  have hp0 : (p : L) ≠ 0 := p_ne_L
  have hG : Ik p σ.S 2 (gL m η (Tl σ a) - p * Gbar m p η a σ.W) := by
    rw [gL_eq, ← sum_Aterm_O a ha η σ.W]
    exact row_dec σ hmp a ha η _ (fun r => neg_mem (pow_mem (neg_mem (one_mem _)) r)) hη.1
  have hG' : Ik p σ.S 1 (gL m η (Tl σ a) / p - Gbar m p η a σ.W) := by
    have := Ik_div σ.S hG
    rwa [sub_div, mul_div_cancel_left₀ _ hp0] at this
  have hGS : Gbar m p η a σ.W ∈ σ.S := by
    unfold Gbar
    exact sum_mem fun l _ => mul_mem (σ.zp (yv_mem_aux hmp η hη a ha l)) (Fb_mem σ l)
  have hgS : gL m η (Tl σ a) / p ∈ σ.S := by
    have := mem_of_Ik σ.S hG'
    simpa using add_mem this hGS
  have hU := U_dec σ hmp a ha
  have h2 : Ik p σ.S 1 ((∑ j : Idx m, (p : L) * (η j : L) *
      ((lam m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) + 15 * (α : L)) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1)
        (Tl σ a)) - ∑ j : Idx m, B2 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) σ.W) := by
    rw [← Finset.sum_sub_distrib]
    refine Ik_sum _ _ _ fun j _ => ?_
    have h1 := j.1.isLt
    have h2 := j.2.isLt
    refine term2_dec σ hmp a ha _ _ ⟨by omega, by omega⟩ (by omega) α (η j) hα (hη.1.1 j) ?_
    intro hc
    have := hη.1.2 j hc
    rwa [show (j.2 : ℕ) + 1 + 1 = (j.2 : ℕ) + 2 by ring]
  have h3 : Ik p σ.S 1 ((∑ j : Idx m, (if (j.2 : ℕ) + 1 = 2 then (p : L) * (η j : L) *
      (mu m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) * Of ((j.1 : ℕ) + 1) 1 (Tl σ a) else 0))
        - ∑ j : Idx m, B3 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) σ.W) := by
    rw [← Finset.sum_sub_distrib]
    refine Ik_sum _ _ _ fun j _ => ?_
    have h1 := j.1.isLt
    have h2 := j.2.isLt
    refine term3_dec σ hmp a ha _ _ ⟨by omega, by omega⟩ (by omega) (η j) (hη.1.1 j) ?_
    intro hc
    have := hη.1.2 j hc
    rwa [show (j.2 : ℕ) + 1 + 1 = (j.2 : ℕ) + 2 by ring]
  rw [gHL_split, ← Hbar_eq a ha η σ.W]
  have key : (p : L) ^ 2 * Uf m (Tl σ a) * (gL m η (Tl σ a) / p)
      - ∑ j : Idx m, (p : L) * (η j : L) *
      ((lam m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) + 15 * (α : L)) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1)
        (Tl σ a)
      - ∑ j : Idx m, (if (j.2 : ℕ) + 1 = 2 then (p : L) * (η j : L) *
      (mu m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) * Of ((j.1 : ℕ) + 1) 1 (Tl σ a) else 0)
      - (Ub σ.W * Gbar m p η a σ.W - ∑ j : Idx m, B2 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) σ.W
      - ∑ j : Idx m, B3 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) σ.W) =
      ((p : L) ^ 2 * Uf m (Tl σ a) - Ub σ.W) * (gL m η (Tl σ a) / p)
      + Ub σ.W * (gL m η (Tl σ a) / p - Gbar m p η a σ.W)
      - ((∑ j : Idx m, (p : L) * (η j : L) *
      ((lam m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) + 15 * (α : L)) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1)
        (Tl σ a)) - ∑ j : Idx m, B2 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) σ.W)
      - ((∑ j : Idx m, (if (j.2 : ℕ) + 1 = 2 then (p : L) * (η j : L) *
      (mu m (((j.1 : ℕ) + 1 : ℕ) : ℤ) : L) * Of ((j.1 : ℕ) + 1) 1 (Tl σ a) else 0))
        - ∑ j : Idx m, B3 p a ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) (η j) σ.W) := by ring
  rw [key]
  exact Ik_sub _ (Ik_sub _ (Ik_add _ (Ik_mul_right _ (Ik_mono _ (by norm_num) hU) hgS)
    (Ik_mul_left _ (Ub_mem σ) hG')) h2) h3

theorem prod_dec {f g F H : L} (hF : Ik p σ.S 2 (f - p * F)) (hG : Ik p σ.S 1 (p * g - H))
    (hFS : F ∈ σ.S) (hHS : H ∈ σ.S) : Ik p σ.S 1 (f * g - F * H) := by
  obtain ⟨s, hs, e1⟩ := hF
  obtain ⟨s', hs', e2⟩ := hG
  refine ⟨F * s' + s * H + p * s * s', by smem, ?_⟩
  linear_combination g * e1 + (F + p * s) * e2


theorem f_dec (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (ξ : Idx m → ℚ) (hξ : InLamI m p ξ) :
    Ik p σ.S 2 (fEL m ξ (Tl σ a) - p * Fbar m p ξ a σ.W) := by
  rw [fEL_eq, ← sum_Aterm_E a ha ξ σ.W]
  exact row_dec σ hmp a ha ξ _ (fun r => pow_mem (neg_mem (one_mem _)) r) hξ

theorem local_main (hmp : m < p) (a : ℕ) (ha : a ∈ pairs m p) (α : ℚ) (hα : α ∈ Zp p)
    (ξ η : Idx m → ℚ) (hξ : InLam m p ξ) (hη : InLamO m p η) :
    Ik p σ.S 1 (fEL m ξ (Tl σ a) * gHL m α η (Tl σ a)
      - Fbar m p ξ a σ.W * Hbar m p η a σ.W) :=
  prod_dec σ (f_dec σ hmp a ha ξ hξ.1) (gH_dec σ hmp a ha α hα η hη)
    (sum_mem fun l _ => mul_mem (σ.zp (xv_mem_aux hmp ξ hξ a ha l)) (Fb_mem σ l))
    (sum_mem fun l _ => mul_mem (σ.zp (yv_mem_aux hmp η hη a ha l)) (Hb_mem σ l))

end Local5


/-! ### Laurent series over `ℚ` -/

/-- The field of Laurent series `ℚ((X))`. -/
abbrev KL := HahnSeries ℤ ℚ

scoped instance K_charZero : CharZero KL where
  cast_injective a b h := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_zero_natCast] at h
    exact_mod_cast HahnSeries.single_injective (0 : ℤ) h

theorem ratCast_eq_single (q : ℚ) : (q : KL) = HahnSeries.single 0 q := by
  rw [← HahnSeries.single_zero_ratCast]; simp

theorem coeff_ratCast (q : ℚ) (n : ℤ) : (q : KL).coeff n = if n = 0 then q else 0 := by
  split_ifs with h <;> simp [ratCast_eq_single, h]

theorem coeff_ratCast_mul (q : ℚ) (x : KL) (n : ℤ) : ((q : KL) * x).coeff n = q * x.coeff n := by
  rw [ratCast_eq_single, ← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]

/-- The variable `X`. -/
noncomputable def Xk : KL := HahnSeries.single 1 1

theorem geom_mul (c d : ℚ) (hc : c ≠ 0) :
    ((c : KL) + (d : KL) * Xk) *
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n => c⁻¹ ^ (n + 1) * (-d) ^ n) = 1 := by
  have h1 : ((c : KL) + (d : KL) * Xk) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c + PowerSeries.C d * PowerSeries.X) := by
    rw [map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, Xk, HahnSeries.C_apply, HahnSeries.C_apply,
      ← ratCast_eq_single, ← ratCast_eq_single]
  rw [h1, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ ℚ)]
  congr 1
  ext n
  rcases n with _ | n
  · simp [add_mul, mul_assoc, hc]
  · rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ite_false]
    have h : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (-(c⁻¹ ^ (n + 1) * (-d) ^ n * d)) * h

theorem geom_inv (c d : ℚ) (hc : c ≠ 0) : ((c : KL) + (d : KL) * Xk)⁻¹ =
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n => c⁻¹ ^ (n + 1) * (-d) ^ n) :=
  inv_eq_of_mul_eq_one_right (geom_mul c d hc)

theorem geom_ne (c d : ℚ) (hc : c ≠ 0) : ((c : KL) + (d : KL) * Xk) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (geom_mul c d hc)

theorem coeff_ofPS (x : PowerSeries ℚ) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℚ x).coeff n = if n < 0 then 0 else PowerSeries.coeff n.natAbs x :=
  PowerSeries.coeff_coe x n

/-- The power series inside `ℚ((X))`. -/
noncomputable def PSr : Subring KL := (HahnSeries.ofPowerSeries ℤ ℚ).range

theorem PSr_coeff {x : KL} (hx : x ∈ PSr) {n : ℤ} (hn : n < 0) : x.coeff n = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [coeff_ofPS, ite_eq_left_iff.2 (fun h => absurd hn h)]

theorem geom_PS (c d : ℚ) (hc : c ≠ 0) : ((c : KL) + (d : KL) * Xk)⁻¹ ∈ PSr :=
  ⟨_, (geom_inv c d hc).symm⟩

theorem ratCast_PS (q : ℚ) : (q : KL) ∈ PSr :=
  ⟨PowerSeries.C q, by rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, ← ratCast_eq_single]⟩

/-- The Laurent series with `p`-integral coefficients. -/
def PZ (p : ℕ) [Fact p.Prime] : Subring KL where
  carrier := {x | ∀ n, x.coeff n ∈ Zp p}
  mul_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_mul]
    exact sum_mem fun ij _ => mul_mem (hx _) (hy _)
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact add_mem (hx n) (hy n)
  zero_mem' n := by
    rw [HahnSeries.coeff_zero]
    exact zero_mem _
  neg_mem' {x} hx n := by
    rw [HahnSeries.coeff_neg]
    exact neg_mem (hx n)

theorem mem_PZ {x : KL} : x ∈ PZ p ↔ ∀ n, x.coeff n ∈ Zp p := Iff.rfl

theorem ratCast_PZ (q : ℚ) (hq : q ∈ Zp p) : (q : KL) ∈ PZ p := by
  intro n
  rw [coeff_ratCast]
  split_ifs
  · exact hq
  · exact zero_mem _

theorem Xk_PZ : Xk ∈ PZ p := by
  intro n
  rw [Xk, HahnSeries.coeff_single]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem Xk_ne : Xk ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

theorem Xk_inv : Xk⁻¹ = HahnSeries.single (-1) 1 := by
  rw [Xk, HahnSeries.inv_single, inv_one]

theorem Xk_inv_pow_coeff (k : ℕ) (n : ℤ) : (Xk⁻¹ ^ k).coeff n = if n = -(k : ℤ) then 1 else 0 := by
  rw [Xk_inv, HahnSeries.single_pow, HahnSeries.coeff_single, one_pow]
  simp

theorem Xk_inv_PZ : Xk⁻¹ ∈ PZ p := by
  intro n
  rw [Xk_inv, HahnSeries.coeff_single]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem geom_PZ (c d : ℚ) (hc : c ≠ 0) (hci : c⁻¹ ∈ Zp p) (hd : d ∈ Zp p) :
    ((c : KL) + (d : KL) * Xk)⁻¹ ∈ PZ p := by
  rw [geom_inv c d hc]
  intro n
  rw [coeff_ofPS]
  split_ifs
  · exact zero_mem _
  · rw [PowerSeries.coeff_mk]
    exact mul_mem (pow_mem hci _) (pow_mem (neg_mem hd) _)

theorem lin_eq (c : ℤ) (d : ℚ) (W : KL) (δ : ℚ) (hW : W = Xk - (δ : KL)) :
    (c : KL) + (d : KL) * W = ((((c : ℚ) - d * δ : ℚ)) : KL) + (d : KL) * Xk := by
  rw [hW]; push_cast; ring

/-- The setting `t = a + p X` in `ℚ((X))`. -/
noncomputable def setK0 : Setting p KL where
  S := PZ p
  W := Xk
  hZ := ratCast_PZ
  hW := Xk_PZ
  hW0 := Xk_ne
  hW1 := by
    have := geom_ne 1 1 one_ne_zero
    push_cast at this
    rwa [one_mul, add_comm] at this
  hWi := Xk_inv_PZ
  hW1i := by
    have := geom_PZ (p := p) 1 1 one_ne_zero (by simp) (one_mem _)
    push_cast at this
    rwa [one_mul, add_comm] at this
  hu c hc := by
    have hc0 : ((c : ℚ)) ≠ 0 := by
      have : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      exact_mod_cast this
    have e : (c : KL) + (p : KL) * Xk = (((c : ℚ)) : KL) + (((p : ℚ)) : KL) * Xk := by push_cast; ring
    rw [e]
    exact ⟨geom_ne _ _ hc0, geom_PZ _ _ hc0 (zp_inv_int c hc) (zp_natCast p)⟩

/-- The setting `t = a - p + p X` in `ℚ((X))`. -/
noncomputable def setK1 : Setting p KL where
  S := PZ p
  W := Xk - 1
  hZ := ratCast_PZ
  hW := sub_mem Xk_PZ (one_mem _)
  hW0 := by
    have := geom_ne (-1) 1 (by norm_num)
    push_cast at this
    rwa [one_mul, neg_add_eq_sub] at this
  hW1 := by rw [sub_add_cancel]; exact Xk_ne
  hWi := by
    have := geom_PZ (p := p) (-1) 1 (by norm_num) (by simp) (one_mem _)
    push_cast at this
    rwa [one_mul, neg_add_eq_sub] at this
  hW1i := by rw [sub_add_cancel]; exact Xk_inv_PZ
  hu c hc := by
    have hc' : ¬ (p : ℤ) ∣ (c - p) := by
      intro h; exact hc (by have := dvd_add h (dvd_refl (p : ℤ)); simpa using this)
    have hc0 : (((c - p : ℤ) : ℚ)) ≠ 0 := by
      have : c - p ≠ 0 := by rintro h; exact hc' (by rw [h]; exact dvd_zero _)
      exact_mod_cast this
    have e : (c : KL) + (p : KL) * (Xk - 1) = ((((c - p : ℤ) : ℚ)) : KL) + (((p : ℚ)) : KL) * Xk := by
      push_cast; ring
    rw [e]
    exact ⟨geom_ne _ _ hc0, geom_PZ _ _ hc0 (zp_inv_int _ hc') (zp_natCast p)⟩

/-- The setting `t = a + p` in `ℚ`. -/
noncomputable def setQ (h2 : p ≠ 2) : Setting p ℚ where
  S := Zp p
  W := 1
  hZ q hq := by simpa using hq
  hW := one_mem _
  hW0 := one_ne_zero
  hW1 := by norm_num
  hWi := by rw [inv_one]; exact one_mem _
  hW1i := by
    have := zp_inv_int (p := p) 2 (by
      intro h
      have := Int.le_of_dvd (by norm_num) h
      have hp2 := hp.out.two_le
      omega)
    norm_num at this ⊢
    exact this
  hu c hc := by
    have hc' : ¬ (p : ℤ) ∣ (c + p) := by
      intro h; exact hc (by have := dvd_sub h (dvd_refl (p : ℤ)); simpa using this)
    have hc0 : c + p ≠ 0 := by rintro h; exact hc' (by rw [h]; exact dvd_zero _)
    have e : (c : ℚ) + (p : ℚ) * 1 = ((c + p : ℤ) : ℚ) := by push_cast; ring
    rw [e]
    exact ⟨by exact_mod_cast hc0, zp_inv_int _ hc'⟩


/-! ### From partial fractions to Laurent coefficients -/

theorem ent_map {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (m : ℕ) (α : F)
    (f : ℤ → ℕ → F) (a r b s : ℕ) :
    φ (ent m α f a r b s) = ent m (φ α) (fun u k => φ (f u k)) a r b s := by
  simp only [ent, entry, Umul, PF, coef, lam, mu, map_sub, map_add, map_mul, map_sum, map_pow,
    map_neg, map_one, map_natCast, map_intCast, Ring.inverse_eq_inv', map_inv₀, apply_ite φ,
    map_zero, map_ofNat]

theorem cc_eval_L (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (T : L)
    (hpol : ∀ u ∈ poles m, T + (u : L) ≠ 0) :
    ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, ((cc m α ξ η u k : ℚ) : L) * (T + (u : L))⁻¹ ^ k =
      fEL m ξ T * gHL m α η T := by
  have hchar : ∀ n : ℕ, 0 < n → n ≤ 2 * m → (n : L) ≠ 0 := fun n hn _ => by
    exact_mod_cast hn.ne'
  have hent : ∀ (i j : Idx m), Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) T *
      Hf m (α : L) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T =
      ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, ((ent m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
        ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) : ℚ) : L) * (T + (u : L))⁻¹ ^ k := by
    intro i j
    have h1 := i.1.isLt
    have h2 := i.2.isLt
    have h3 := j.1.isLt
    have h4 := j.2.isLt
    rw [← ent_eval m (α : L) T hpol hchar _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) (by omega)]
    rw [ent_expand m (α : L) _ _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have := ent_map (Rat.castHom L) m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
      ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1)
    simp only [Rat.coe_castHom] at this
    rw [this]
    congr 1
    funext v l
    simp only [dl]
    split_ifs <;> simp
  simp only [fEL, gHL, Finset.sum_mul_sum, cc]
  push_cast
  simp only [Finset.sum_mul]
  calc ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, ∑ i : Idx m, ∑ j : Idx m,
        (ξ i : L) * (η j : L) * ((ent m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
          ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) : ℚ) : L) * (T + (u : L))⁻¹ ^ k
      = ∑ u ∈ poles m, ∑ i : Idx m, ∑ k ∈ Icc 1 6, ∑ j : Idx m,
        (ξ i : L) * (η j : L) * ((ent m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
          ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) : ℚ) : L) * (T + (u : L))⁻¹ ^ k :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ i : Idx m, ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, ∑ j : Idx m,
        (ξ i : L) * (η j : L) * ((ent m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
          ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) : ℚ) : L) * (T + (u : L))⁻¹ ^ k := Finset.sum_comm
    _ = ∑ i : Idx m, ∑ u ∈ poles m, ∑ j : Idx m, ∑ k ∈ Icc 1 6,
        (ξ i : L) * (η j : L) * ((ent m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
          ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) : ℚ) : L) * (T + (u : L))⁻¹ ^ k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ i : Idx m, ∑ j : Idx m, ∑ u ∈ poles m, ∑ k ∈ Icc 1 6,
        (ξ i : L) * (η j : L) * ((ent m α (dl u k) ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1)
          ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) : ℚ) : L) * (T + (u : L))⁻¹ ^ k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Idx m, ∑ j : Idx m, (ξ i : L) * Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) T *
        ((η j : L) * Hf m (α : L) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show (ξ i : L) * Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) T *
        ((η j : L) * Hf m (α : L) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T) =
        (ξ i : L) * (η j : L) * (Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) T *
        Hf m (α : L) ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T) by ring, hent, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring


theorem dXk_inv_pow (d : ℚ) (k : ℕ) : ((d : KL) * Xk)⁻¹ ^ k = ((d⁻¹ ^ k : ℚ) : KL) * Xk⁻¹ ^ k := by
  rw [mul_inv, mul_pow]; push_cast; ring

theorem coeff_bridge (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (t₀ : ℤ) (d : ℚ) (hd : d ≠ 0) (u₀ : ℤ)
    (hu₀ : u₀ ∈ poles m) (h0 : t₀ + u₀ = 0) (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (fEL m ξ ((t₀ : KL) + (d : KL) * Xk) * gHL m α η ((t₀ : KL) + (d : KL) * Xk)).coeff (-(k : ℤ)) =
      cc m α ξ η u₀ k * d⁻¹ ^ k := by
  set T : KL := (t₀ : KL) + (d : KL) * Xk with hTdef
  have hT : ∀ u : ℤ, T + (u : KL) = ((((t₀ + u : ℤ) : ℚ)) : KL) + (d : KL) * Xk := by
    intro u; rw [hTdef]; push_cast; ring
  have hpol : ∀ u ∈ poles m, T + (u : KL) ≠ 0 := by
    intro u _
    rw [hT]
    by_cases h : t₀ + u = 0
    · rw [h]
      simp only [Int.cast_zero, Rat.cast_zero, zero_add]
      exact mul_ne_zero (by exact_mod_cast hd) Xk_ne
    · exact geom_ne _ _ (by exact_mod_cast h)
  rw [← cc_eval_L m α ξ η T hpol, HahnSeries.coeff_sum, Finset.sum_eq_single u₀]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single k]
    · rw [coeff_ratCast_mul, hT, h0]
      simp only [Int.cast_zero, Rat.cast_zero, zero_add]
      rw [dXk_inv_pow, coeff_ratCast_mul, Xk_inv_pow_coeff, ite_eq_left rfl, mul_one]
    · intro k' _ hk'
      rw [coeff_ratCast_mul, hT, h0]
      simp only [Int.cast_zero, Rat.cast_zero, zero_add]
      rw [dXk_inv_pow, coeff_ratCast_mul, Xk_inv_pow_coeff, ite_eq_right (by omega), mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_Icc.2 ⟨hk1, hk6⟩) h
  · intro u _ hne
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [coeff_ratCast_mul, hT]
    have h' : t₀ + u ≠ 0 := by omega
    rw [PSr_coeff (pow_mem (geom_PS _ _ (by exact_mod_cast h')) k') (by omega), mul_zero]
  · intro h
    exact absurd hu₀ h


/-! ### The local tables -/

/-- The constant term of `F_i H_j` in partial fractions. -/
def rho (i j : Fin 6) : ℚ :=
  val1 i j - ∑ k : Fin 6, (kap0 k i j + kap1 k i j / (2 : ℚ) ^ ((k : ℕ) + 1))

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
/-- The partial fraction decomposition of `F_i H_j`, which gives the tables `kap0`, `kap1`. -/
theorem pf_id (W : L) (h0 : W ≠ 0) (h1 : W + 1 ≠ 0) (i j : Fin 6) :
    Fb W i * Hb W j = ∑ k : Fin 6, (kap0 k i j : L) * W⁻¹ ^ ((k : ℕ) + 1)
      + ∑ k : Fin 6, (kap1 k i j : L) * (W + 1)⁻¹ ^ ((k : ℕ) + 1) + (rho i j : L) := by
  fin_cases i <;> fin_cases j <;>
  · simp only [Fb, Hb, Ub, rho, Fin.sum_univ_six, kap0, kap1, val1] <;> norm_num <;>
      field_simp <;> ring

theorem val1_eq (i j : Fin 6) : Fb (1 : ℚ) i * Hb (1 : ℚ) j = val1 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fb, Hb, Ub, val1]

theorem FH_coeff0 (i j k : Fin 6) :
    (Fb Xk i * Hb Xk j).coeff (-(((k : ℕ) + 1 : ℕ) : ℤ)) = kap0 k i j := by
  have hW1 : Xk + 1 ≠ 0 := by
    have := geom_ne 1 1 one_ne_zero
    push_cast at this
    rwa [one_mul, add_comm] at this
  have hPS : (Xk + 1)⁻¹ ∈ PSr := by
    have := geom_PS 1 1 one_ne_zero
    push_cast at this
    rwa [one_mul, add_comm] at this
  rw [pf_id Xk Xk_ne hW1 i j, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_sum, coeff_ratCast]
  simp only [coeff_ratCast_mul, Xk_inv_pow_coeff]
  have h2 : ∑ x : Fin 6, kap1 x i j * ((Xk + 1)⁻¹ ^ ((x : ℕ) + 1)).coeff (-(((k : ℕ) + 1 : ℕ) : ℤ))
      = 0 := Finset.sum_eq_zero (fun k' _ => by rw [PSr_coeff (pow_mem hPS _) (by omega), mul_zero])
  rw [h2, ite_eq_right (by omega), add_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, mul_one]
  · intro k' _ hk'
    rw [ite_eq_right, mul_zero]
    intro h
    exact hk' (Fin.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem FH_coeff1 (i j k : Fin 6) :
    (Fb (Xk - 1) i * Hb (Xk - 1) j).coeff (-(((k : ℕ) + 1 : ℕ) : ℤ)) = kap1 k i j := by
  have hW0 : Xk - 1 ≠ 0 := (setK1 (p := 2)).hW0
  have hW1 : Xk - 1 + 1 ≠ 0 := by rw [sub_add_cancel]; exact Xk_ne
  have hPS : (Xk - 1)⁻¹ ∈ PSr := by
    have := geom_PS (-1) 1 (by norm_num)
    push_cast at this
    rwa [one_mul, neg_add_eq_sub] at this
  rw [pf_id (Xk - 1) hW0 hW1 i j, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_sum, coeff_ratCast, sub_add_cancel]
  simp only [coeff_ratCast_mul, Xk_inv_pow_coeff]
  have h2 : ∑ x : Fin 6, kap0 x i j * ((Xk - 1)⁻¹ ^ ((x : ℕ) + 1)).coeff (-(((k : ℕ) + 1 : ℕ) : ℤ))
      = 0 := Finset.sum_eq_zero (fun k' _ => by rw [PSr_coeff (pow_mem hPS _) (by omega), mul_zero])
  rw [h2, ite_eq_right (by omega), add_zero, zero_add]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, mul_one]
  · intro k' _ hk'
    rw [ite_eq_right, mul_zero]
    intro h
    exact hk' (Fin.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem FbarHbar_coeff {m : ℕ} (ξ η : Idx m → ℚ) (a : ℕ) (W : KL) (n : ℤ) :
    (Fbar m p ξ a W * Hbar m p η a W).coeff n =
      ∑ i : Fin 6, ∑ j : Fin 6, xv m p ξ a i * yv m p η a j * (Fb W i * Hb W j).coeff n := by
  simp only [Fbar, Hbar, Finset.sum_mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (xv m p ξ a i : KL) * Fb W i * ((yv m p η a j : KL) * Hb W j) =
    ((xv m p ξ a i * yv m p η a j : ℚ) : KL) * (Fb W i * Hb W j) by push_cast; ring,
    coeff_ratCast_mul]


/-! ### Integrality at the non-colliding poles -/

section Integral
variable (S : Subring L) {m : ℕ} (T : L) (hT : ∀ u ∈ poles m, (T + (u : L))⁻¹ ∈ S)
include hT

theorem int_inv_pm (a : ℕ) (ha : 1 ≤ a ∧ a ≤ m) : (T + (a : L))⁻¹ ∈ S ∧ (T - (a : L))⁻¹ ∈ S := by
  have h1 := hT (a : ℤ) (by simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega)
  have h2 := hT (-(a : ℤ)) (by simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega)
  push_cast at h1 h2
  rw [← sub_eq_add_neg] at h2
  exact ⟨h1, h2⟩

theorem int_Ef (a r : ℕ) (ha : 1 ≤ a ∧ a ≤ m) : Ef a r T ∈ S := by
  obtain ⟨h1, h2⟩ := int_inv_pm S T hT a ha
  unfold Ef; smem

theorem int_Of (a r : ℕ) (ha : 1 ≤ a ∧ a ≤ m) : Of a r T ∈ S := by
  obtain ⟨h1, h2⟩ := int_inv_pm S T hT a ha
  unfold Of; smem

theorem int_U : Uf m T ∈ S := sum_mem fun z hz => pow_mem (hT z hz) 2

theorem int_fE (hZ : ∀ q : ℚ, q ∈ Zp p → (q : L) ∈ S) (ξ : Idx m → ℚ) (hξ : ∀ i, ξ i ∈ Zp p) :
    fEL m ξ T ∈ S :=
  sum_mem fun i _ => mul_mem (hZ _ (hξ i))
    (int_Ef S T hT _ _ ⟨by omega, by have := i.1.isLt; omega⟩)

omit hT in
theorem eta_lam_mem (hmp : m < p) (η : Idx m → ℚ) (hη : InLamI m p η) (j : Idx m) :
    η j * lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) ∈ Zp p := by
  have hb : 1 ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) + 1 ≤ m := ⟨by omega, by have := j.1.isLt; omega⟩
  by_cases hc : p ≤ m + ((j.1 : ℕ) + 1)
  · have h1 := hη.2 j hc
    have h2 := lam_coll hmp _ hb hc
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have e : η j * lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) =
        η j / (p : ℚ) ^ ((j.2 : ℕ) + 2) * (p : ℚ) ^ (j.2 : ℕ)
          + η j * (lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) - ((p : ℚ)⁻¹) ^ 2) := by
      field_simp; ring
    rw [e]
    exact add_mem (mul_mem h1 (pow_mem (zp_natCast p) _)) (mul_mem (hη.1 j) h2)
  · exact mul_mem (hη.1 j) (lam_nc hmp _ hb hc)

omit hT in
theorem eta_mu_mem (hmp : m < p) (η : Idx m → ℚ) (hη : InLamI m p η) (j : Idx m)
    (hj : (j.2 : ℕ) = 1) : η j * mu m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) ∈ Zp p := by
  have hb : 1 ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) + 1 ≤ m := ⟨by omega, by have := j.1.isLt; omega⟩
  by_cases hc : p ≤ m + ((j.1 : ℕ) + 1)
  · have h1 := hη.2 j hc
    rw [hj] at h1
    have h2 := mu_coll hmp _ hb hc
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have e : η j * mu m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) =
        η j / (p : ℚ) ^ (1 + 2) * 2
          + η j * (mu m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) - 2 * ((p : ℚ)⁻¹) ^ 3) := by
      field_simp; ring
    rw [e]
    exact add_mem (mul_mem h1 (by simp)) (mul_mem (hη.1 j) h2)
  · exact mul_mem (hη.1 j) (mu_nc hmp _ hb hc)

theorem int_gH (hZ : ∀ q : ℚ, q ∈ Zp p → (q : L) ∈ S) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p)
    (η : Idx m → ℚ) (hη : InLamI m p η) : gHL m α η T ∈ S := by
  unfold gHL
  refine sum_mem fun j _ => ?_
  have hb : 1 ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) + 1 ≤ m := ⟨by omega, by have := j.1.isLt; omega⟩
  have hO1 := int_Of S T hT _ ((j.2 : ℕ) + 1) hb
  have hO2 := int_Of S T hT _ 1 hb
  have hU := int_U S T hT
  have hl := hZ _ (eta_lam_mem hmp η hη j)
  have hαS := hZ _ hα
  have hηS := hZ _ (hη.1 j)
  unfold Hf
  rw [lam_cast, mu_cast]
  split_ifs with hs
  · have hmu := hZ _ (eta_mu_mem hmp η hη j (by omega))
    have e : (η j : L) * ((Uf m T - ((lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) : ℚ) : L) - 15 * (α : L))
        * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T
        - ((mu m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) : ℚ) : L) * Of ((j.1 : ℕ) + 1) 1 T) =
        (η j : L) * Uf m T * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T
        - ((η j * lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) : ℚ) : L) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T
        - 15 * (α : L) * (η j : L) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T
        - ((η j * mu m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) : ℚ) : L) * Of ((j.1 : ℕ) + 1) 1 T := by
      push_cast; ring
    rw [e]; clear hZ hT e; smem
  · have e : (η j : L) * ((Uf m T - ((lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) : ℚ) : L) - 15 * (α : L))
        * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T - 0) =
        (η j : L) * Uf m T * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T
        - ((η j * lam m ((((j.1 : ℕ) + 1 : ℕ)) : ℤ) : ℚ) : L) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T
        - 15 * (α : L) * (η j : L) * Of ((j.1 : ℕ) + 1) ((j.2 : ℕ) + 1) T := by
      push_cast; ring
    rw [e]; clear hZ hT e; smem

end Integral

end LinIndep.LocalCoeffAux

namespace LinIndep

open NonWolstenholme LocalCoeffAux

variable {m p : ℕ} [Fact p.Prime]

/-- The coefficient of `(t-a)^{-k}` is `p^k` times the coefficient of `w^{-k}` in `f̄ h̄`,
modulo `p^{k+1}`. -/
theorem cc_at_a (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLam m p ξ) (hη : InLamO m p η) (a : ℕ) (ha : a ∈ pairs m p) (k : Fin 6) :
    (cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1)
      - ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * kap0 k i j) / p ∈ Zp p := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨s, hs, e⟩ := local_main (setK0 (p := p)) hmp a ha α hα ξ η hξ hη
  have hT : Tl (setK0 (p := p)) a = (((a : ℤ)) : KL) + (((p : ℚ)) : KL) * Xk := by
    simp [Tl, setK0]
  have hc := congrArg (fun x : KL => x.coeff (-(((k : ℕ) + 1 : ℕ) : ℤ))) e
  rw [HahnSeries.coeff_sub, hT, coeff_bridge m α ξ η a p hpq (-(a : ℤ))
    (by simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega) (by ring) ((k : ℕ) + 1)
    (by omega) (by omega), show (setK0 (p := p)).W = Xk from rfl, FbarHbar_coeff] at hc
  simp only [FH_coeff0] at hc
  rw [pow_one, show (p : KL) = (((p : ℚ)) : KL) by push_cast; rfl, coeff_ratCast_mul] at hc
  rw [div_eq_mul_inv (cc m α ξ η (-(a : ℤ)) ((k : ℕ) + 1)), ← inv_pow, hc,
    mul_div_cancel_left₀ _ hpq]
  exact hs _

/-- The coefficient of `(t+p-a)^{-k}` is `p^k` times the coefficient of `(w+1)^{-k}` in `f̄ h̄`,
modulo `p^{k+1}`. -/
theorem cc_at_pa (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLam m p ξ) (hη : InLamO m p η) (a : ℕ) (ha : a ∈ pairs m p) (k : Fin 6) :
    (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1) / (p : ℚ) ^ ((k : ℕ) + 1)
      - ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * kap1 k i j) / p ∈ Zp p := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := pairs_spec ha
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨s, hs, e⟩ := local_main (setK1 (p := p)) hmp a ha α hα ξ η hξ hη
  have hT : Tl (setK1 (p := p)) a = ((((a : ℤ) - p : ℤ)) : KL) + (((p : ℚ)) : KL) * Xk := by
    simp only [Tl, setK1]; push_cast; ring
  have hc := congrArg (fun x : KL => x.coeff (-(((k : ℕ) + 1 : ℕ) : ℤ))) e
  rw [HahnSeries.coeff_sub, hT, coeff_bridge m α ξ η ((a : ℤ) - p) p hpq ((p : ℤ) - a)
    (by simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega) (by ring) ((k : ℕ) + 1)
    (by omega) (by omega), show (setK1 (p := p)).W = Xk - 1 from rfl, FbarHbar_coeff] at hc
  simp only [FH_coeff1] at hc
  rw [pow_one, show (p : KL) = (((p : ℚ)) : KL) by push_cast; rfl, coeff_ratCast_mul] at hc
  rw [div_eq_mul_inv (cc m α ξ η ((p : ℤ) - a) ((k : ℕ) + 1)), ← inv_pow, hc,
    mul_div_cancel_left₀ _ hpq]
  exact hs _

/-- The value at `t = a + p`, i.e. `w = 1`: `f(a+p) g*(a+p) ≡ (f̄ h̄)(1)`. -/
theorem val_at_ap (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLam m p ξ) (hη : InLamO m p η) (a : ℕ) (ha : a ∈ pairs m p) :
    (fE m ξ ((a : ℚ) + p) * gH m α η ((a : ℚ) + p)
      - ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * val1 i j) / p ∈ Zp p := by
  have h2 : p ≠ 2 := by omega
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨s, hs, e⟩ := local_main (setQ (p := p) h2) hmp a ha α hα ξ η hξ hη
  have hT : Tl (setQ (p := p) h2) a = (a : ℚ) + p := by simp [Tl, setQ]
  have hf : fEL m ξ ((a : ℚ) + p) = fE m ξ ((a : ℚ) + p) := by simp [fEL, fE]
  have hg : gHL m α η ((a : ℚ) + p) = gH m α η ((a : ℚ) + p) := by simp [gHL, gH]
  have hFH : Fbar m p ξ a (1 : ℚ) * Hbar m p η a (1 : ℚ) =
      ∑ i, ∑ j, xv m p ξ a i * yv m p η a j * val1 i j := by
    simp only [Fbar, Hbar, Finset.sum_mul_sum, Rat.cast_id]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← val1_eq]; ring
  rw [hT, hf, hg, show (setQ (p := p) h2).W = 1 from rfl, hFH] at e
  rw [e, pow_one, mul_div_cancel_left₀ _ hpq]
  exact hs

/-- The coefficients at the non-colliding poles are `p`-integral. -/
theorem cc_noncoll (hp : 7 ≤ p) (hmp : m < p) (α : ℚ) (hα : α ∈ Zp p) (ξ η : Idx m → ℚ)
    (hξ : InLamI m p ξ) (hη : InLamI m p η) (u : ℤ) (hu : u ∈ poles m) (hnc : |u| + m < p)
    (k : ℕ) : cc m α ξ η u k ∈ Zp p := by
  by_cases hk : k = 0 ∨ 6 < k
  · rw [cc_zero m α ξ η u k (Or.inr hk)]
    exact zero_mem _
  set T : KL := (((-u : ℤ)) : KL) + (((1 : ℚ)) : KL) * Xk with hTdef
  have h1 := le_abs_self u
  have h2 := neg_abs_le u
  have hT : ∀ u' ∈ poles m, (T + (u' : KL))⁻¹ ∈ PZ p := by
    intro u' hu'
    simp only [poles, Finset.mem_erase, Finset.mem_Icc] at hu'
    have e : T + (u' : KL) = ((((u' - u : ℤ)) : ℚ) : KL) + (((1 : ℚ)) : KL) * Xk := by
      rw [hTdef]; push_cast; ring
    rw [e]
    by_cases h : u' = u
    · rw [h, sub_self]
      simp only [Int.cast_zero, Rat.cast_zero, Rat.cast_one, zero_add, one_mul]
      exact Xk_inv_PZ
    · have hd : ¬ (p : ℤ) ∣ (u' - u) :=
        not_dvd_of_bounds _ (by omega) (by omega) (by omega) (by omega)
      exact geom_PZ _ _ (by exact_mod_cast (sub_ne_zero.2 h)) (zp_inv_int _ hd) (one_mem _)
  have hf := int_fE (PZ p) T hT ratCast_PZ ξ hξ.1
  have hg := int_gH (PZ p) T hT ratCast_PZ hmp α hα η hη
  have hc := coeff_bridge m α ξ η (-u) 1 one_ne_zero u hu (by ring) k (by omega) (by omega)
  rw [inv_one, one_pow, mul_one] at hc
  rw [← hc]
  exact mul_mem hf hg _

theorem xv_mem (hp : 7 ≤ p) (hmp : m < p) (ξ : Idx m → ℚ) (hξ : InLam m p ξ) (a : ℕ)
    (ha : a ∈ pairs m p) (i : Fin 6) : xv m p ξ a i ∈ Zp p := by
  exact xv_mem_aux hmp ξ hξ a ha i

theorem yv_mem (hp : 7 ≤ p) (hmp : m < p) (η : Idx m → ℚ) (hη : InLamO m p η) (a : ℕ)
    (ha : a ∈ pairs m p) (i : Fin 6) : yv m p η a i ∈ Zp p := by
  exact yv_mem_aux hmp η hη a ha i

end LinIndep
