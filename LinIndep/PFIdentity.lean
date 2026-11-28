/-
Algebraic properties of the partial fractions `ent`: linearity, the evaluation identity in a field,
the parity of the coefficients and the sums of the coefficients of a given order (Lemma 2.1 of the
note), together with their bilinear versions.
-/
import LinIndep.Defs
import NonWolstenholme.Interval

open Finset

namespace LinIndep

open NonWolstenholme

section Ring
variable {R : Type*} [CommRing R]

/-! ### Auxiliary definitions and lemmas -/

/-- `Ring.inverse` of an integer. -/
private noncomputable def ivt (d : ℤ) : R := Ring.inverse (d : R)

private lemma ivt_neg (d : ℤ) : (ivt (-d) : R) = -ivt d := by
  simp only [ivt, Int.cast_neg, inverse_neg']

/-- `coef` with the inverse replaced by `D`. -/
private def cfD (r s k : ℕ) (D : R) : R :=
  (-1) ^ (r - k) * ((r + s - k - 1).choose (s - 1) : R) * D ^ (r + s - k)

private lemma coef_cfD (r s k : ℕ) (d : ℤ) : (coef r s k d : R) = cfD r s k (ivt d) := rfl

/-- `PF` for `x ≠ y`, with `(y-x)^{-1}` replaced by `D`. -/
private def PFn (g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) (D : R) : R :=
  (∑ k ∈ Icc 1 r, cfD r s k D * g x k) + ∑ k ∈ Icc 1 s, cfD s r k (-D) * g y k

private lemma PF_self (g : ℤ → ℕ → R) (x : ℤ) (r s : ℕ) : PF g x r x s = g x (r + s) := by
  simp [PF]

private lemma PF_ne (g : ℤ → ℕ → R) {x y : ℤ} (h : x ≠ y) (r s : ℕ) :
    PF g x r y s = PFn g x r y s (ivt (y - x)) := by
  have e : x - y = -(y - x) := by ring
  simp only [PF, h, ↓reduceIte, PFn, coef_cfD, e, ivt_neg]

private lemma I2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
private lemma I3 : Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
private lemma I4 : Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide

private lemma PFn11 (g : ℤ → ℕ → R) (x y : ℤ) (D : R) :
    PFn g x 1 y 1 D = D * g x 1 - D * g y 1 := by
  simp [PFn, cfD]; ring

private lemma PFn12 (g : ℤ → ℕ → R) (x y : ℤ) (D : R) :
    PFn g x 1 y 2 D = D ^ 2 * g x 1 - D ^ 2 * g y 1 - D * g y 2 := by
  simp [PFn, cfD, I2]; ring

private lemma PFn21 (g : ℤ → ℕ → R) (x y : ℤ) (D : R) :
    PFn g x 2 y 1 D = -D ^ 2 * g x 1 + D * g x 2 + D ^ 2 * g y 1 := by
  simp [PFn, cfD, I2]

private lemma PFn22 (g : ℤ → ℕ → R) (x y : ℤ) (D : R) :
    PFn g x 2 y 2 D = -2 * D ^ 3 * g x 1 + D ^ 2 * g x 2 + 2 * D ^ 3 * g y 1 + D ^ 2 * g y 2 := by
  simp [PFn, cfD, I2]; ring

private lemma PFn32 (g : ℤ → ℕ → R) (x y : ℤ) (D : R) :
    PFn g x 3 y 2 D = 3 * D ^ 4 * g x 1 - 2 * D ^ 3 * g x 2 + D ^ 2 * g x 3
      - 3 * D ^ 4 * g y 1 - D ^ 3 * g y 2 := by
  simp [PFn, cfD, I2, I3]; ring

private lemma PFn42 (g : ℤ → ℕ → R) (x y : ℤ) (D : R) :
    PFn g x 4 y 2 D = -4 * D ^ 5 * g x 1 + 3 * D ^ 4 * g x 2 - 2 * D ^ 3 * g x 3 + D ^ 2 * g x 4
      + 4 * D ^ 5 * g y 1 + D ^ 4 * g y 2 := by
  simp [PFn, cfD, I2, I4]; ring

/-! ### Poles -/

private lemma mem_poles {m : ℕ} {v : ℤ} : v ∈ poles m ↔ v ≠ 0 ∧ -(m : ℤ) ≤ v ∧ v ≤ m := by
  unfold poles; rw [mem_erase, mem_Icc]

private lemma sum_poles_neg {M : Type*} [AddCommMonoid M] (m : ℕ) (h : ℤ → M) :
    ∑ z ∈ poles m, h (-z) = ∑ z ∈ poles m, h z := by
  refine sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; rw [mem_poles] at hz ⊢; omega
  · intro z hz; rw [mem_poles] at hz ⊢; omega
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

/-! ### Congruence -/

private lemma PF_congr {f g : ℤ → ℕ → R} {x y : ℤ} {r s : ℕ} (hrs : 1 ≤ r + s)
    (hx : ∀ k, 1 ≤ k → k ≤ r + s → f x k = g x k) (hy : ∀ k, 1 ≤ k → k ≤ r + s → f y k = g y k) :
    PF f x r y s = PF g x r y s := by
  unfold PF
  split_ifs with h
  · exact hx _ hrs le_rfl
  · congr 1
    · exact sum_congr rfl fun k hk => by rw [mem_Icc] at hk; rw [hx k hk.1 (by omega)]
    · exact sum_congr rfl fun k hk => by rw [mem_Icc] at hk; rw [hy k hk.1 (by omega)]

private lemma entry_congr_le {f g : ℤ → ℕ → R} {a r b s : ℕ} (hr : 1 ≤ r)
    (h : ∀ v : ℤ, (v = a ∨ v = -a ∨ v = b ∨ v = -b) → ∀ k, 1 ≤ k → k ≤ r + s → f v k = g v k) :
    entry f a r b s = entry g a r b s := by
  have hrs : 1 ≤ r + s := by omega
  have e1 : PF f a r b s = PF g a r b s := PF_congr hrs (h _ (by simp)) (h _ (by simp))
  have e2 : PF f (-a) r b s = PF g (-a) r b s := PF_congr hrs (h _ (by simp)) (h _ (by simp))
  have e3 : PF f a r (-b) s = PF g a r (-b) s := PF_congr hrs (h _ (by simp)) (h _ (by simp))
  have e4 : PF f (-a) r (-b) s = PF g (-a) r (-b) s := PF_congr hrs (h _ (by simp)) (h _ (by simp))
  unfold entry
  rw [e1, e2, e3, e4]

private lemma Umul_congr {m : ℕ} {f g : ℤ → ℕ → R}
    (h : ∀ v ∈ poles m, ∀ k, 1 ≤ k → k ≤ 6 → f v k = g v k)
    {u : ℤ} (hu : u ∈ poles m) {k : ℕ} (hk : k ≤ 4) : Umul m f u k = Umul m g u k := by
  unfold Umul
  refine sum_congr rfl fun z hz => ?_
  exact PF_congr (by omega) (fun j hj1 hj2 => h u hu j hj1 (by omega))
    (fun j hj1 hj2 => h z hz j hj1 (by omega))

private lemma mem_poles_of {m a b : ℕ} (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (v : ℤ)
    (hv : v = a ∨ v = -a ∨ v = b ∨ v = -b) : v ∈ poles m := by
  rw [mem_poles]; omega

private lemma ent_congr {m : ℕ} {α : R} {f g : ℤ → ℕ → R} {a r b s : ℕ}
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (h : ∀ v ∈ poles m, ∀ k, 1 ≤ k → k ≤ 6 → f v k = g v k) :
    ent m α f a r b s = ent m α g a r b s := by
  have hP := mem_poles_of ha hb
  have e1 : entry (Umul m f) a r b s = entry (Umul m g) a r b s :=
    entry_congr_le (by omega) fun v hv k _ hk2 => Umul_congr h (hP v hv) (by omega)
  have e2 : entry f a r b s = entry g a r b s :=
    entry_congr_le (by omega) fun v hv k hk1 hk2 => h v (hP v hv) k hk1 (by omega)
  have e3 : entry f a r b 1 = entry g a r b 1 :=
    entry_congr_le (by omega) fun v hv k hk1 hk2 => h v (hP v hv) k hk1 (by omega)
  unfold ent
  rw [e1, e2, e3]

/-! ### Linearity -/

private lemma Umul_sum {ι : Type*} (S : Finset ι) (m : ℕ) (f : ι → ℤ → ℕ → R) :
    Umul m (fun u k => ∑ n ∈ S, f n u k) = fun u k => ∑ n ∈ S, Umul m (f n) u k := by
  funext u k; simp only [Umul, PF_sum]; exact sum_comm

private lemma ent_sum {ι : Type*} (S : Finset ι) (m : ℕ) (α : R) (f : ι → ℤ → ℕ → R)
    (a r b s : ℕ) :
    ent m α (fun u k => ∑ n ∈ S, f n u k) a r b s = ∑ n ∈ S, ent m α (f n) a r b s := by
  simp only [ent, Umul_sum, entry_sum]
  split_ifs <;> simp [mul_sum, sum_sub_distrib]

private lemma Umul_mul (m : ℕ) (c : R) (f : ℤ → ℕ → R) :
    Umul m (fun u k => c * f u k) = fun u k => c * Umul m f u k := by
  funext u k; simp only [Umul, PF_mul, mul_sum]

private lemma ent_mul (m : ℕ) (α c : R) (f : ℤ → ℕ → R) (a r b s : ℕ) :
    ent m α (fun u k => c * f u k) a r b s = c * ent m α f a r b s := by
  simp only [ent, Umul_mul, entry_mul]; split_ifs <;> ring

private lemma ent_zero (m : ℕ) (α : R) (a r b s : ℕ) : ent m α (fun _ _ => 0) a r b s = 0 := by
  have h := ent_mul m α 0 (fun _ _ => (0 : R)) a r b s
  simpa using h

/-! ### Reflection -/

private lemma Umul_reflect (m : ℕ) (g : ℤ → ℕ → R) :
    Umul m (fun u k => (-1) ^ (k + 1) * g (-u) k) = fun u k => (-1) ^ (k + 1) * Umul m g (-u) k := by
  funext u k
  simp only [Umul, PF_reflect, mul_sum]
  rw [← sum_poles_neg m (fun z => (-1) ^ (k + 1) * PF g (-u) k z 2)]
  refine sum_congr rfl fun z _ => ?_
  ring

private lemma ent_reflect (m : ℕ) (α : R) (g : ℤ → ℕ → R) (a r b s : ℕ) :
    ent m α (fun u k => (-1) ^ (k + 1) * g (-u) k) a r b s = ent m α g a r b s := by
  simp only [ent, Umul_reflect, entry_reflect]


/-! ### Expansion of `entry` -/

private lemma entry_ne (g : ℤ → ℕ → R) (a b r s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    entry g a r b s = PFn g a r b s (ivt ((b : ℤ) - a))
      + (-1) ^ r * PFn g (-(a : ℤ)) r b s (ivt ((b : ℤ) + a))
      - (-1) ^ s * PFn g a r (-(b : ℤ)) s (-ivt ((b : ℤ) + a))
      - (-1) ^ (r + s) * PFn g (-(a : ℤ)) r (-(b : ℤ)) s (-ivt ((b : ℤ) - a)) := by
  have h1 : (a : ℤ) ≠ b := by exact_mod_cast hab
  have h2 : -(a : ℤ) ≠ b := by omega
  have h3 : (a : ℤ) ≠ -b := by omega
  have h4 : -(a : ℤ) ≠ -b := by omega
  unfold entry
  rw [PF_ne g h1, PF_ne g h2, PF_ne g h3, PF_ne g h4,
    show (b : ℤ) - -(a : ℤ) = b + a by ring, show -(b : ℤ) - a = -(b + a) by ring,
    show -(b : ℤ) - -(a : ℤ) = -(b - a) by ring, ivt_neg, ivt_neg]

private lemma entry_eq (g : ℤ → ℕ → R) (a r s : ℕ) (ha : 1 ≤ a) :
    entry g a r a s = g a (r + s) + (-1) ^ r * PFn g (-(a : ℤ)) r a s (ivt ((a : ℤ) + a))
      - (-1) ^ s * PFn g a r (-(a : ℤ)) s (-ivt ((a : ℤ) + a))
      - (-1) ^ (r + s) * g (-(a : ℤ)) (r + s) := by
  have h2 : -(a : ℤ) ≠ a := by omega
  have h3 : (a : ℤ) ≠ -a := by omega
  unfold entry
  rw [PF_self, PF_self, PF_ne g h2, PF_ne g h3, show (a : ℤ) - -(a : ℤ) = a + a by ring,
    show -(a : ℤ) - a = -(a + a) by ring, ivt_neg]

/-- `entry` of a function of the order alone. -/
private lemma entry_const_ring (c : ℕ → R) (a r b s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    entry (fun _ l => c l) a r b s = if a = b ∧ r ≠ s then 2 * c 3 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [entry_eq _ a r s ha]
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [PFn11, PFn12, PFn21, PFn22] <;> norm_num <;> ring
  · rw [entry_ne _ a b r s ha hb hab]
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [PFn11, PFn12, PFn21, PFn22] <;> simp [hab] <;> ring

/-! ### Multiplication by `U` of a function of the order alone -/

/-- `∑_{z ≠ v} (z-v)^{-n}`. -/
private noncomputable def Ssum (m n : ℕ) (v : ℤ) : R := ∑ z ∈ (poles m).erase v, ivt (z - v) ^ n

/-- The part of `U · (t+v)^{-l}` coming from the poles `z ≠ v`, for a function of the order. -/
private noncomputable def Wfun (m : ℕ) (c : ℕ → R) (v : ℤ) (l : ℕ) : R :=
  ∑ z ∈ (poles m).erase v, PF (fun _ j => c j) v l z 2

private lemma lam_eq (m : ℕ) (v : ℤ) : (lam m v : R) = Ssum m 2 v := rfl

private lemma mu_eq (m : ℕ) (v : ℤ) : (mu m v : R) = -2 * Ssum m 3 v := rfl

private lemma Ssum_neg (m n : ℕ) (v : ℤ) : (Ssum m n (-v) : R) = (-1) ^ n * Ssum m n v := by
  unfold Ssum
  rw [mul_sum]
  refine sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; rw [mem_erase, mem_poles] at hz ⊢; omega
  · intro z hz; rw [mem_erase, mem_poles] at hz ⊢; omega
  · intro z _; simp
  · intro z _; simp
  · intro z _
    rw [show -z - v = -(z - -v) by ring, ivt_neg, ← mul_pow]
    norm_num

private lemma W1 (m : ℕ) (c : ℕ → R) (v : ℤ) : Wfun m c v 1 = -c 2 * Ssum m 1 v := by
  simp only [Wfun, Ssum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [PF_ne _ (ne_of_mem_erase hz).symm, PFn12]; ring

private lemma W2 (m : ℕ) (c : ℕ → R) (v : ℤ) : Wfun m c v 2 = 2 * c 2 * Ssum m 2 v := by
  simp only [Wfun, Ssum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [PF_ne _ (ne_of_mem_erase hz).symm, PFn22]; ring

private lemma W3 (m : ℕ) (c : ℕ → R) (v : ℤ) :
    Wfun m c v 3 = -3 * c 2 * Ssum m 3 v + c 3 * Ssum m 2 v := by
  simp only [Wfun, Ssum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  simp only [PF_ne _ (ne_of_mem_erase hz).symm, PFn32]; ring

private lemma W4 (m : ℕ) (c : ℕ → R) (v : ℤ) :
    Wfun m c v 4 = 4 * c 2 * Ssum m 4 v - 2 * c 3 * Ssum m 3 v + c 4 * Ssum m 2 v := by
  simp only [Wfun, Ssum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  simp only [PF_ne _ (ne_of_mem_erase hz).symm, PFn42]; ring

private lemma entry_W (m : ℕ) (c : ℕ → R) (a r b s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    entry (Wfun m c) a r b s = (if a = b ∧ r ≠ s then 2 * c 3 * Ssum m 2 b else 0)
      + (if a = b ∧ r = 2 ∧ s = 2 then -4 * c 3 * Ssum m 3 b else 0) := by
  by_cases hab : a = b
  · subst hab
    rw [entry_eq _ a r s ha]
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [PFn11, PFn12, PFn21, PFn22, Nat.reduceAdd, W1, W2, W3, W4, Ssum_neg] <;>
      norm_num <;> ring
  · rw [entry_ne _ a b r s ha hb hab]
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [PFn11, PFn12, PFn21, PFn22, W1, W2, Ssum_neg] <;> simp [hab] <;> ring

private lemma Umul_const (m : ℕ) (c : ℕ → R) (v : ℤ) (hv : v ∈ poles m) (l : ℕ) :
    Umul m (fun _ j => c j) v l = c (l + 2) + Wfun m c v l := by
  unfold Umul Wfun
  rw [← add_sum_erase _ _ hv, PF_self]

/-- `ent` of a function of the order alone: Lemma 2.1 of the note in the form
`∑_k Γ_k c_k = J (2 c_5 - 30 α c_3)`. -/
private lemma ent_const (m : ℕ) (α : R) (c : ℕ → R) (a r b s : ℕ) (ha : 1 ≤ a ∧ a ≤ m)
    (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    ent m α (fun _ l => c l) a r b s = if a = b ∧ r ≠ s then 2 * c 5 - 30 * α * c 3 else 0 := by
  have hP := mem_poles_of ha hb
  have hU : entry (Umul m (fun _ l => c l)) a r b s
      = entry (fun _ l => c (l + 2)) a r b s + entry (Wfun m c) a r b s := by
    rw [← entry_add]
    exact entry_congr _ _ a r b s (Umul_const m c _ (hP _ (by simp)))
      (Umul_const m c _ (hP _ (by simp))) (Umul_const m c _ (hP _ (by simp)))
      (Umul_const m c _ (hP _ (by simp)))
  unfold ent
  rw [hU, entry_const_ring (fun l => c (l + 2)) a r b s ha.1 hb.1 hr hs,
    entry_W m c a r b s ha.1 hb.1 hr hs, entry_const_ring c a r b s ha.1 hb.1 hr hs,
    entry_const_ring c a r b 1 ha.1 hb.1 hr (Or.inl rfl), lam_eq, mu_eq]
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> by_cases hab : a = b <;>
    simp [hab] <;> ring


/-- `ent (dl u k)` vanishes unless `u ∈ poles m` and `1 ≤ k ≤ 6`. -/
private lemma ent_dl_zero (m : ℕ) (α : R) (a r b s : ℕ) (ha : 1 ≤ a ∧ a ≤ m)
    (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) (u : ℤ) (k : ℕ)
    (h : u ∉ poles m ∨ k = 0 ∨ 6 < k) : ent m α (dl u k) a r b s = 0 := by
  rw [ent_congr (g := fun _ _ => 0) ha hb hr hs, ent_zero]
  intro v hv l hl1 hl6
  have hn : ¬ (v = u ∧ l = k) := by
    rintro ⟨rfl, rfl⟩
    rcases h with h | h | h
    · exact h hv
    · omega
    · omega
  simp only [dl, hn, ↓reduceIte]

/-! ### The theorems over a commutative ring -/

/-- `ent` is the linear combination of the values `f u k`, `u ∈ poles m`, `1 ≤ k ≤ 6`, with the
coefficients `ent (dl u k)`. -/
theorem ent_expand (m : ℕ) (α : R) (f : ℤ → ℕ → R) (a r b s : ℕ)
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    ent m α f a r b s = ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, ent m α (dl u k) a r b s * f u k := by
  have h1 : ent m α f a r b s
      = ent m α (fun v l => ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, f u k * dl u k v l) a r b s := by
    apply ent_congr ha hb hr hs
    intro v hv l hl1 hl6
    have e1 : ∀ u ∈ poles m, u ≠ v → ∑ k ∈ Icc 1 6, f u k * (dl u k v l : R) = 0 :=
      fun u _ hu => sum_eq_zero fun k _ => by simp [dl, Ne.symm hu]
    have e2 : ∀ k ∈ Icc 1 6, k ≠ l → f v k * (dl v k v l : R) = 0 :=
      fun k _ hk => by simp [dl, Ne.symm hk]
    rw [sum_eq_single_of_mem v hv e1, sum_eq_single_of_mem l (mem_Icc.2 ⟨hl1, hl6⟩) e2]
    simp [dl]
  rw [h1, ent_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [ent_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [ent_mul, mul_comm]

/-- Parity: `c_{-u,k} = (-1)^{k+1} c_{u,k}`. -/
theorem ent_odd (m : ℕ) (α : R) (hu : ∀ n : ℕ, 0 < n → n ≤ 2 * m → IsUnit (n : R))
    (a r b s : ℕ) (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2)
    (hs : s = 1 ∨ s = 2) (u : ℤ) (k : ℕ) :
    ent m α (dl (-u) k) a r b s = (-1) ^ (k + 1) * ent m α (dl u k) a r b s := by
  have e : (dl (-u) k : ℤ → ℕ → R)
      = fun v l => (-1) ^ (k + 1) * ((-1) ^ (l + 1) * dl u k (-v) l) := by
    funext v l
    simp only [dl]
    by_cases h : v = -u ∧ l = k
    · obtain ⟨rfl, rfl⟩ := h
      simp only [neg_neg, and_self, ↓reduceIte, mul_one]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    · have h' : ¬ (-v = u ∧ l = k) := fun ⟨h1, h2⟩ => h ⟨by omega, h2⟩
      simp only [h, h', ↓reduceIte]; ring
  rw [e, ent_mul, ent_reflect]

/-- Lemma 2.1 of the note: the sums of the coefficients of a given order. -/
theorem ent_gam (m : ℕ) (α : R) (hu : ∀ n : ℕ, 0 < n → n ≤ 2 * m → IsUnit (n : R))
    (a r b s : ℕ) (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2)
    (hs : s = 1 ∨ s = 2) (k : ℕ) :
    ∑ u ∈ poles m, ent m α (dl u k) a r b s =
      if a = b ∧ r ≠ s then (if k = 3 then -30 * α else if k = 5 then 2 else 0) else 0 := by
  have h1 : ∑ u ∈ poles m, ent m α (dl u k) a r b s
      = ent m α (fun v l => ∑ u ∈ poles m, (dl u k : ℤ → ℕ → R) v l) a r b s :=
    (ent_sum (poles m) m α (fun u => dl u k) a r b s).symm
  have h2 : ent m α (fun v l => ∑ u ∈ poles m, (dl u k : ℤ → ℕ → R) v l) a r b s
      = ent m α (fun _ l => (if l = k then (1 : R) else 0)) a r b s := by
    apply ent_congr ha hb hr hs
    intro v hv l _ _
    simp only [dl]
    by_cases hlk : l = k
    · simp [hlk, hv]
    · simp [hlk]
  rw [h1, h2, ent_const m α _ a r b s ha hb hr hs]
  by_cases h3 : k = 3
  · subst h3; simp
  · by_cases h5 : k = 5
    · subst h5; simp
    · simp [h3, h5, Ne.symm h3, Ne.symm h5]

end Ring

/-- The partial fraction identity of orders `(k, 2)` in a field. -/
private lemma PF_inv2 {F : Type*} [Field F] (t : F) (x y : ℤ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 4)
    (hx : t + (x : F) ≠ 0) (hy : t + (y : F) ≠ 0) (hxy : x ≠ y → (y : F) - x ≠ 0) :
    PF (fun v j => (t + (v : F))⁻¹ ^ j) x k y 2 = (t + (x : F))⁻¹ ^ k * (t + (y : F))⁻¹ ^ 2 := by
  by_cases h : x = y
  · subst h; rw [PF_self, pow_add]
  · rw [PF_ne _ h]
    have hd := hxy h
    have hiv : (ivt (y - x) : F) = ((y : F) - x)⁻¹ := by simp [ivt, Ring.inverse_eq_inv']
    obtain ⟨k1, k2⟩ := hk
    interval_cases k <;> simp only [PFn12, PFn22, PFn32, PFn42, hiv] <;> field_simp <;> ring

private lemma Umul_field {F : Type*} [Field F] (m : ℕ) (t : F)
    (hpol : ∀ u ∈ poles m, t + (u : F) ≠ 0) (hchar : ∀ n : ℕ, 0 < n → n ≤ 2 * m → (n : F) ≠ 0)
    (u : ℤ) (hu : u ∈ poles m) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 4) :
    Umul m (fun v j => (t + (v : F))⁻¹ ^ j) u k = Uf m t * (t + (u : F))⁻¹ ^ k := by
  unfold Umul Uf
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [PF_inv2 t u z k hk (hpol u hu) (hpol z hz) ?_]
  · ring
  · intro hne
    have hu' := mem_poles.1 hu
    have hz' := mem_poles.1 hz
    have := intCast_ne_zero_of (2 * m) hchar (z - u) (by omega) (by push_cast; omega)
      (by push_cast; omega)
    push_cast at this; exact this

/-- The evaluation identity: with `(t+u)^{-k}` inserted, `ent` is `E_{a,r}(t) H_{b,s}(t)`. -/
theorem ent_eval {F : Type*} [Field F] (m : ℕ) (α t : F) (hpol : ∀ u ∈ poles m, t + (u : F) ≠ 0)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ 2 * m → (n : F) ≠ 0) (a r b s : ℕ)
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2) :
    ent m α (fun u k => (t + (u : F))⁻¹ ^ k) a r b s = Ef a r t * Hf m α b s t := by
  have hP := mem_poles_of ha hb
  have hZ := intCast_ne_zero_of (2 * m) hchar
  have hEO : ∀ s', (s' = 1 ∨ s' = 2) →
      entry (fun u k => (t + (u : F))⁻¹ ^ k) a r b s' = Ef a r t * Of b s' t := by
    intro s' hs'
    refine (EO_entry t a b r s' hr hs' ?_ ?_ ?_ ?_ ?_ ?_).symm
    · simpa using hpol a (hP a (by simp))
    · simpa [sub_eq_add_neg] using hpol (-(a : ℤ)) (hP _ (by simp))
    · simpa using hpol b (hP b (by simp))
    · simpa [sub_eq_add_neg] using hpol (-(b : ℤ)) (hP _ (by simp))
    · intro hab
      have := hZ ((b : ℤ) - a) (by omega) (by push_cast; omega) (by push_cast; omega)
      push_cast at this; exact this
    · have := hZ ((b : ℤ) + a) (by omega) (by push_cast; omega) (by push_cast; omega)
      push_cast at this; exact this
  have hU : entry (Umul m (fun u k => (t + (u : F))⁻¹ ^ k)) a r b s
      = Uf m t * entry (fun u k => (t + (u : F))⁻¹ ^ k) a r b s := by
    rw [← entry_mul]
    exact entry_congr_le (by omega) fun v hv k hk1 hk2 =>
      Umul_field m t hpol hchar v (hP v hv) k ⟨hk1, by omega⟩
  unfold ent Hf
  rw [hU, hEO s hs, hEO 1 (Or.inl rfl)]
  split_ifs <;> ring

/-! ### Bilinear versions -/

private lemma swap4 {ι κ μ ν M : Type*} [AddCommMonoid M] (U : Finset ι) (K : Finset κ)
    (I : Finset μ) (J : Finset ν) (G : ι → κ → μ → ν → M) :
    ∑ u ∈ U, ∑ k ∈ K, ∑ i ∈ I, ∑ j ∈ J, G u k i j
      = ∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ k ∈ K, G u k i j := by
  calc ∑ u ∈ U, ∑ k ∈ K, ∑ i ∈ I, ∑ j ∈ J, G u k i j
        = ∑ u ∈ U, ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, G u k i j :=
          sum_congr rfl fun u _ => sum_comm.trans (sum_congr rfl fun i _ => sum_comm)
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ k ∈ K, G u k i j :=
          sum_comm.trans (sum_congr rfl fun i _ => sum_comm)

private lemma hunit (m : ℕ) : ∀ n : ℕ, 0 < n → n ≤ 2 * m → IsUnit (n : ℚ) :=
  fun n hn _ => (Nat.cast_ne_zero.2 (by omega)).isUnit

private lemma cc_sum (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (w : ℤ → ℕ → ℚ) :
    ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, cc m α ξ η u k * w u k
      = ∑ i, ∑ j, ξ i * η j * ent m α w (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1) := by
  have key : ∀ i j : Idx m, ent m α w (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1)
      = ∑ u ∈ poles m, ∑ k ∈ Icc 1 6,
          ent m α (dl u k) (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1) * w u k :=
    fun i j => ent_expand m α w _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  simp only [key, mul_sum, cc, sum_mul]
  rw [swap4]
  simp only [mul_assoc]

private lemma cc_gam_aux (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (k : ℕ) :
    ∑ u ∈ poles m, cc m α ξ η u k =
      (if k = 3 then -30 * α else if k = 5 then 2 else 0) * bil (Jr m) ξ η := by
  calc ∑ u ∈ poles m, cc m α ξ η u k
        = ∑ i, ∑ j, ξ i * η j * ∑ u ∈ poles m,
            ent m α (dl u k) (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1) := by
          simp only [cc, mul_sum]
          exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm)
    _ = _ := by
          unfold bil Jr
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [ent_gam m α (hunit m) _ _ _ _ (by omega) (by omega) (by omega) (by omega) k]
          have e : ((i.1 : ℕ) + 1 = (j.1 : ℕ) + 1 ∧ (i.2 : ℕ) + 1 ≠ (j.2 : ℕ) + 1) ↔
              (i.1 = j.1 ∧ i.2 ≠ j.2) := by
            simp [Fin.ext_iff]
          by_cases hc : i.1 = j.1 ∧ i.2 ≠ j.2
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.2 hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]
            ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (e.1 h)),
              ite_eq_right_of_eq_false _ _ (eq_false hc)]
            ring

theorem bil_Mq (m : ℕ) (α β : ℚ) (ξ η : Idx m → ℚ) :
    bil (Mq m α β) ξ η = ∑ u ∈ poles m, ∑ k ∈ Icc 1 6,
        cc m α ξ η u k * (Ds (-(1 / 3 : ℚ)) u k - Ds (-(1 / 4 : ℚ)) u k)
      + 75 * β * ∑ u ∈ poles m, cc m α ξ η u 5 := by
  have h5 : ∑ u ∈ poles m, cc m α ξ η u 5 = 2 * bil (Jr m) ξ η := by
    rw [cc_gam_aux]; norm_num
  rw [h5, cc_sum]
  simp only [bil, Mq, Mz, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem cc_eval (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (t : ℚ) (hpol : ∀ u ∈ poles m, t + (u : ℚ) ≠ 0) :
    ∑ u ∈ poles m, ∑ k ∈ Icc 1 6, cc m α ξ η u k * (t + (u : ℚ))⁻¹ ^ k = fE m ξ t * gH m α η t := by
  rw [cc_sum, fE, gH, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ent_eval m α t hpol (fun n hn _ => Nat.cast_ne_zero.2 (by omega)) _ _ _ _
    (by omega) (by omega) (by omega) (by omega)]
  ring

theorem cc_odd (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (u : ℤ) (k : ℕ) :
    cc m α ξ η (-u) k = (-1) ^ (k + 1) * cc m α ξ η u k := by
  simp only [cc, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ent_odd m α (hunit m) _ _ _ _ (by omega) (by omega) (by omega) (by omega) u k]
  ring

theorem cc_gam (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (k : ℕ) :
    ∑ u ∈ poles m, cc m α ξ η u k =
      (if k = 3 then -30 * α else if k = 5 then 2 else 0) * bil (Jr m) ξ η :=
  cc_gam_aux m α ξ η k

/-- `ent (dl u k)` vanishes unless `u ∈ poles m` and `1 ≤ k ≤ 6`. -/
theorem cc_zero (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (u : ℤ) (k : ℕ)
    (h : u ∉ poles m ∨ k = 0 ∨ 6 < k) : cc m α ξ η u k = 0 := by
  unfold cc
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [ent_dl_zero m α _ _ _ _ (by omega) (by omega) (by omega) (by omega) u k h, mul_zero]

end LinIndep
