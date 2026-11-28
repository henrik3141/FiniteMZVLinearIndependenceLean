/-
Definitions for the first assertion of the Main Theorem of H. Bachmann, *There are infinitely many non-Wolstenholme and non-Wieferich primes*:
infinitely many primes `p` do not divide the numerator of `B_{p-3}`. The formal proof uses the
interval `2m < n ≤ ⌊p/6⌋` instead of `⌊p/4⌋ < n ≤ ⌊p/3⌋` (see README.md).

Notation of the paper:
* `Hs k N = H_N^{(k)} = ∑_{n=1}^N n^{-k}`,
* `Ds z x k = D_{x,k}(z)`,
* `PF`, `entry`: the partial fraction expansion of `E_{a,r} O_{b,s}` applied to a function
  `f x k` of the pole position `x` and the order `k`,
* `K m z`: the `2m × 2m` matrix with entries `T_R(z)`. The rational matrix of the paper is
  `K m (-6⁻¹ : ℚ)`.
Inverses are `Ring.inverse`, so that everything is defined over any commutative ring.
-/
import Mathlib

open Finset

namespace NonWolstenholme

section Gen
variable {R : Type*} [CommRing R]

/-- `H_N^{(k)}`. -/
noncomputable def Hs (k N : ℕ) : R := ∑ n ∈ Icc 1 N, Ring.inverse (n : R) ^ k

/-- `D_{x,k}(z)`: `∑_{j=1}^x (z+j)^{-k}` for `x ≥ 0` and `-∑_{j=0}^{-x-1} (z-j)^{-k}` for `x < 0`. -/
noncomputable def Ds (z : R) (x : ℤ) (k : ℕ) : R :=
  if 0 ≤ x then ∑ j ∈ Icc 1 x.toNat, Ring.inverse (z + j) ^ k
  else -∑ j ∈ range (-x).toNat, Ring.inverse (z - j) ^ k

/-- Coefficient of `(t+x)^{-k}` in `(t+x)^{-r} (t+y)^{-s}` for `d = y - x ≠ 0`. -/
noncomputable def coef (r s k : ℕ) (d : ℤ) : R :=
  (-1) ^ (r - k) * ((r + s - k - 1).choose (s - 1) : R) * Ring.inverse (d : R) ^ (r + s - k)

/-- Partial fractions of `(t+x)^{-r} (t+y)^{-s}`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def PF (f : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) : R :=
  if x = y then f x (r + s) else
    (∑ k ∈ Icc 1 r, coef r s k (y - x) * f x k) + ∑ k ∈ Icc 1 s, coef s r k (x - y) * f y k

/-- Partial fractions of `E_{a,r}(t) O_{b,s}(t)`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def entry (f : ℤ → ℕ → R) (a r b s : ℕ) : R :=
  PF f a r b s + (-1) ^ r * PF f (-a) r b s - (-1) ^ s * PF f a r (-b) s
    - (-1) ^ (r + s) * PF f (-a) r (-b) s

/-- Rows and columns: `(a-1, r-1)` with `1 ≤ a ≤ m`, `r ∈ {1,2}`. -/
abbrev Idx (m : ℕ) := Fin m × Fin 2

/-- The function `x, k ↦ D_{x,k}(z) - H_{2m+x}^{(k)}`. -/
noncomputable def Tf (m : ℕ) (z : R) : ℤ → ℕ → R := fun x k => Ds z x k - Hs k (2 * m + x).toNat

/-- The matrix `K_m` with entries `T_R(z)`. -/
noncomputable def K (m : ℕ) (z : R) : Matrix (Idx m) (Idx m) R :=
  fun i j => entry (Tf m z) (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1)

end Gen

/-- The rational matrix of the paper. -/
noncomputable abbrev Kq (m : ℕ) : Matrix (Idx m) (Idx m) ℚ := K m (-(6 : ℚ)⁻¹)

section Field
variable {F : Type*} [Field F]

/-- `E_{a,r}(t)`. -/
def Ef (a r : ℕ) (t : F) : F := (t + a)⁻¹ ^ r + (-1) ^ r * (t - a)⁻¹ ^ r
/-- `O_{a,r}(t)`. -/
def Of (a r : ℕ) (t : F) : F := (t + a)⁻¹ ^ r - (-1) ^ r * (t - a)⁻¹ ^ r

/-- The integers of the oriented interval between `2m` and `h`. -/
def nodes (m h : ℕ) : Finset ℕ := if 2 * m ≤ h then Ioc (2 * m) h else Ioc h (2 * m)

/-- The orientation sign. -/
def sgn (m h : ℕ) : F := if 2 * m ≤ h then 1 else -1

/-- The signed sum of the rank-one matrices `E(n) O(n)^T` over the oriented interval. -/
def Gram (m h : ℕ) : Matrix (Idx m) (Idx m) F := fun i j =>
  sgn m h * ∑ n ∈ nodes m h, Ef (i.1 + 1) (i.2 + 1) (n : F) * Of (j.1 + 1) (j.2 + 1) (n : F)

/-- The matrix `J` (entry `1` for `a = b`, `r + s = 3`). -/
def Jm (m : ℕ) : Matrix (Idx m) (Idx m) F := fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0

end Field

/-- The hypothesis to be refuted: `p` is a Wolstenholme prime. -/
def IsW (p : ℕ) : Prop := (p : ℤ) ∣ (bernoulli (p - 3)).num

end NonWolstenholme
