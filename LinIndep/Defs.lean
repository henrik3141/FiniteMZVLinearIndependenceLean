/-
Definitions for the formal proof that `1`, `Z_A(3)` and `Z_A(5)` are linearly independent over `ℚ`.

Notation of the note *Linear independence of 1, Z_A(3) and Z_A(5)*:
* `poles m` are the `2m` integers `u` with `1 ≤ |u| ≤ m`; `(t+u)^{-k}` is encoded by `f u k`,
* `ent m α f a r b s` is the partial fraction expansion of `E_{a,r} H_{b,s}` with
  `H_{b,1} = (U - λ_b - 15α) O_{b,1}`, `H_{b,2} = (U - λ_b - 15α) O_{b,2} - μ_b O_{b,1}`,
  `U(t) = ∑_{u ∈ poles} (t+u)^{-2}`,
* `Mq m α β` is the rational matrix `M_m` with entries `T_R(-1/3) - T_R(-1/4) + 150 β J`.
Inverses are `Ring.inverse`, so that the matrix is defined over every commutative ring.
-/
import NonWolstenholme.Reduction

open Finset

namespace LinIndep

open NonWolstenholme

/-- The `2m` poles `u` with `1 ≤ |u| ≤ m`. -/
def poles (m : ℕ) : Finset ℤ := (Icc (-(m : ℤ)) m).erase 0

section Gen
variable {R : Type*} [CommRing R]

/-- Multiplication by `U(t) = ∑_{z ∈ poles} (t+z)^{-2}` on partial fractions. -/
noncomputable def Umul (m : ℕ) (f : ℤ → ℕ → R) : ℤ → ℕ → R :=
  fun u k => ∑ z ∈ poles m, PF f u k z 2

/-- `λ_b = ∑_{z ≠ b} (z-b)^{-2}`. -/
noncomputable def lam (m : ℕ) (b : ℤ) : R :=
  ∑ z ∈ (poles m).erase b, Ring.inverse ((z - b : ℤ) : R) ^ 2

/-- `μ_b = -2 ∑_{z ≠ b} (z-b)^{-3}`. -/
noncomputable def mu (m : ℕ) (b : ℤ) : R :=
  -2 * ∑ z ∈ (poles m).erase b, Ring.inverse ((z - b : ℤ) : R) ^ 3

/-- Partial fractions of `E_{a,r} H_{b,s}`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def ent (m : ℕ) (α : R) (f : ℤ → ℕ → R) (a r b s : ℕ) : R :=
  entry (Umul m f) a r b s - (lam m (b : ℤ) + 15 * α) * entry f a r b s
    - (if s = 2 then mu m (b : ℤ) * entry f a r b 1 else 0)

/-- The matrix `J`. -/
def Jr (m : ℕ) : Matrix (Idx m) (Idx m) R := fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0

/-- The matrix `M_m` with endpoints `z3`, `z4`. -/
noncomputable def Mz (m : ℕ) (α β z3 z4 : R) : Matrix (Idx m) (Idx m) R := fun i j =>
  ent m α (fun u k => Ds z3 u k - Ds z4 u k) (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1)
    + 150 * β * Jr m i j

/-- The functional picking the coefficient of `(t+u)^{-k}`. -/
def dl (u : ℤ) (k : ℕ) : ℤ → ℕ → R := fun v l => if v = u ∧ l = k then 1 else 0

end Gen

/-- The rational matrix `M_m` of the note. -/
noncomputable def Mq (m : ℕ) (α β : ℚ) : Matrix (Idx m) (Idx m) ℚ :=
  Mz m α β (-(1 / 3 : ℚ)) (-(1 / 4 : ℚ))

section Field
variable {F : Type*} [Field F]

/-- `U(t)`. -/
def Uf (m : ℕ) (t : F) : F := ∑ z ∈ poles m, (t + z)⁻¹ ^ 2

/-- `H_{b,s}(t)`. -/
noncomputable def Hf (m : ℕ) (α : F) (b s : ℕ) (t : F) : F :=
  (Uf m t - lam m (b : ℤ) - 15 * α) * Of b s t - (if s = 2 then mu m (b : ℤ) * Of b 1 t else 0)

/-- The derivative of `E_{a,r}`. -/
def dEf (a r : ℕ) (t : F) : F :=
  -(r : F) * (t + a)⁻¹ ^ (r + 1) - (r : F) * (-1) ^ r * (t - a)⁻¹ ^ (r + 1)

/-- The derivative of `O_{a,r}`. -/
def dOf (a r : ℕ) (t : F) : F :=
  -(r : F) * (t + a)⁻¹ ^ (r + 1) + (r : F) * (-1) ^ r * (t - a)⁻¹ ^ (r + 1)

end Field

/-- The hypothesis to be refuted: `B_{p-5} ≡ α B_{p-3} + β (mod p)`. -/
def Rel (α β : ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  ((bernoulli (p - 5) : ℚ) : ZMod p) = (α : ZMod p) * ((bernoulli (p - 3) : ℚ) : ZMod p) + (β : ZMod p)

/-! ### Bilinear forms -/

/-- `ξ^T A η`. -/
def bil {m : ℕ} (A : Matrix (Idx m) (Idx m) ℚ) (ξ η : Idx m → ℚ) : ℚ := ∑ i, ∑ j, ξ i * A i j * η j

/-- The coefficient of `(t+u)^{-k}` in `f_ξ g*_η`. -/
noncomputable def cc (m : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) (u : ℤ) (k : ℕ) : ℚ :=
  ∑ i, ∑ j, ξ i * η j * ent m α (dl u k) (i.1 + 1) (i.2 + 1) (j.1 + 1) (j.2 + 1)

/-- `f_ξ(t) = ∑ ξ_{a,r} E_{a,r}(t)`. -/
def fE (m : ℕ) (ξ : Idx m → ℚ) (t : ℚ) : ℚ := ∑ i, ξ i * Ef (i.1 + 1) (i.2 + 1) t

/-- `g*_η(t) = ∑ η_{b,s} H_{b,s}(t)`. -/
noncomputable def gH (m : ℕ) (α : ℚ) (η : Idx m → ℚ) (t : ℚ) : ℚ :=
  ∑ j, η j * Hf m α (j.1 + 1) (j.2 + 1) t

/-! ### Collisions modulo a prime `p` with `m < p` -/

/-- The representatives `p - m ≤ a < p/2` of the colliding pairs `{a, p-a}`. -/
def pairs (m p : ℕ) : Finset ℕ := (Icc 1 m).filter (fun a => p ≤ m + a ∧ 2 * a < p)

/-- The number `c` of colliding positions `p - m ≤ a ≤ m`. -/
def collCard (m p : ℕ) : ℕ := ((Icc 1 m).filter (fun a => p ≤ m + a)).card

/-- `ξ_{a,r}` for `a : ℕ`, extended by zero; `r = 0, 1` stand for the orders `1, 2`. -/
def xiAt (m : ℕ) (ξ : Idx m → ℚ) (a : ℕ) (r : Fin 2) : ℚ :=
  if h : 1 ≤ a ∧ a ≤ m then ξ (⟨a - 1, by omega⟩, r) else 0

/-- `f_0`: the non-colliding part of `f_ξ`. -/
noncomputable def f0 (m p : ℕ) (ξ : Idx m → ℚ) (t : ℚ) : ℚ :=
  ∑ i, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else ξ i * Ef ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) t

/-- `f_0'`. -/
noncomputable def df0 (m p : ℕ) (ξ : Idx m → ℚ) (t : ℚ) : ℚ :=
  ∑ i, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else ξ i * dEf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) t

/-- `g_0`: the non-colliding part of `g_η`. -/
noncomputable def g0 (m p : ℕ) (η : Idx m → ℚ) (t : ℚ) : ℚ :=
  ∑ i, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else η i * Of ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) t

/-- `g_0'`. -/
noncomputable def dg0 (m p : ℕ) (η : Idx m → ℚ) (t : ℚ) : ℚ :=
  ∑ i, if p ≤ m + ((i.1 : ℕ) + 1) then 0 else η i * dOf ((i.1 : ℕ) + 1) ((i.2 : ℕ) + 1) t

/-- Condition (i): `ξ` is `p`-integral and `ξ_{a,r} ∈ p^{r+1} ℤ_(p)` at colliding `a`. -/
def InLamI (m p : ℕ) [Fact p.Prime] (ξ : Idx m → ℚ) : Prop :=
  (∀ i, ξ i ∈ Zp p) ∧ ∀ i, p ≤ m + ((i.1 : ℕ) + 1) → ξ i / (p : ℚ) ^ ((i.2 : ℕ) + 2) ∈ Zp p

/-- The lattice `Λ` of rows: (i) and (ii) `f_0(a) ∈ p ℤ_(p)` for `a ∈ pairs`. -/
def InLam (m p : ℕ) [Fact p.Prime] (ξ : Idx m → ℚ) : Prop :=
  InLamI m p ξ ∧ ∀ a ∈ pairs m p, f0 m p ξ a / p ∈ Zp p

/-- The lattice `Λ'` of columns. -/
def InLamO (m p : ℕ) [Fact p.Prime] (η : Idx m → ℚ) : Prop :=
  InLamI m p η ∧ ∀ a ∈ pairs m p, g0 m p η a / p ∈ Zp p

/-- The coordinates of the reduction of `f/p` at the pair `a` in the basis
`w^{-1}, w^{-2}, (w+1)^{-1}, (w+1)^{-2}, 1, w`. -/
noncomputable def xv (m p : ℕ) (ξ : Idx m → ℚ) (a : ℕ) : Fin 6 → ℚ :=
  ![-(xiAt m ξ a 0) / (p : ℚ) ^ 2, xiAt m ξ a 1 / (p : ℚ) ^ 3, xiAt m ξ (p - a) 0 / (p : ℚ) ^ 2,
    xiAt m ξ (p - a) 1 / (p : ℚ) ^ 3, f0 m p ξ a / p, df0 m p ξ a]

/-- The coordinates of the reduction of `g/p` at the pair `a`; the reduction of `p g*` has the
same coordinates in the basis `H_1, …, H_6` of the note. -/
noncomputable def yv (m p : ℕ) (η : Idx m → ℚ) (a : ℕ) : Fin 6 → ℚ :=
  ![xiAt m η a 0 / (p : ℚ) ^ 2, -(xiAt m η a 1) / (p : ℚ) ^ 3, xiAt m η (p - a) 0 / (p : ℚ) ^ 2,
    xiAt m η (p - a) 1 / (p : ℚ) ^ 3, g0 m p η a / p, dg0 m p η a]

/-! ### The local tables

`F_1, …, F_6 = w^{-1}, w^{-2}, (w+1)^{-1}, (w+1)^{-2}, 1, w` and, with `Ū = w^{-2} + (w+1)^{-2}`,
`H_1, …, H_6 = (Ū-1)/w, (Ū-1)/w² + 2/w, (Ū-1)/(w+1), (Ū-1)/(w+1)² - 2/(w+1), Ū, wŪ`. -/

/-- `kap0 k i j` is the coefficient of `w^{-(k+1)}` in `F_i H_j` at `w = 0`. -/
def kap0 : Fin 6 → Matrix (Fin 6) (Fin 6) ℚ :=
  ![!![(-2 : ℚ), 3, 1, 1, 1, 0; 3, (-4 : ℚ), (-3 : ℚ), (-4 : ℚ), (-2 : ℚ), 1; 1, (-1 : ℚ), (-2 : ℚ), (-3 : ℚ), (-1 : ℚ), 1; 3, (-4 : ℚ), (-3 : ℚ), (-4 : ℚ), (-2 : ℚ), 1; 0, 0, (-1 : ℚ), (-2 : ℚ), 0, 1; 0, 0, 1, 1, 1, 0],
    !![0, 0, (-1 : ℚ), (-2 : ℚ), 0, 1; (-2 : ℚ), 3, 1, 1, 1, 0; (-1 : ℚ), 1, 1, 1, 1, 0; (-2 : ℚ), 3, 1, 1, 1, 0; 0, 0, 1, 1, 1, 0; 1, 0, 0, 0, 0, 0],
    !![0, 0, 1, 1, 1, 0; 0, 0, (-1 : ℚ), (-2 : ℚ), 0, 1; 1, (-1 : ℚ), 0, 0, 0, 0; 1, (-2 : ℚ), 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0],
    !![1, 0, 0, 0, 0, 0; 0, 0, 1, 1, 1, 0; 0, 1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]]

/-- `kap1 k i j` is the coefficient of `(w+1)^{-(k+1)}` in `F_i H_j` at `w = -1`. -/
def kap1 : Fin 6 → Matrix (Fin 6) (Fin 6) ℚ :=
  ![!![2, (-3 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), 0; (-3 : ℚ), 4, 3, 4, 2, (-1 : ℚ); (-1 : ℚ), 1, 2, 3, 1, (-1 : ℚ); (-3 : ℚ), 4, 3, 4, 2, (-1 : ℚ); (-1 : ℚ), 2, 0, 0, 0, 1; 0, (-1 : ℚ), 0, 0, 1, (-2 : ℚ)],
    !![1, (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), (-1 : ℚ), 1; (-1 : ℚ), 1, 2, 3, 1, (-1 : ℚ); (-1 : ℚ), 2, 0, 0, 0, 1; (-1 : ℚ), 1, 2, 3, 1, (-1 : ℚ); (-1 : ℚ), 1, 0, 0, 1, (-1 : ℚ); 1, (-1 : ℚ), 1, 0, (-1 : ℚ), 1],
    !![0, 0, (-1 : ℚ), (-1 : ℚ), 0, 0; 0, 0, 1, 2, 0, 0; (-1 : ℚ), 1, 0, 0, 1, (-1 : ℚ); (-1 : ℚ), 2, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0; 0, 0, (-1 : ℚ), 1, 0, 0],
    !![0, 0, 0, (-1 : ℚ), 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; (-1 : ℚ), 1, 0, 0, 1, (-1 : ℚ); 0, 0, 0, 1, 0, 0; 0, 0, 0, (-1 : ℚ), 0, 0],
    !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]]

/-- `val1 i j = (F_i H_j)(1)`. -/
def val1 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![(1/4 : ℚ), (9/4 : ℚ), (1/8 : ℚ), (-15/16 : ℚ), (5/4 : ℚ), (5/4 : ℚ); (1/4 : ℚ), (9/4 : ℚ), (1/8 : ℚ), (-15/16 : ℚ), (5/4 : ℚ), (5/4 : ℚ); (1/8 : ℚ), (9/8 : ℚ), (1/16 : ℚ), (-15/32 : ℚ), (5/8 : ℚ), (5/8 : ℚ); (1/16 : ℚ), (9/16 : ℚ), (1/32 : ℚ), (-15/64 : ℚ), (5/16 : ℚ), (5/16 : ℚ); (1/4 : ℚ), (9/4 : ℚ), (1/8 : ℚ), (-15/16 : ℚ), (5/4 : ℚ), (5/4 : ℚ); (1/4 : ℚ), (9/4 : ℚ), (1/8 : ℚ), (-15/16 : ℚ), (5/4 : ℚ), (5/4 : ℚ)]

/-- The bilinear form `Φ` of the note, for `ε_3 = e3` and `ε_4 = e4`. -/
noncomputable def Phi (e3 e4 : Bool) : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  (∑ k : Fin 6, (kap1 k i j * ((3 : ℚ) ^ ((k : ℕ) + 1) + (if e3 then 0 else 1) * (3 / 2 : ℚ) ^ ((k : ℕ) + 1))
      - (if e3 then 1 else 0) * kap0 k i j * (-3 : ℚ) ^ ((k : ℕ) + 1)))
  - (∑ k : Fin 6, (kap1 k i j * ((4 : ℚ) ^ ((k : ℕ) + 1) + (if e4 then 0 else 1) * (4 / 3 : ℚ) ^ ((k : ℕ) + 1))
      - (if e4 then 1 else 0) * kap0 k i j * (-4 : ℚ) ^ ((k : ℕ) + 1)))
  + ((if e4 then 1 else 0) - (if e3 then 1 else 0)) *
      (val1 i j - ∑ k : Fin 6, (kap0 k i j + kap1 k i j / (2 : ℚ) ^ ((k : ℕ) + 1)))

/-! ### Samples and the valuation bound -/

/-- `S_d`: the non-colliding `h_d < a ≤ m`. -/
def Sset (m p d : ℕ) : Finset ℕ := (Icc 1 m).filter (fun a => p / d < a ∧ m + a < p)

/-- The integers `m < n` with `h_4 < n ≤ h_3`. -/
def Nset (m p : ℕ) : Finset ℕ := (Ioc (p / 4) (p / 3)).filter (fun n => m < n)

/-- The sample terms in the congruence for `M_m(f,g)`. -/
noncomputable def sampleSum (m p : ℕ) (α : ℚ) (ξ η : Idx m → ℚ) : ℚ :=
  (∑ a ∈ Sset m p 4, fE m ξ ((a : ℚ) - (p : ℚ) / 4) * gH m α η ((a : ℚ) - (p : ℚ) / 4))
  - (∑ a ∈ Sset m p 3, fE m ξ ((a : ℚ) - (p : ℚ) / 3) * gH m α η ((a : ℚ) - (p : ℚ) / 3))
  + ∑ n ∈ Nset m p, fE m ξ n * gH m α η n

/-- The collision terms in the congruence for `M_m(f,g)`. -/
noncomputable def pairSum (m p : ℕ) (ξ η : Idx m → ℚ) : ℚ :=
  ∑ a ∈ pairs m p, ∑ i, ∑ j,
    xv m p ξ a i * yv m p η a j * Phi (decide (p / 3 < a)) (decide (p / 4 < a)) i j

/-- The lower bound of the note for the valuation of a minor of size `n` at a prime `p > m`. -/
def L3 (m p n : ℕ) : ℤ :=
  -(11 * collCard m p : ℤ) - 6 * (Sset m p 4).card - 4 * (Sset m p 3).card
    + max 0 ((n : ℤ) - 2 * collCard m p - (Sset m p 4).card - (Sset m p 3).card - (Nset m p).card)

end LinIndep
