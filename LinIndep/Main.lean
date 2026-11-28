/-
Main Theorem of the note *Linear independence of 1, Z_A(3) and Z_A(5)*: for all rational numbers
`a₀, a₃, a₅`, not all zero, there are infinitely many primes `p` such that
`a₀ + a₃ B_{p-3}/3 + a₅ B_{p-5}/5` is a `p`-adic unit, i.e. is `p`-integral and nonzero modulo `p`.
-/
import LinIndep.Prop34
import LinIndep.SmallPrimes
import LinIndep.Archimedean
import LinIndep.Seed
import LinIndep.Asymptotics
import LinIndep.WeightThree
import LinIndep.Glue

open Finset

namespace LinIndep

open NonWolstenholme

namespace MainAux

/-- The archimedean bound `2m log(K m⁴)` is eventually smaller than `m²/24`. -/
theorem arch_lt (K : ℝ) (hK : 0 < K) : ∀ᶠ m : ℕ in Filter.atTop,
    2 * (m : ℝ) * Real.log (K * (m : ℝ) ^ 4) < (1 / 24 : ℝ) * (m : ℝ) ^ 2 := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (1 / 1000 : ℝ) * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 1000),
      Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith)] at hx
    exact hx
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1000 * |Real.log K| + 1 < x :=
    Filter.eventually_gt_atTop _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_natCast_atTop_atTop.eventually h2] with m hm hm2
  have hm0 : (0 : ℝ) < m := by linarith [abs_nonneg (Real.log K)]
  rw [Real.log_mul hK.ne' (by positivity), Real.log_pow]
  have h3 : Real.log K + 4 * Real.log m < (m : ℝ) / 200 := by
    linarith [le_abs_self (Real.log K)]
  have h4 : 2 * (m : ℝ) * (Real.log K + 4 * Real.log m) < 2 * (m : ℝ) * ((m : ℝ) / 200) :=
    mul_lt_mul_of_pos_left h3 (by positivity)
  push_cast
  nlinarith

/-- An element of `ℤ_(p)` written as a pair. -/
theorem red_mk (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ∈ Zp p) :
    red p ⟨x, hx⟩ = ((x : ℚ) : ZMod p) := rfl

theorem coe_ofNat_Zp (p : ℕ) [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    (((no_index (OfNat.ofNat n)) : Zp p) : ℚ) = OfNat.ofNat n :=
  map_ofNat (Zp p).subtype n

theorem mem_Zp_of_den_lt (p : ℕ) [Fact p.Prime] (x : ℚ) (h : x.den < p) : x ∈ Zp p := by
  rw [mem_Zp]
  intro hd
  have := Nat.le_of_dvd x.den_pos hd
  omega

theorem natCast_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (h : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

/-- A nonzero `p`-integral rational with numerator smaller than `p` is nonzero modulo `p`. -/
theorem cast_ne_zero (p : ℕ) [Fact p.Prime] (x : ℚ) (hx0 : x ≠ 0) (hx : x.den < p)
    (hn : x.num.natAbs < p) : ((x : ℚ) : ZMod p) ≠ 0 := by
  rw [Ne, LinIndep.cast_eq_zero_iff p x (mem_Zp_of_den_lt p x hx)]
  intro hd
  have h1 : p ∣ x.num.natAbs := Int.natCast_dvd.1 hd
  have h2 : 0 < x.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx0)
  have := Nat.le_of_dvd h2 h1
  omega

/-- The combination `a₀ + a₃ b₃/3 + a₅ b₅/5` is `p`-integral, and its reduction times `15`. -/
theorem comb_cast (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) {a₀ a₃ a₅ b₃ b₅ : ℚ} (h0 : a₀ ∈ Zp p)
    (h3 : a₃ ∈ Zp p) (h5 : a₅ ∈ Zp p) (hb3 : b₃ ∈ Zp p) (hb5 : b₅ ∈ Zp p) :
    a₀ + a₃ * b₃ / 3 + a₅ * b₅ / 5 ∈ Zp p ∧
      15 * ((a₀ + a₃ * b₃ / 3 + a₅ * b₅ / 5 : ℚ) : ZMod p)
        = 15 * (a₀ : ZMod p) + 5 * (a₃ : ZMod p) * (b₃ : ZMod p)
          + 3 * (a₅ : ZMod p) * (b₅ : ZMod p) := by
  have hi3 : (1 / 3 : ℚ) ∈ Zp p := mem_Zp_of_den_lt p _ (by
    have : (1 / 3 : ℚ).den = 3 := by norm_num
    omega)
  have hi5 : (1 / 5 : ℚ) ∈ Zp p := mem_Zp_of_den_lt p _ (by
    have : (1 / 5 : ℚ).den = 5 := by norm_num
    omega)
  set y : Zp p := ⟨a₀, h0⟩ + ⟨a₃, h3⟩ * ⟨b₃, hb3⟩ * ⟨1 / 3, hi3⟩
    + ⟨a₅, h5⟩ * ⟨b₅, hb5⟩ * ⟨1 / 5, hi5⟩ with hy
  have hyv : (y : ℚ) = a₀ + a₃ * b₃ / 3 + a₅ * b₅ / 5 := by
    rw [hy]
    push_cast
    ring
  refine ⟨hyv ▸ y.2, ?_⟩
  have hyz : (15 : Zp p) * y = 15 * ⟨a₀, h0⟩ + 5 * ⟨a₃, h3⟩ * ⟨b₃, hb3⟩
      + 3 * ⟨a₅, h5⟩ * ⟨b₅, hb5⟩ := by
    apply Subtype.ext
    push_cast [coe_ofNat_Zp]
    rw [hyv]
    ring
  have := congrArg (red p) hyz
  simp only [map_add, map_mul, map_ofNat, red_mk] at this
  have hyr : red p y = ((a₀ + a₃ * b₃ / 3 + a₅ * b₅ / 5 : ℚ) : ZMod p) := by
    rw [← red_mk p _ (hyv ▸ y.2)]
    congr 1
    exact Subtype.ext hyv
  rw [← hyr]
  exact this

end MainAux

open MainAux

/-- The relation `B_{p-5} ≡ α B_{p-3} + β (mod p)` does not hold at all large primes. -/
theorem no_relation (α β : ℚ) (P0 : ℕ) (h : ∀ p : ℕ, ∀ _ : Fact p.Prime, P0 < p → Rel α β p) :
    False := by
  set N0 := (15 * α).den * (150 * β).den with hN0def
  have hN0 : 0 < N0 := Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have hα15 : ∃ z : ℤ, 15 * α * N0 = z := ⟨(15 * α).num * (150 * β).den, by
    rw [hN0def]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]⟩
  have hβ150 : ∃ z : ℤ, 150 * β * N0 = z := ⟨(150 * β).num * (15 * α).den, by
    rw [hN0def]
    push_cast
    rw [mul_comm (((15 * α).den : ℕ) : ℚ), ← mul_assoc, Rat.mul_den_eq_num]⟩
  obtain ⟨K, hK1, hK⟩ := minor_abs α β
  have hK0 : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((asymp_main N0 hN0).and (arch_lt K hK0))
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 24) (a := 1) isUnit_one
      (24 * (M + P0 + α.den + β.den + 8))
  have hq24 : q % 24 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' q 1 24).1 (by simpa using hqmod)
    simpa using this
  set m := q / 24 with hmdef
  have hq : q = 24 * m + 1 := by omega
  have hmM : M ≤ m := by omega
  obtain ⟨hasy, harch⟩ := hM m hmM
  have : Fact q.Prime := ⟨hqp⟩
  have hZα : ∀ p, [Fact p.Prime] → m < p → α ∈ Zp p := fun p _ hp =>
    mem_Zp_of_den_lt p α (by omega)
  have hZβ : ∀ p, [Fact p.Prime] → m < p → β ∈ Zp p := fun p _ hp =>
    mem_Zp_of_den_lt p β (by omega)
  obtain ⟨n, I, J, hn, hI, hJ, hΔ⟩ :=
    seed_minor m (by omega) q hq α β (hZα q (by omega)) (hZβ q (by omega)) (h q _ (by omega))
  set Δ := ((Mq m α β).submatrix I J).det with hΔdef
  set T := (Iic (24 * m)).filter Nat.Prime with hT
  have key : ∑ p ∈ T, (lowBd m p N0 : ℝ) * Real.log p ≤ Real.log |(Δ : ℝ)| := by
    refine LinIndep.log_ge Δ hΔ T (fun p hp => (mem_filter.1 hp).2) (fun p => lowBd m p N0)
      ?_ ?_
    · intro p hp _
      have hpp := (mem_filter.1 hp).2
      unfold lowBd
      split_ifs with hpm
      · rw [neg_neg, zpow_natCast]
        exact minor_small m p (by omega) α β N0 hN0 hα15 hβ150 I J hI hJ
      · have h1 := minor_val m p (by omega) (by omega) α β (hZα p (by omega)) (hZβ p (by omega))
          (h p _ (by omega)) I J hI hJ
        refine h1.trans (zpow_le_zpow_right₀ (by exact_mod_cast hpp.one_lt.le) ?_)
        have := LinIndep.L3_mono m p (2 * m - 6) n (by omega)
        omega
    · intro p hpp hpT _
      have hpm : 24 * m < p := by
        by_contra hc
        exact hpT (mem_filter.2 ⟨mem_Iic.2 (by omega), hpp⟩)
      have h1 := minor_val m p (by omega) (by omega) α β (hZα p (by omega)) (hZβ p (by omega))
        (h p _ (by omega)) I J hI hJ
      refine h1.trans (zpow_le_one_of_nonpos₀ (by exact_mod_cast hpp.one_lt.le) ?_)
      have := LinIndep.L3_nonneg m p n (by omega)
      omega
  have hup : Real.log |(Δ : ℝ)| ≤ 2 * (m : ℝ) * Real.log ((K : ℝ) * (m : ℝ) ^ 4) := by
    have hab := hK m (by omega) n I J hI
    have hab' : |(Δ : ℝ)| ≤ ((K : ℝ) * (m : ℝ) ^ 4) ^ (2 * m) := by
      have : ((|Δ| : ℚ) : ℝ) ≤ (((K * (m : ℚ) ^ 4) ^ (2 * m) : ℚ) : ℝ) := by exact_mod_cast hab
      simpa using this
    have hpos : 0 < |(Δ : ℝ)| := abs_pos.2 (by exact_mod_cast hΔ)
    calc Real.log |(Δ : ℝ)| ≤ Real.log (((K : ℝ) * (m : ℝ) ^ 4) ^ (2 * m)) :=
          Real.log_le_log hpos hab'
      _ = 2 * (m : ℝ) * Real.log ((K : ℝ) * (m : ℝ) ^ 4) := by
          rw [Real.log_pow]
          push_cast
          ring
  linarith

/-- **Main Theorem.** `1`, `Z_A(3)` and `Z_A(5)` are linearly independent over `ℚ`. -/
theorem main_theorem (a₀ a₃ a₅ : ℚ) (h : a₀ ≠ 0 ∨ a₃ ≠ 0 ∨ a₅ ≠ 0) :
    {p : ℕ | p.Prime ∧
      ¬ (p : ℤ) ∣ (a₀ + a₃ * bernoulli (p - 3) / 3 + a₅ * bernoulli (p - 5) / 5).num ∧
      ¬ p ∣ (a₀ + a₃ * bernoulli (p - 3) / 3 + a₅ * bernoulli (p - 5) / 5).den}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  set C := B + a₀.den + a₃.den + a₅.den + a₀.num.natAbs + a₃.num.natAbs + a₅.num.natAbs + 16
    with hC
  -- At every prime `p > C` the combination vanishes modulo `p`.
  have hz : ∀ p, [Fact p.Prime] → C < p →
      15 * (a₀ : ZMod p) + 5 * (a₃ : ZMod p) * ((bernoulli (p - 3) : ℚ) : ZMod p)
        + 3 * (a₅ : ZMod p) * ((bernoulli (p - 5) : ℚ) : ZMod p) = 0 := by
    intro p hpf hpC
    have hpp : p.Prime := hpf.out
    obtain ⟨hx, hcast⟩ := comb_cast p (by omega) (mem_Zp_of_den_lt p a₀ (by omega))
      (mem_Zp_of_den_lt p a₃ (by omega)) (mem_Zp_of_den_lt p a₅ (by omega))
      (bernoulli_mem_Zp p (by omega) (p - 3) (by omega))
      (bernoulli_mem_Zp p (by omega) (p - 5) (by omega))
    have hnum : (p : ℤ) ∣ (a₀ + a₃ * bernoulli (p - 3) / 3 + a₅ * bernoulli (p - 5) / 5).num := by
      by_contra hc
      have := hB ⟨hpp, hc, hx⟩
      omega
    rw [← hcast, (LinIndep.cast_eq_zero_iff p _ hx).2 hnum, mul_zero]
  have h3 : ∀ p, [Fact p.Prime] → C < p → (3 : ZMod p) ≠ 0 := fun p _ hp => by
    exact_mod_cast natCast_ne_zero p 3 (by norm_num) (by omega)
  have h5 : ∀ p, [Fact p.Prime] → C < p → (5 : ZMod p) ≠ 0 := fun p _ hp => by
    exact_mod_cast natCast_ne_zero p 5 (by norm_num) (by omega)
  by_cases ha5 : a₅ = 0
  · by_cases ha3 : a₃ = 0
    · -- `a₀ ≠ 0` and `15 a₀ ≡ 0` at all large primes.
      have ha0 : a₀ ≠ 0 := by tauto
      obtain ⟨p, hpC, hpp⟩ := Nat.exists_infinite_primes (C + 1)
      have : Fact p.Prime := ⟨hpp⟩
      have hzp := hz p (by omega)
      rw [ha5, ha3] at hzp
      simp only [Rat.cast_zero, mul_zero, zero_mul, add_zero] at hzp
      have h15 : (15 : ZMod p) ≠ 0 := by
        exact_mod_cast natCast_ne_zero p 15 (by norm_num) (by omega)
      exact (mul_ne_zero h15 (cast_ne_zero p a₀ ha0 (by omega) (by omega))) hzp
    · -- `B_{p-3} ≡ -3a₀/a₃` at all large primes.
      set c := -3 * a₀ / a₃ with hc
      apply z3_irrational c
      apply (Set.finite_Iic (C + c.den)).subset
      intro p ⟨hpp, hpc⟩
      rw [Set.mem_Iic]
      by_contra hlt
      have : Fact p.Prime := ⟨hpp⟩
      have hpC : C < p := by omega
      have hcZ : c ∈ Zp p := mem_Zp_of_den_lt p c (by omega)
      have hbZ := bernoulli_mem_Zp p (by omega) (p - 3) (by omega)
      have ha3Z := mem_Zp_of_den_lt p a₃ (by omega)
      have ha0Z := mem_Zp_of_den_lt p a₀ (by omega)
      apply hpc
      rw [← LinIndep.cast_eq_zero_iff p _ ((Zp p).sub_mem hbZ hcZ)]
      have hcr := congrArg (red p) (show (⟨c, hcZ⟩ : Zp p) * ⟨a₃, ha3Z⟩ = -3 * ⟨a₀, ha0Z⟩ from
        Subtype.ext (by push_cast [coe_ofNat_Zp]; rw [hc]; field_simp))
      have hsub := (red p).map_sub ⟨bernoulli (p - 3), hbZ⟩ ⟨c, hcZ⟩
      simp only [map_mul, map_neg, map_ofNat, red_mk] at hcr
      rw [← red_mk p _ ((Zp p).sub_mem hbZ hcZ)]
      change red p (⟨bernoulli (p - 3), hbZ⟩ - ⟨c, hcZ⟩) = 0
      rw [hsub, red_mk, red_mk]
      have hzp := hz p hpC
      rw [ha5] at hzp
      simp only [Rat.cast_zero, mul_zero, zero_mul, add_zero] at hzp
      have ha3p := cast_ne_zero p a₃ ha3 (by omega) (by omega)
      apply mul_left_cancel₀ (mul_ne_zero (h5 p hpC) ha3p)
      linear_combination hzp - 5 * hcr
  · -- `B_{p-5} ≡ α B_{p-3} + β` at all large primes.
    set α := -5 * a₃ / (3 * a₅) with hα
    set β := -5 * a₀ / a₅ with hβ
    apply no_relation α β (C + α.den + β.den)
    intro p _ hp
    have hpC : C < p := by omega
    have hαZ : α ∈ Zp p := mem_Zp_of_den_lt p α (by omega)
    have hβZ : β ∈ Zp p := mem_Zp_of_den_lt p β (by omega)
    have ha0Z := mem_Zp_of_den_lt p a₀ (by omega)
    have ha3Z := mem_Zp_of_den_lt p a₃ (by omega)
    have ha5Z := mem_Zp_of_den_lt p a₅ (by omega)
    have hαr := congrArg (red p) (show (⟨α, hαZ⟩ : Zp p) * (3 * ⟨a₅, ha5Z⟩) = -5 * ⟨a₃, ha3Z⟩ from
      Subtype.ext (by push_cast [coe_ofNat_Zp]; rw [hα]; field_simp))
    have hβr := congrArg (red p) (show (⟨β, hβZ⟩ : Zp p) * ⟨a₅, ha5Z⟩ = -5 * ⟨a₀, ha0Z⟩ from
      Subtype.ext (by push_cast [coe_ofNat_Zp]; rw [hβ]; field_simp))
    simp only [map_mul, map_neg, map_ofNat, red_mk] at hαr hβr
    have ha5p := cast_ne_zero p a₅ ha5 (by omega) (by omega)
    unfold Rel
    apply mul_left_cancel₀ (mul_ne_zero (h3 p hpC) ha5p)
    linear_combination hz p hpC - ((bernoulli (p - 3) : ℚ) : ZMod p) * hαr - 3 * hβr

/-- In particular `Z_A(5) ≠ 0`: infinitely many primes `p` do not divide the numerator of
`B_{p-5}`. -/
theorem infinite_nondivisors_five :
    {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num}.Infinite := by
  refine (main_theorem 0 0 5 (Or.inr (Or.inr (by norm_num)))).mono ?_
  intro p ⟨hpp, hnum, _⟩
  have e : (0 : ℚ) + 0 * bernoulli (p - 3) / 3 + 5 * bernoulli (p - 5) / 5 = bernoulli (p - 5) := by
    ring
  rw [e] at hnum
  exact ⟨hpp, hnum⟩

end LinIndep
