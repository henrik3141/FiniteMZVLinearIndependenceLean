# Linear independence of 1, Z_A(3) and Z_A(5): Lean formalization

[![Lean Action CI](https://github.com/henrik3141/FiniteMZVLinearIndependenceLean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/henrik3141/FiniteMZVLinearIndependenceLean/actions/workflows/lean_action_ci.yml)

A formal proof in [Lean 4](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4) of the main theorem of the note

* *Linear independence of 1, Z_A(3) and Z_A(5)* (November 28, 2026), included as
  [`paper/LinearIndependenceInWeightsThreeAndFive.pdf`](paper/LinearIndependenceInWeightsThreeAndFive.pdf)
  with its TeX source.

## The theorem

```lean
theorem LinIndep.main_theorem (a₀ a₃ a₅ : ℚ) (h : a₀ ≠ 0 ∨ a₃ ≠ 0 ∨ a₅ ≠ 0) :
    {p : ℕ | p.Prime ∧
      ¬ (p : ℤ) ∣ (a₀ + a₃ * bernoulli (p - 3) / 3 + a₅ * bernoulli (p - 5) / 5).num ∧
      ¬ p ∣ (a₀ + a₃ * bernoulli (p - 3) / 3 + a₅ * bernoulli (p - 5) / 5).den}.Infinite
```

In words: for all rational numbers `a₀, a₃, a₅`, not all zero, there are infinitely many primes `p`
for which `a₀ + a₃ B_{p-3}/3 + a₅ B_{p-5}/5` is `p`-integral and nonzero modulo `p`. In the language
of Kaneko and Zagier, `1`, `Z_A(3) = (B_{p-3}/3 mod p)_p` and `Z_A(5) = (B_{p-5}/5 mod p)_p` are
linearly independent over `ℚ` in `A = ∏_p F_p / ⊕_p F_p`. The special case

```lean
theorem LinIndep.infinite_nondivisors_five :
    {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ (bernoulli (p - 5)).num}.Infinite
```

says that `Z_A(5) ≠ 0`.

The proofs depend only on the standard axioms of Lean and Mathlib:

```
$ lake env lean Check.lean
'LinIndep.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinIndep.infinite_nondivisors_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

```sh
lake exe cache get   # download the compiled Mathlib
lake build           # check all proofs
lake env lean Check.lean
```

Lean `v4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (both pinned in
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`). The external inputs are Mathlib
theorems, among them the prime number theorem (`Chebyshev.tendsto_theta_div_atTop`), Dirichlet's
theorem on primes in arithmetic progressions, the von Staudt–Clausen theorem and Faulhaber's formula.

## Structure

The proof follows the note. Sections and lemmas refer to the note.

| File | Content |
| --- | --- |
| `LinIndep/Defs.lean` | the matrix `M_m` (`Mq`), partial fractions `ent`, the lattices `Λ`, `Λ'`, the local tables and the form `Φ`, the bound `L3` |
| `LinIndep/Harmonic.lean` | `∑_{p/4<n≤p/3} n^{-3} ≡ 5B_{p-3}`, `∑ n^{-5} ≡ 75B_{p-5}` (Lemma 2.2) |
| `LinIndep/PFIdentity.lean` | partial fraction identities, parity, sums of coefficients (Lemma 2.1) |
| `LinIndep/LocalCoeff.lean` | local structure at a colliding pair `{a, p-a}`, via Laurent series (Lemma 3.1) |
| `LinIndep/PhiRank.lean` | the form `Φ` has rank four (Lemma 3.2) |
| `LinIndep/MLL.lean` | the congruence for `M_m(f, g)` modulo `p` (Lemma 3.3) |
| `LinIndep/Samples.lean`, `Lattice.lean` | valuations of the samples, determinants of low rank perturbations, lattice bases |
| `LinIndep/Prop34.lean` | the valuation of the minors of `M_m` at primes `p > m` (Proposition 3.4) |
| `LinIndep/Kernel.lean`, `Seed.lean` | at `q = 24m+1` a minor of size at least `2m-6` is nonzero modulo `q` (Lemmas 4.1, 4.2) |
| `LinIndep/SmallPrimes.lean`, `Archimedean.lean` | primes `p ≤ m` (Lemma 5.1) and the size of the minors |
| `LinIndep/Asymptotics.lean` | the sum over the primes, by the prime number theorem (`121/12 - 10 = 1/12 > 0`) |
| `LinIndep/WeightThree.lean` | `Z_A(3)` is not rational: the case `a₅ = 0` |
| `LinIndep/Glue.lean`, `Main.lean` | product formula and assembly |
| `NonWolstenholme/*.lean` | the parts of the formalization of *There are infinitely many non-Wolstenholme and non-Wieferich primes* ([henrik3141/NonWolstenholmeWieferichLean](https://github.com/henrik3141/NonWolstenholmeWieferichLean)) that are used here, unchanged |

Two differences from the note: Lemma 4.1 is formalized with the bound `6` instead of `5` for the
dimension of the kernel, so the minor in Section 4 has size at least `2m-6`; and the case `a₅ = 0`
adapts the existing formalization of the weight-three result, which uses the interval
`2m < n ≤ ⌊p/6⌋` instead of `⌊p/4⌋ < n ≤ ⌊p/3⌋`. Neither changes the statement.

## How this formalization was made

The mathematical proof was developed by ChatGPT-6.2 Astra and checked and written up by Claude
Fable 5.2 (see the AI disclosure of the note). The formalization was written by Claude Opus 5.5
(Anthropic): the definitions, the exact statements of all lemmas and the proof of the main theorem
from them were written first and checked by Lean, after the local statements had been tested by exact
rational computation; then the lemmas were proved by Claude Opus 5.5 helper agents, one file each, and
the whole project was rebuilt and its axioms checked.

## License

Apache License 2.0, see `LICENSE`.
