module

public import CoreLean.BlockLattice
public import CoreLean.MomentumFibre

@[expose] public section

/-!
# The symbols of two scales

The average `Q_k` of the ratio `L^k` from the finest lattice `T^{(0)}` to `T^{(k)}` is the
composite of the averages `Q_i`, of the ratio `n = L^i` from `T^{(0)}` to `T^{(i)}`, and of the
ratio `N = L^{k-i}` from `T^{(i)}` to `T^{(k)}` (Core `prop:momentum-space`(i), the proof: the
blocks `B^k(y)` are unions of the blocks `B^i(z)`, and the straight paths of `L^k` bonds are unions
of paths of `L^i` bonds).  On the symbols of upstream's `MomentumSymbols` (Core `def:symbols`) for
the ratio `N n` this is a factorisation: the momentum `P` of `T^{(0)}`, in the units of `T^{(k)}`,
is seen on `T^{(i)}` at the momentum `N⁻¹ P` of its units, and

* `u_{Nn}(P) = u_N(P) u_n(N⁻¹ P)`, `v_{Nn}(P) = v_N(P) v_n(N⁻¹ P)` (`uf_mul`, `uk_mul`, `vs_mul`),
* `∂^{(Nn)}(P) = N ∂^{(n)}(N⁻¹ P)` (`dsym_mul`).

The symbols of the ratio `N` are `2πN`-periodic (`uf_add_two_pi_mul`, `uk_shift_nsmul`,
`vs_add_two_pi_mul`, for an odd `N`), so they depend on the alias `P = p + 2π(m₁ + N l)` of `p`
through `m₁` only.  The aliases `m ∈ box r` of the ratio `Nn = 2r + 1`, `N = 2s + 1`, `n = 2t + 1`,
are the sums `m₁ + N l` with `m₁ ∈ box s` and `l ∈ box t` (`sum_box_add_mul`): `m₁` labels the
alias on `T^{(i)}` and `l` the alias of that momentum on `T^{(0)}`.

## Main definitions

* `aliasMomentum s p m₁`: the momentum `θ(m₁) = (2s + 1)⁻¹ (p + 2πm₁)` of the alias `p + 2πm₁` on
  the lattice `2s + 1` times finer.
* `boxLow`, `boxHigh`: the balanced digits `m = m₁ + (2s + 1) l` of an alias, `m₁ ∈ box s` (core's
  `Int.bmod`, `Int.bdiv`, coordinatewise).

## Main statements

* `uf_mul`, `uk_mul`, `vs_mul`, `dsym_mul`: the factorisations.
* `uf_add_two_pi_mul`, `uk_shift_nsmul`, `vs_add_two_pi_mul`: the periodicity.
* `boxLow_add_nsmul_boxHigh`, `sum_box_add_mul`: the decomposition of the aliases.
* `aliasMomentum_add_nsmul`: `θ(m₁ + N l) = θ(m₁) + 2πl`.
* `Blocks.half_eq_add_mul`: `half_k = half_{k-i} + L^{k-i} half_i`.

## References

* Core `def:symbols`, `prop:momentum-space`(i), `eq:average-symbols`.
* Supplement `S-lem:level-lift`, `S-eq:plaquette-average`.
-/

open Finset

noncomputable section

namespace CoreLean.MomentumSymbols

/-! ### The factorisation of the symbols -/

/-- `sin(n x) = 0` if `sin x = 0`. -/
private theorem sin_natCast_mul_eq_zero {x : ℝ} (hx : Real.sin x = 0) (n : ℕ) :
    Real.sin (n * x) = 0 := by
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 hx
  exact Real.sin_eq_zero_iff.2 ⟨n * j, by push_cast; rw [← hj]; ring⟩

/-- **One factor of `u` of two scales**: `u_{Nn}(p) = u_N(p) u_n(N⁻¹ p)`, the mean over a block of
`Nn` sites being the mean of the means over `N` blocks of `n` sites (Core `def:symbols`, with the
value one where a denominator vanishes). -/
theorem uf_mul {N n : ℕ} (hn : n ≠ 0) (p : ℝ) :
    uf (N * n) p = uf N p * uf n ((N : ℝ)⁻¹ * p) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [uf]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h1 : uf (N * n) p = if Real.sin (p / (2 * (N * n))) = 0 then 1 else
      Real.sin (N * (n * (p / (2 * (N * n))))) / (N * n * Real.sin (p / (2 * (N * n)))) := by
    unfold uf
    push_cast
    rw [show p / 2 = N * (n * (p / (2 * (N * n)))) by field_simp]
  have h2 : uf N p = if Real.sin (n * (p / (2 * (N * n)))) = 0 then 1 else
      Real.sin (N * (n * (p / (2 * (N * n))))) / (N * Real.sin (n * (p / (2 * (N * n))))) := by
    unfold uf
    rw [show p / (2 * N) = n * (p / (2 * (N * n))) by field_simp,
      show p / 2 = N * (n * (p / (2 * (N * n)))) by field_simp]
  have h3 : uf n ((N : ℝ)⁻¹ * p) = if Real.sin (p / (2 * (N * n))) = 0 then 1 else
      Real.sin (n * (p / (2 * (N * n)))) / (n * Real.sin (p / (2 * (N * n)))) := by
    unfold uf
    rw [show (N : ℝ)⁻¹ * p / (2 * n) = p / (2 * (N * n)) by field_simp,
      show (N : ℝ)⁻¹ * p / 2 = n * (p / (2 * (N * n))) by field_simp]
  rw [h1, h2, h3]
  generalize p / (2 * (N * n)) = x
  by_cases hx : Real.sin x = 0
  · simp [hx, sin_natCast_mul_eq_zero hx]
  by_cases hy : Real.sin (n * x) = 0
  · simp [hx, hy, sin_natCast_mul_eq_zero hy]
  · simp only [hx, hy, ite_false]
    field_simp

/-- **`u` of two scales**: `u_{Nn}(p) = u_N(p) u_n(N⁻¹ p)`. -/
theorem uk_mul {N n : ℕ} (hn : n ≠ 0) (p : Fin 4 → ℝ) :
    uk (N * n) p = uk N p * uk n ((N : ℝ)⁻¹ • p) := by
  simp only [uk, uf_mul hn, prod_mul_distrib, Pi.smul_apply, smul_eq_mul]

/-- **`v` of two scales**: `v_{Nn}(p) = v_N(p) v_n(N⁻¹ p)`, the mean along a path of `Nn` bonds
being the mean of the means along `N` paths of `n` bonds (Core `def:symbols`, with the value one
where a denominator vanishes). -/
theorem vs_mul {N n : ℕ} (hn : n ≠ 0) (p : ℝ) :
    vs (N * n) p = vs N p * vs n ((N : ℝ)⁻¹ * p) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [vs]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set x := Complex.exp (Complex.I * (((1 / ((N * n : ℕ) : ℝ)) * p : ℝ) : ℂ))
  have e1 : Complex.exp (Complex.I * (((1 / n : ℝ) * ((N : ℝ)⁻¹ * p) : ℝ) : ℂ)) = x := by
    simp only [x]; congr 2; push_cast; ring
  have e2 : Complex.exp (Complex.I * (((1 / N : ℝ) * p : ℝ) : ℂ)) = x ^ n := by
    simp only [x]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have e3 : Complex.exp (Complex.I * (((N : ℝ)⁻¹ * p : ℝ) : ℂ)) = x ^ n := by
    rw [← e2]; congr 2; push_cast; ring
  have e4 : Complex.exp (Complex.I * p) = (x ^ n) ^ N := by
    simp only [x]; rw [← pow_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have e0 : Complex.exp (Complex.I * (((1 / ((N * n : ℕ) : ℝ)) * p : ℝ) : ℂ)) = x := rfl
  unfold vs
  rw [e0, e1, e2, e3, e4]
  clear_value x
  push_cast
  by_cases hx : x - 1 = 0
  · simp [sub_eq_zero.1 hx]
  by_cases hy : x ^ n - 1 = 0
  · simp [hx, sub_eq_zero.1 hy]
  · simp only [hx, hy, ite_false]
    field_simp

/-- **`∂` of two scales**: `∂^{(Nn)}_μ(p) = N ∂^{(n)}_μ(N⁻¹ p)`, the difference of the spacing
`1/(Nn)` in the units of `T^{(k)}` being `N` times the difference of the spacing `1/n` in the units
`N⁻¹` of `T^{(i)}`. -/
theorem dsym_mul {N n : ℕ} (p : Fin 4 → ℝ) (μ : Fin 4) :
    dsym (N * n) p μ = N * dsym n ((N : ℝ)⁻¹ • p) μ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [dsym]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [dsym, Pi.smul_apply, smul_eq_mul]
  rw [show (1 / ((N * n : ℕ) : ℝ)) * p μ = 1 / (n : ℝ) * ((N : ℝ)⁻¹ * p μ) by push_cast; ring]
  push_cast
  field_simp

/-- **`∂` of two scales**, as vectors: `∂^{(Nn)}(p) = N ∂^{(n)}(N⁻¹ p)`. -/
theorem dsym_mul_eq_smul {N n : ℕ} (p : Fin 4 → ℝ) :
    dsym (N * n) p = (N : ℂ) • dsym n ((N : ℝ)⁻¹ • p) :=
  funext fun μ ↦ dsym_mul p μ

/-! ### The periodicity of the symbols of the ratio `N` -/

/-- **One factor of `u` is `2πn`-periodic** for an odd ratio `n`. -/
theorem uf_add_two_pi_mul {n : ℕ} (hn : Odd n) (p : ℝ) (j : ℤ) :
    uf n (p + 2 * Real.pi * (n * j)) = uf n p := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)).ne'
  have e1 : (p + 2 * Real.pi * (n * j)) / (2 * n) = p / (2 * n) + j * Real.pi := by
    field_simp
  have e2 : (p + 2 * Real.pi * (n * j)) / 2 = p / 2 + ((n * j : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  have hsign : ((-1 : ℝ) ^ ((n : ℤ) * j)) = (-1) ^ j := by
    rw [zpow_mul, zpow_natCast, hn.neg_one_pow]
  have hj : ((-1 : ℝ) ^ j) ≠ 0 := zpow_ne_zero _ (by norm_num)
  unfold uf
  rw [e1, e2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, hsign]
  simp only [mul_eq_zero, hj, false_or]
  split_ifs
  · rfl
  · rw [mul_left_comm, mul_div_mul_left _ _ hj]

/-- **`u` of the ratio `n` is `2πn`-periodic** for an odd `n`: `u_n(p + 2π n l) = u_n(p)`. -/
theorem uk_shift_nsmul {n : ℕ} (hn : Odd n) (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) :
    uk n (shift p ((n : ℤ) • l)) = uk n p := by
  simp only [uk, shift, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    uf_add_two_pi_mul hn]

/-- **`v` of the ratio `n` is `2πn`-periodic**: `v_n(p + 2π n j) = v_n(p)`. -/
theorem vs_add_two_pi_mul {n : ℕ} (p : ℝ) (j : ℤ) :
    vs n (p + 2 * Real.pi * (n * j)) = vs n p := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [vs]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e1 : Complex.exp (Complex.I * (((1 / n : ℝ) * (p + 2 * Real.pi * (n * j)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((1 / n : ℝ) * p : ℝ) : ℂ)) := by
    rw [show (Complex.I * (((1 / n : ℝ) * (p + 2 * Real.pi * (n * j)) : ℝ) : ℂ)) =
      Complex.I * (((1 / n : ℝ) * p : ℝ) : ℂ) + j * (2 * Real.pi * Complex.I) by
        push_cast; field_simp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e2 : Complex.exp (Complex.I * ((p + 2 * Real.pi * (n * j) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * p) := by
    rw [show (Complex.I * ((p + 2 * Real.pi * (n * j) : ℝ) : ℂ)) =
      Complex.I * p + ((n * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold vs
  rw [e1, e2]

/-! ### The aliases of two scales -/

/-- `p + 2π(m + m') = (p + 2πm) + 2πm'`. -/
theorem shift_add (p : Fin 4 → ℝ) (m m' : Fin 4 → ℤ) :
    shift p (m + m') = shift (shift p m) m' := by
  funext ν
  simp only [shift, Pi.add_apply, Int.cast_add]
  ring

/-- **The momentum of an alias on a finer lattice**: `θ(m₁) = (2s + 1)⁻¹ (p + 2πm₁)`, the momentum
of the alias `p + 2πm₁` of `p` on a lattice `N = 2s + 1` times finer, in its units (the momentum
`θ(l)` of the proof of Supplement `S-lem:level-sums`, `a_i (p + l)` with `a_i = N⁻¹`). -/
def aliasMomentum (s : ℕ) (p : Fin 4 → ℝ) (m₁ : Fin 4 → ℤ) : Fin 4 → ℝ :=
  ((2 * s + 1 : ℕ) : ℝ)⁻¹ • shift p m₁

theorem aliasMomentum_apply (s : ℕ) (p : Fin 4 → ℝ) (m₁ : Fin 4 → ℤ) (μ : Fin 4) :
    aliasMomentum s p m₁ μ = ((2 * s + 1 : ℕ) : ℝ)⁻¹ * shift p m₁ μ :=
  rfl

/-- **The alias on the finer lattice**: `θ(m₁ + N l) = θ(m₁) + 2πl`; the alias `m₁ + N l` of `p`,
seen on the lattice `N = 2s + 1` times finer, is the alias `l` of the momentum `θ(m₁)`. -/
theorem aliasMomentum_add_nsmul (s : ℕ) (p : Fin 4 → ℝ) (m₁ l : Fin 4 → ℤ) :
    aliasMomentum s p (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) = shift (aliasMomentum s p m₁) l := by
  have hN : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  funext ν
  simp only [aliasMomentum, shift, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- The aliases `m₁ ∈ box s` of `p ∈ [-π, π]^4` have momenta in `[-π, π]^4` (`shift_range`). -/
theorem abs_aliasMomentum_le {s : ℕ} {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ Real.pi)
    {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) (μ : Fin 4) : |aliasMomentum s p m₁ μ| ≤ Real.pi := by
  simpa [aliasMomentum, one_div] using shift_range hp hm₁ μ

/-- The aliases of `p ∈ [-π, π]^4 \ {0}` have nonzero momenta (`shift_ne_zero`). -/
theorem aliasMomentum_ne_zero (s : ℕ) {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    (m₁ : Fin 4 → ℤ) : aliasMomentum s p m₁ ≠ 0 :=
  smul_ne_zero (inv_ne_zero (by positivity)) (shift_ne_zero hp hp0 m₁)

/-- At the ratio `L^j = 2 half_j + 1` of the lattices `T^{(0)}` and `T^{(j)}`, `θ(m)` is
`L^{-j}(p + 2πm)`. -/
theorem aliasMomentum_half {L : ℕ} (hL : Odd L) (j : ℕ) (p : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    aliasMomentum (Blocks.half L j) p m = ((L : ℝ) ^ j)⁻¹ • shift p m := by
  rw [aliasMomentum, Blocks.two_half_add_one hL, Nat.cast_pow]

/-- `half_k = half_{k-i} + L^{k-i} half_i`, `half_j = (L^j - 1)/2`, for an odd `L` and `i ≤ k`: the
box of the aliases of the ratio `L^k` is that of the ratio `L^{k-i}` refined by that of the ratio
`L^i` (`sum_box_add_mul`). -/
theorem _root_.CoreLean.Blocks.half_eq_add_mul {L : ℕ} (hL : Odd L) {i k : ℕ} (hi : i ≤ k) :
    Blocks.half L k =
      Blocks.half L (k - i) + (2 * Blocks.half L (k - i) + 1) * Blocks.half L i := by
  have h := Blocks.two_half_add_one hL k
  rw [← Nat.sub_add_cancel hi, pow_add, ← Blocks.two_half_add_one hL (k - i),
    ← Blocks.two_half_add_one hL i, Nat.sub_add_cancel hi] at h
  have e : (2 * Blocks.half L (k - i) + 1) * (2 * Blocks.half L i + 1) =
      2 * (Blocks.half L (k - i) + (2 * Blocks.half L (k - i) + 1) * Blocks.half L i) + 1 := by
    ring
  omega

/-- **The low balanced digits** of `m = m₁ + (2s + 1) l`, `m₁ ∈ box s`: core's balanced remainder
`Int.bmod`, coordinatewise. -/
def boxLow (s : ℕ) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ ↦ (m μ).bmod (2 * s + 1)

/-- **The high balanced digits** of `m = m₁ + (2s + 1) l`, `m₁ ∈ box s`: core's balanced quotient
`Int.bdiv`, coordinatewise. -/
def boxHigh (s : ℕ) (m : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ ↦ (m μ).bdiv (2 * s + 1)

/-- `m = boxLow s m + (2s + 1) boxHigh s m` (`Int.bmod_add_bdiv`). -/
theorem boxLow_add_nsmul_boxHigh (s : ℕ) (m : Fin 4 → ℤ) :
    boxLow s m + ((2 * s + 1 : ℕ) : ℤ) • boxHigh s m = m :=
  funext fun μ ↦ Int.bmod_add_bdiv (m μ) (2 * s + 1)

/-- The low digits lie in `box s` (`Int.le_bmod`, `Int.bmod_lt`). -/
theorem boxLow_mem (s : ℕ) (m : Fin 4 → ℤ) : boxLow s m ∈ box s := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, boxLow]
  intro μ
  have h1 := Int.le_bmod (x := m μ) (m := 2 * s + 1) (by omega)
  have h2 := Int.bmod_lt (x := m μ) (m := 2 * s + 1) (by omega)
  push_cast at h1 h2
  omega

/-- The low digits of `m₁ + (2s + 1) l` are `m₁ ∈ box s`. -/
theorem boxLow_add_nsmul {s : ℕ} {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) (l : Fin 4 → ℤ) :
    boxLow s (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) = m₁ := by
  simp only [box, Fintype.mem_piFinset, mem_Icc] at hm₁
  funext μ
  obtain ⟨h1, h2⟩ := hm₁ μ
  simp only [boxLow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.add_mul_bmod_self_left]
  exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)

/-- The high digits of `m₁ + (2s + 1) l`, `m₁ ∈ box s`, are `l`. -/
theorem boxHigh_add_nsmul {s : ℕ} {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) (l : Fin 4 → ℤ) :
    boxHigh s (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) = l := by
  have h := boxLow_add_nsmul_boxHigh s (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l)
  rw [boxLow_add_nsmul hm₁, add_right_inj] at h
  exact smul_right_injective _ (by positivity : ((2 * s + 1 : ℕ) : ℤ) ≠ 0) h

/-- The high digits of `m ∈ box (s + (2s + 1) t)` lie in `box t`. -/
theorem boxHigh_mem {s t : ℕ} {m : Fin 4 → ℤ} (hm : m ∈ box (s + (2 * s + 1) * t)) :
    boxHigh s m ∈ box t := by
  have hl := boxLow_mem s m
  simp only [box, Fintype.mem_piFinset, mem_Icc] at hm hl ⊢
  intro μ
  have e := congrFun (boxLow_add_nsmul_boxHigh s m) μ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  obtain ⟨h1, h2⟩ := hm μ
  obtain ⟨h3, h4⟩ := hl μ
  push_cast at h1 h2 e
  constructor <;> nlinarith

/-- `m₁ + (2s + 1) l ∈ box (s + (2s + 1) t)` for `m₁ ∈ box s` and `l ∈ box t`. -/
theorem add_nsmul_mem_box {s t : ℕ} {m₁ l : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) (hl : l ∈ box t) :
    m₁ + ((2 * s + 1 : ℕ) : ℤ) • l ∈ box (s + (2 * s + 1) * t) := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hm₁ hl ⊢
  intro μ
  obtain ⟨h1, h2⟩ := hm₁ μ
  obtain ⟨h3, h4⟩ := hl μ
  push_cast
  constructor <;> nlinarith

/-- `2 (s + (2s + 1) t) + 1 = (2s + 1)(2t + 1)`: `box (s + (2s + 1) t)` is the box of the aliases
of the ratio `N n`, `N = 2s + 1`, `n = 2t + 1`. -/
theorem two_mul_add_mul_add_one (s t : ℕ) :
    2 * (s + (2 * s + 1) * t) + 1 = (2 * s + 1) * (2 * t + 1) := by
  ring

/-- **The aliases of two scales** (Core `prop:momentum-space`(i), the proof): the aliases
`m ∈ box r` of the ratio `2r + 1 = (2s + 1)(2t + 1)` are the sums `m₁ + (2s + 1) l` with
`m₁ ∈ box s` and `l ∈ box t`, each once. -/
theorem sum_box_add_mul {M : Type*} [AddCommMonoid M] (s t : ℕ) (f : (Fin 4 → ℤ) → M) :
    ∑ m ∈ box (s + (2 * s + 1) * t), f m =
      ∑ m₁ ∈ box s, ∑ l ∈ box t, f (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) := by
  rw [← sum_product']
  refine (sum_nbij' (fun m ↦ (boxLow s m, boxHigh s m)) (fun x ↦ x.1 + ((2 * s + 1 : ℕ) : ℤ) • x.2)
    (fun m hm ↦ mem_product.2 ⟨boxLow_mem s m, boxHigh_mem hm⟩)
    (fun x hx ↦ add_nsmul_mem_box (mem_product.1 hx).1 (mem_product.1 hx).2)
    (fun m _ ↦ boxLow_add_nsmul_boxHigh s m)
    (fun x hx ↦ Prod.ext (boxLow_add_nsmul (mem_product.1 hx).1 _)
      (boxHigh_add_nsmul (mem_product.1 hx).1 _)) fun m _ ↦ ?_)
  rw [boxLow_add_nsmul_boxHigh]

end CoreLean.MomentumSymbols
