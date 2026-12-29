module

public import CoreLean.BlockLattice
public import CoreLean.MomentumTorus
public import CoreLean.WilsonLoop.Core.AliasMinimiser
public import CoreLean.WilsonLoop.Core.SymbolForm
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Round

/-!
# The minimiser at the trivial background, its lifts to the levels, and the sums over the levels

Supplement `S-sec:k-step-total` reads the polarisations of the functionals of the levels `j ≤ k`
on the fields `V_j = a_j Q_j H_k B` of the levels which a plane wave `B = b e^{ip·y}` of `T^{(k)}`
induces (`S-lem:level-lift`), and sums them over the levels (`S-lem:level-sums`).  The fine field
`H_k B` carried by the plane wave is a sum over the aliases `p + l`, `l = 2πm`, of its momentum,
with the amplitudes `aliasMinimiser` of the minimiser of the proof of
`S-lem:alias-summability`(ii), whose curvature coefficients `ĉ(l)` are summable against
`|p + l|^α` (`S-eq:alias-summability`, in `Core/AliasMinimiser.lean`).  This file lifts that field
to the levels, bounds the curvature of each level, and proves `S-lem:level-sums`.
`S-lem:level-lift`(v), the minimal form read on the fields of the levels, is in
`Core/LevelLift.lean`.

## Main definitions

* `CoreLean.WilsonLoop.aliasLabel K' q m`: the label of the alias on a lattice of side `K'`.
* `CoreLean.WilsonLoop.levelField S k i q c`: the transform `V̌_i` of the field
  `V_i = a_i Q_i A_*` of the level `i` (`S-lem:level-sums`).

## Main statements

* `aliasLabel_eq_Phi`, `castHom_aliasLabel`: the labels of the aliases are upstream's
  `MomentumTorus.Phi`, and reduce to `q`.
* `exists_momentum_aliasLabel_eq`, `div_mul_abs_momentum_le_abs_momentum_aliasLabel`,
  `sum_momentum_aliasLabel_sq_le`, `sq_mul_sum_momentum_sq_le_sum_momentum_aliasLabel_sq`: the
  momentum `θ(m)` of the label of the alias `p + 2πm` is `a_i (p + 2πm)` modulo `2π`, so
  `|θ(m)| ≤ a_i |p + 2πm|`, and `|θ(m)| ≥ a_i |p|`.
* `levelField_zero`: the second assertion of `S-lem:level-sums`, `V̌_i(0) = 0`.
* `curvatureVector_dotProduct_levelField`, `sqrt_curvatureNormSq_levelField_le`: the curvature of
  the field of a level is `a_i²` times the average of the curvatures `ĉ(l)` of its aliases
  (`S-eq:plaquette-average`).
* `sum_sq_mul_curvatureNormSq_levelField_le`: the weighted curvature sum of a level, collected by
  the labels of the aliases.
* `sum_rpow_mul_curvatureNormSq_levelField_le`, `sum_inv_mul_curvatureNormSq_levelField_le`: the
  curvature sums of a level, "the level `j`" in the proof of `S-lem:level-sums`.
* `norm_symbolForm_levelField_le`: the bound of the form of one level, "the level `j`" in the proof
  of `S-lem:level-sums`.
* `norm_sum_symbolForm_levelField_le`: **`S-lem:level-sums`**, `S-eq:level-sums`.

## Implementation notes

* **Units.**  As in the Supplement, the momenta are in the units of `T^{(k)}` (`a_k = 1`); the
  aliases of `p` on `T^{(0)}` are `p + 2πm`, `m ∈ box r`, `2r + 1 = L^k` (upstream's
  `MomentumTorus.Phi_bij`); the level `i` has the spacing `a_i = L^{-(k-i)}` and the side
  `K_i = L^{k-i} K` (`Scales.L_pow_sub_mul_cellNum`); the field of the alias `p + 2πm` has on
  `T^{(i)}` the momentum `θ(m) = a_i(p + 2πm)` modulo `2π`, the momentum of the label `q̃ + Km` of
  the lattice `(ℤ/K_i)^4` (`aliasLabel`, upstream's `MomentumTorus.Phi` for `K_i = (2r + 1)K`).
* **The field of a level.**  The Supplement's field is `V_i = a_i Q_i H_k B`.  The Landau
  operator `H_k` at the trivial pair is not defined on our lattice; `levelField` is defined in
  momentum space from the minimiser `A_*` of the proof of `S-lem:alias-summability`(ii), which has
  the curvature of `H_k B` and differs from it by a gradient (the proof of `S-lem:top-taylor`, "The
  gauge parameter").  It is the transform of `a_i Q_i A_*` with `A_*` on the fine lattice
  (`Scales.levelField_eq_bondTransform`, `Core/AliasField.lean`).  The
  averages map gradients to gradients (Core `prop:momentum-space`(i)), and the forms of the levels
  are blind to gradients (`symbolForm_add_smul_d1sym`), so the forms of `S-lem:level-sums` are the
  same.  The averages `Q_i` act on the modes by their symbols `u_i v^{(i)}_μ` (Core
  `eq:average-symbols` at the level `i`, upstream's `MomentumTorus.average_symbols`).
* **Amplitudes.**  The amplitude `b ∈ (𝔤^c)^4` is one component `c ∈ ℂ^4` in an orthonormal basis
  of `𝔤`, `‖B̂‖² = Σ_μ |c_μ|² = nsq c`; the operators act on the components alike.

## References

* Supplement `S-sec:k-step-total`, `S-lem:alias-summability` (`S-eq:minimiser-curvature`,
  `S-eq:alias-summability`), `S-lem:level-sums` (`S-eq:level-sums`, `S-eq:plaquette-average`).
* Core `def:symbols`, `prop:momentum-space`, `eq:average-symbols`.
-/

@[expose] public section

open Finset Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal

noncomputable section

namespace CoreLean.WilsonLoop

/-- The lattice `T^{(i)}` has `L^{k-i}` times as many points per side as `T^{(k)}`, for
`i ≤ k ≤ m_𝕋 + k_𝕋`: the general form of `Scales.L_mul_cellNum_succ` and
`Scales.L_pow_mul_cellNum`. -/
theorem Scales.L_pow_sub_mul_cellNum (S : Scales) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k) :
    S.L ^ (k - i) * S.cellNum k = S.cellNum i := by
  unfold Scales.cellNum
  rw [mul_left_comm, ← pow_add]
  congr 2
  omega

/-- The side of `T^{(k)}` divides that of `T^{(i)}`, `i ≤ k ≤ m_𝕋 + k_𝕋`. -/
theorem Scales.cellNum_dvd_cellNum (S : Scales) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k) :
    S.cellNum k ∣ S.cellNum i :=
  ⟨_, (S.L_pow_sub_mul_cellNum hi hk).symm.trans (mul_comm _ _)⟩

/-! ### The fields of the levels -/

/-- **The label of the alias `p + 2πm`** of the momentum of `q ∈ (ℤ/K)^4` on a lattice `(ℤ/K')^4`:
the image of `q̃ + Km`, `q̃` the representatives of `q` in `(-K/2, K/2]`.  On the lattice `T^{(i)}`,
`K' = L^{k-i}K`, its momentum is `a_i(p + 2πm)` modulo `2π`. -/
def aliasLabel {K : ℕ} (K' : ℕ) (q : Site K) (m : Fin 4 → ℤ) : Site K' :=
  fun μ ↦ (((q μ).valMinAbs + K * m μ : ℤ) : ZMod K')

/-- On the lattice `(ℤ/(2r + 1)K)^4` of upstream's `MomentumTorus` the label of the alias is
upstream's `Φ(q, m) = q̃ + Km`. -/
theorem aliasLabel_eq_Phi (r : ℕ) {K : ℕ} [NeZero K] (q : Site K) (m : Fin 4 → ℤ) :
    aliasLabel (MomentumTorus.NN r K) q m = MomentumTorus.Phi r K q m :=
  rfl

/-- **The alias reduces to its label**: on a lattice `(ℤ/K')^4` with `K ∣ K'`, the label of the
alias `p + 2πm` reduces modulo `K` to `q` (the general form of upstream's
`MomentumTorus.red_Phi`). -/
theorem castHom_aliasLabel {K K' : ℕ} (h : K ∣ K') (q : Site K) (m : Fin 4 → ℤ) (μ : Fin 4) :
    ZMod.castHom h (ZMod K) (aliasLabel K' q m μ) = q μ := by
  rw [aliasLabel, map_intCast]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero]

/-- **The aliases of a label `q ≠ 0` have labels `≠ 0`**: on a lattice `(ℤ/K')^4` with `K ∣ K'`,
the label of the alias reduces to `q` (`castHom_aliasLabel`). -/
theorem aliasLabel_ne_zero {K K' : ℕ} (h : K ∣ K') {q : Site K} (hq : q ≠ 0) (m : Fin 4 → ℤ) :
    aliasLabel K' q m ≠ 0 := fun h₀ ↦ hq <| funext fun μ ↦ by
  rw [← castHom_aliasLabel h q m μ, h₀]
  simp

/-! ### The momenta of the aliases on a finer lattice -/

section AliasMomenta

variable {K K' : ℕ} [NeZero K] [NeZero K']

/-- **The momentum of the label of an alias**: on the lattice `(ℤ/K')^4` the label of the alias
`p + 2πm` of the momentum `p` of `q ∈ (ℤ/K)^4` has the momentum `θ = (K/K')(p + 2πm)` modulo `2π`
(the proof of Supplement `S-lem:level-sums`, "The level `j`": `θ(l)` is `a_j(p + l)` reduced into
`[-π, π]`, `a_j = K/K'`). -/
theorem exists_momentum_aliasLabel_eq (q : Site K) (m : Fin 4 → ℤ) (μ : Fin 4) :
    ∃ t : ℤ, momentum (aliasLabel K' q m) μ =
      (K : ℝ) / K' * shift (momentum q) m μ + t * (2 * Real.pi) := by
  set z : ℤ := (q μ).valMinAbs + K * m μ
  have hz : aliasLabel K' q m μ = (z : ZMod K') := rfl
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z
    (aliasLabel K' q m μ).valMinAbs K').1 (by rw [ZMod.coe_valMinAbs, hz])
  refine ⟨t, ?_⟩
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hK' : (K' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K')
  have hv : ((aliasLabel K' q m μ).valMinAbs : ℝ) = (q μ).valMinAbs + K * m μ + K' * t := by
    rw [show (aliasLabel K' q m μ).valMinAbs = z + K' * t by rw [← ht]; ring]
    push_cast [z]
    ring
  rw [momentum, hv, shift, momentum]
  field_simp

/-- **The momentum of an alias is at most its rescaled momentum**: `|θ_μ| ≤ (K/K') |p + 2πm|_μ`, the
momentum `θ ∈ [-π, π]^4` of the label being the representative of least modulus (the proof of
Supplement `S-lem:level-sums`: `|θ(l)| ≤ a_j |p + l|`). -/
theorem abs_momentum_aliasLabel_le (q : Site K) (m : Fin 4 → ℤ) (μ : Fin 4) :
    |momentum (aliasLabel K' q m) μ| ≤ (K : ℝ) / K' * |shift (momentum q) m μ| := by
  obtain ⟨t, ht⟩ := exists_momentum_aliasLabel_eq (K' := K') q m μ
  calc |momentum (aliasLabel K' q m) μ|
      ≤ |momentum (aliasLabel K' q m) μ - 2 * Real.pi * t| :=
        abs_le_abs_sub_mul_of_abs_le_half
          (by linarith [abs_momentum_le (aliasLabel K' q m) μ]) t
    _ = (K : ℝ) / K' * |shift (momentum q) m μ| := by
        rw [ht, add_sub_assoc, mul_comm (t : ℝ), sub_self, add_zero, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ K / K')]

/-- **The momentum of an alias is at least the rescaled coarse momentum**: for `K ∣ K'`,
`(K/K') |p_μ| ≤ |θ_μ|`, since `θ = (K/K')(p + 2πj)` for an integer vector `j` and `p ∈ [-π, π]^4`
(the proof of Supplement `S-lem:level-sums`: `|θ(l)| ≥ a_j |p|`). -/
theorem div_mul_abs_momentum_le_abs_momentum_aliasLabel (h : K ∣ K') (q : Site K)
    (m : Fin 4 → ℤ) (μ : Fin 4) :
    (K : ℝ) / K' * |momentum q μ| ≤ |momentum (aliasLabel K' q m) μ| := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨t, ht⟩ := exists_momentum_aliasLabel_eq (K' := K * d) q m μ
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hd : (d : ℝ) ≠ 0 := by
    have := NeZero.ne (K * d)
    exact Nat.cast_ne_zero.2 (right_ne_zero_of_mul this)
  have hθ : momentum (aliasLabel (K * d) q m) μ =
      (K : ℝ) / (K * d : ℕ) * (momentum q μ - 2 * Real.pi * ((-(m μ + d * t) : ℤ) : ℝ)) := by
    rw [ht, shift]
    push_cast
    field_simp
    ring
  have hp : |momentum q μ| ≤ 2 * Real.pi / 2 := by linarith [abs_momentum_le q μ]
  rw [hθ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) / (K * d : ℕ))]
  exact mul_le_mul_of_nonneg_left (abs_le_abs_sub_mul_of_abs_le_half hp _) (by positivity)

/-- `|θ|² ≤ (K/K')² |p + 2πm|²` (`abs_momentum_aliasLabel_le`). -/
theorem sum_momentum_aliasLabel_sq_le (q : Site K) (m : Fin 4 → ℤ) :
    ∑ μ, momentum (aliasLabel K' q m) μ ^ 2 ≤
      ((K : ℝ) / K') ^ 2 * ∑ μ, shift (momentum q) m μ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [← sq_abs, ← sq_abs (shift _ _ _), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_momentum_aliasLabel_le q m μ) 2

/-- `(K/K')² |p|² ≤ |θ|²` for `K ∣ K'` (`div_mul_abs_momentum_le_abs_momentum_aliasLabel`). -/
theorem sq_mul_sum_momentum_sq_le_sum_momentum_aliasLabel_sq (h : K ∣ K') (q : Site K)
    (m : Fin 4 → ℤ) :
    ((K : ℝ) / K') ^ 2 * ∑ μ, momentum q μ ^ 2 ≤ ∑ μ, momentum (aliasLabel K' q m) μ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [← sq_abs (momentum q μ), ← sq_abs (momentum (aliasLabel K' q m) μ), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (div_mul_abs_momentum_le_abs_momentum_aliasLabel h q m μ) 2

/-- **The plane wave of an alias on the finer lattice**: `e^{iθ_μ} = e^{i(K/K')(p + 2πm)_μ}`, the
momentum `θ` of the label being `(K/K')(p + 2πm)` modulo `2π`. -/
theorem exp_momentum_aliasLabel (q : Site K) (m : Fin 4 → ℤ) (μ : Fin 4) :
    Complex.exp (Complex.I * (momentum (aliasLabel K' q m) μ : ℝ)) =
      Complex.exp (Complex.I * ((K : ℝ) / K' * shift (momentum q) m μ : ℝ)) := by
  obtain ⟨t, ht⟩ := exists_momentum_aliasLabel_eq (K' := K') q m μ
  rw [ht, Complex.ofReal_add, mul_add, Complex.exp_add]
  push_cast
  rw [show Complex.I * (t * (2 * Real.pi)) = t * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

end AliasMomenta

/-- **The transform `V̌_i` of the field of the level `i`** (Supplement `S-lem:level-sums`,
`V_i = a_i Q_i H_k B`) for the plane wave `B = c e^{ip·y}` of the label `q` of `T^{(k)}`, on the
lattice `T^{(i)}` of the scales `S`:
`V̌_{i,μ}(θ) = |T^{(i)}| Σ_{l : θ(l) = θ} a_i u_i(a_i(p + l)) v^{(i)}_μ(a_i(p + l)) â_{*,μ}(l)`,
with `a_i = L^{-(k-i)}`, the symbols `u_i`, `v^{(i)}` of the average `Q_i` (upstream's `uk`,
`vs` for the ratio `L^i`), and the amplitudes `â_*` of the minimiser (`aliasMinimiser`) for
`2r + 1 = L^k`.  It is the transform of `a_i Q_i A_*` for the minimiser `A_*` on the fine lattice
(`Scales.levelField_eq_bondTransform`, `Scales.bondField_levelField` in `Core/AliasField.lean`),
which differs from `H_k B` by a gradient (implementation notes). -/
def levelField (S : Scales) (k i : ℕ) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ)
    (θ : Site (S.cellNum i)) (μ : Fin 4) : ℂ :=
  ((S.cellNum i : ℂ) ^ 4) * ∑ m ∈ box (Blocks.half S.L k) with aliasLabel (S.cellNum i) q m = θ,
    (((S.L : ℝ) ^ (k - i))⁻¹ * uk (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ • shift (momentum q) m) : ℝ) *
      vs (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m μ) *
      aliasMinimiser (Blocks.half S.L k) (momentum q) c m μ

/-- **The field of a level has no zero mode** (Supplement `S-lem:level-sums`, second assertion):
`V̌_i(0) = 0` for a momentum `p ≠ 0` of `T^{(k)}`, since no alias `q̃ + Km` of `q ≠ 0` is a
multiple of `K_i = L^{k-i}K`. -/
theorem levelField_zero (S : Scales) {k i : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) : levelField S k i q c 0 = 0 := by
  have hdvd := S.cellNum_dvd_cellNum hi hk
  ext μ
  rw [levelField, Pi.zero_apply, Finset.filter_false_of_mem, Finset.sum_empty, mul_zero]
  exact fun m _ ↦ aliasLabel_ne_zero hdvd hq m

/-! ### The curvature of the field of a level -/

/-- The spacing of the level `i` in the units of `T^{(k)}`: `|T^{(k)}|^{1/4} / |T^{(i)}|^{1/4} =
L^{-(k-i)} = a_i`. -/
theorem Scales.cellNum_div_cellNum (S : Scales) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k) :
    (S.cellNum k : ℝ) / S.cellNum i = ((S.L : ℝ) ^ (k - i))⁻¹ := by
  rw [← S.L_pow_sub_mul_cellNum hi hk, Nat.cast_mul, Nat.cast_pow, div_mul_cancel_right₀
    (Nat.cast_ne_zero.2 (NeZero.ne _))]

/-- The ratios of the levels: `a_i L^k = L^i`, `a_i = L^{-(k-i)}`. -/
theorem Scales.inv_L_pow_sub_mul_L_pow (S : Scales) {i k : ℕ} (hi : i ≤ k) :
    ((S.L : ℝ) ^ (k - i))⁻¹ * ((S.L ^ k : ℕ) : ℝ) = ((S.L ^ i : ℕ) : ℝ) := by
  have hL : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.L_pos.ne'
  push_cast
  rw [← Nat.sub_add_cancel hi, pow_add, Nat.add_sub_cancel]
  field_simp

/-- **The curvature of the field of a level** (Supplement `S-eq:plaquette-average` and "The level
`j`" in the proof of `S-lem:level-sums`): the transform of the curvature of `V_i = a_i Q_i A_*` is
`(dV_i)ˇ_{μν}(θ) = |T^{(i)}| Σ_{l : θ(l) = θ} a_i² P̂_{μν}(p + l) ĉ_{μν}(l)` with the factor
`P̂_{μν} = u_i v^{(i)}_μ v^{(i)}_ν` of the plaquette average, `a_i = L^{-(k-i)}`: on the alias `l`,
`v_μ(θ(l)) = v^{(i)}_μ(a_i(p + l)) a_i ∂_μ(p + l)` (`vs_mul_dsym`), and `ĉ(l)` is the curvature of
`â_*(l)` (`aliasCurvature_eq`).  The curvature amplitude `v_μ x_ν - v_ν x_μ` is
`curvatureVector (momentum θ) μ ν ⬝ᵥ x`. -/
theorem curvatureVector_dotProduct_levelField (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) (θ : Site (S.cellNum i))
    (μ ν : Fin 4) :
    curvatureVector (momentum θ) μ ν ⬝ᵥ levelField S k i q c θ =
      (S.cellNum i : ℂ) ^ 4 * ∑ m ∈ box (Blocks.half S.L k) with aliasLabel (S.cellNum i) q m = θ,
        ((((S.L : ℝ) ^ (k - i))⁻¹ ^ 2 *
            uk (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ • shift (momentum q) m) : ℝ) : ℂ) *
          (vs (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m μ) *
            vs (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m ν)) *
          aliasCurvature (Blocks.half S.L k) (momentum q) c m μ ν := by
  have hn : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have hN : S.L ^ k ≠ 0 := pow_ne_zero _ S.L_pos.ne'
  have hd1 (m : Fin 4 → ℤ) (ρ : Fin 4) :
      d1sym (momentum (aliasLabel (S.cellNum i) q m)) ρ =
        vs (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m ρ) *
          ((((S.L : ℝ) ^ (k - i))⁻¹ : ℝ) * dsym (S.L ^ k) (shift (momentum q) m) ρ) := by
    rw [vs_mul_dsym hn hN (S.inv_L_pow_sub_mul_L_pow hi), d1sym, exp_momentum_aliasLabel,
      S.cellNum_div_cellNum hi hk]
  simp only [curvatureVector_dotProduct, levelField, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨-, rfl⟩ := mem_filter.1 hm
  rw [hd1, hd1, aliasCurvature_eq, Blocks.two_half_add_one S.odd_L]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- **The curvature of the field of a level is at most the sum of the curvatures of its aliases**
(the proof of Supplement `S-lem:level-sums`, "The level `j`", by the triangle inequality):
`‖(dV_i)ˇ(θ)‖ ≤ |T^{(i)}| a_i² Σ_{l : θ(l) = θ} ‖ĉ(l)‖`, the factors `P̂_{μν}` of the plaquette
average having modulus at most one (`abs_uk_le_one`, `vs_norm_le_one`). -/
theorem sqrt_curvatureNormSq_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) (θ : Site (S.cellNum i)) :
    √(curvatureNormSq (momentum θ) (levelField S k i q c θ)) ≤
      (S.cellNum i : ℝ) ^ 4 * ((S.L : ℝ) ^ (k - i))⁻¹ ^ 2 *
        ∑ m ∈ box (Blocks.half S.L k) with aliasLabel (S.cellNum i) q m = θ,
          aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m := by
  set a : ℝ := ((S.L : ℝ) ^ (k - i))⁻¹
  set Kᵢ : ℝ := (S.cellNum i : ℝ)
  set r := Blocks.half S.L k
  set s := (box r).filter fun m ↦ aliasLabel (S.cellNum i) q m = θ
  have hn : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have ha : 0 ≤ a := by positivity
  -- the summands, indexed by the pairs `(μ, ν)`
  set z : (Fin 4 → ℤ) → Fin 4 × Fin 4 → ℂ := fun m x ↦ (S.cellNum i : ℂ) ^ 4 *
    (((a ^ 2 * uk (S.L ^ i) (a • shift (momentum q) m) : ℝ) : ℂ) *
      (vs (S.L ^ i) (a * shift (momentum q) m x.1) * vs (S.L ^ i) (a * shift (momentum q) m x.2)) *
      aliasCurvature r (momentum q) c m x.1 x.2)
  have hcurv : curvatureNormSq (momentum θ) (levelField S k i q c θ) =
      1 / 2 * ∑ x : Fin 4 × Fin 4, ‖∑ m ∈ s, z m x‖ ^ 2 := by
    rw [curvatureNormSq, wedgeNormSq, ← Fintype.sum_prod_type']
    refine congrArg (1 / 2 * ·) (sum_congr rfl fun x _ ↦ ?_)
    rw [← curvatureVector_dotProduct, curvatureVector_dotProduct_levelField S hi hk, mul_sum]
  have hz (m : Fin 4 → ℤ) (x : Fin 4 × Fin 4) :
      ‖z m x‖ ≤ Kᵢ ^ 4 * a ^ 2 * ‖aliasCurvature r (momentum q) c m x.1 x.2‖ := by
    have hu := abs_uk_le_one hn (a • shift (momentum q) m)
    have hv₁ := vs_norm_le_one _ hn (a * shift (momentum q) m x.1)
    have hv₂ := vs_norm_le_one _ hn (a * shift (momentum q) m x.2)
    simp only [z, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg ha]
    calc Kᵢ ^ 4 * (a ^ 2 * |uk (S.L ^ i) (a • shift (momentum q) m)| *
          (‖vs (S.L ^ i) (a * shift (momentum q) m x.1)‖ *
            ‖vs (S.L ^ i) (a * shift (momentum q) m x.2)‖) *
          ‖aliasCurvature r (momentum q) c m x.1 x.2‖)
        ≤ Kᵢ ^ 4 * (a ^ 2 * 1 * (1 * 1) * ‖aliasCurvature r (momentum q) c m x.1 x.2‖) := by
          gcongr
      _ = _ := by ring
  rw [hcurv, Real.sqrt_mul (by norm_num), mul_sum]
  calc √(1 / 2) * √(∑ x, ‖∑ m ∈ s, z m x‖ ^ 2)
      ≤ √(1 / 2) * ∑ m ∈ s, √(∑ x, ‖z m x‖ ^ 2) := by
        gcongr
        exact sqrt_sum_norm_sum_sq_le s z
    _ ≤ √(1 / 2) * ∑ m ∈ s,
          √(∑ x : Fin 4 × Fin 4,
            (Kᵢ ^ 4 * a ^ 2 * ‖aliasCurvature r (momentum q) c m x.1 x.2‖) ^ 2) := by
        gcongr with m _ x
        exact hz m x
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [mul_pow, ← mul_sum]
        rw [Real.sqrt_mul (by positivity), show (Kᵢ ^ 4) ^ 2 * (a ^ 2) ^ 2 = (Kᵢ ^ 4 * a ^ 2) ^ 2 by
          ring, Real.sqrt_sq (by positivity), aliasCurvatureNorm, Real.sqrt_mul (by norm_num),
          ← Fintype.sum_prod_type']
        ring

/-- **The weighted curvature sums of a level** (the proof of Supplement `S-lem:level-sums`, "The
level `j`"): for a weight `g ≥ 0` on the momenta of `T^{(i)}` with `g(θ(l)) ≤ G(l)` at every alias,
`Σ_θ g(θ)² ‖(dV_i)ˇ(θ)‖² ≤ |T^{(i)}|² a_i⁴ (Σ_l G(l) ‖ĉ(l)‖)²`, by
`sqrt_curvatureNormSq_levelField_le`, collecting the aliases with the same `θ`, and
`Σ_θ b_θ² ≤ (Σ_θ b_θ)²` for `b_θ ≥ 0`.  The weights `|θ|^α` and `|θ|⁻¹` give the two sums of the
source. -/
theorem sum_sq_mul_curvatureNormSq_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ)
    {g : Site (S.cellNum i) → ℝ} {G : (Fin 4 → ℤ) → ℝ} (hg : ∀ θ, 0 ≤ g θ)
    (hgG : ∀ m ∈ box (Blocks.half S.L k), g (aliasLabel (S.cellNum i) q m) ≤ G m) :
    ∑ θ, g θ ^ 2 * curvatureNormSq (momentum θ) (levelField S k i q c θ) ≤
      ((S.cellNum i : ℝ) ^ 4) ^ 2 * (((S.L : ℝ) ^ (k - i))⁻¹ ^ 2) ^ 2 *
        (∑ m ∈ box (Blocks.half S.L k),
          G m * aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m) ^ 2 := by
  set a : ℝ := ((S.L : ℝ) ^ (k - i))⁻¹
  set Kᵢ : ℝ := (S.cellNum i : ℝ)
  set r := Blocks.half S.L k
  set Y : (Fin 4 → ℤ) → ℝ := aliasCurvatureNorm r (momentum q) c
  have hY (m : Fin 4 → ℤ) : 0 ≤ Y m := aliasCurvatureNorm_nonneg _ _ _ _
  have hG (m : Fin 4 → ℤ) (hm : m ∈ box r) : 0 ≤ G m := (hg _).trans (hgG m hm)
  set b : Site (S.cellNum i) → ℝ := fun θ ↦
    Kᵢ ^ 4 * a ^ 2 * ∑ m ∈ box r with aliasLabel (S.cellNum i) q m = θ, G m * Y m
  have hb (θ : Site (S.cellNum i)) : 0 ≤ b θ :=
    mul_nonneg (by positivity : (0 : ℝ) ≤ Kᵢ ^ 4 * a ^ 2)
      (sum_nonneg fun m hm ↦ mul_nonneg (hG m (mem_filter.1 hm).1) (hY m))
  -- one momentum: `g(θ) ‖(dV_i)ˇ(θ)‖ ≤ b(θ)`
  have hθ (θ : Site (S.cellNum i)) :
      g θ ^ 2 * curvatureNormSq (momentum θ) (levelField S k i q c θ) ≤ b θ ^ 2 := by
    rw [← Real.sq_sqrt (curvatureNormSq_nonneg _ _), ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (hg θ) (Real.sqrt_nonneg _)) ?_ 2
    calc g θ * √(curvatureNormSq (momentum θ) (levelField S k i q c θ))
        ≤ g θ * (Kᵢ ^ 4 * a ^ 2 * ∑ m ∈ box r with aliasLabel (S.cellNum i) q m = θ, Y m) :=
          mul_le_mul_of_nonneg_left (sqrt_curvatureNormSq_levelField_le S hi hk q c θ) (hg θ)
      _ = Kᵢ ^ 4 * a ^ 2 *
            ∑ m ∈ box r with aliasLabel (S.cellNum i) q m = θ, g (aliasLabel _ q m) * Y m := by
          rw [mul_left_comm, mul_sum]
          congr 1
          refine sum_congr rfl fun m hm ↦ ?_
          rw [(mem_filter.1 hm).2]
      _ ≤ b θ := mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_right (hgG m (mem_filter.1 hm).1) (hY m)) (by positivity)
  calc ∑ θ, g θ ^ 2 * curvatureNormSq (momentum θ) (levelField S k i q c θ)
      ≤ ∑ θ, b θ ^ 2 := sum_le_sum fun θ _ ↦ hθ θ
    _ ≤ (∑ θ, b θ) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun θ _ ↦ hb θ
    _ = _ := by
        simp only [b, ← mul_sum]
        rw [sum_fiberwise_of_maps_to fun m _ ↦ mem_univ _]
        ring

/-- **The curvature of a level, against `|θ|^{2α}`** (the proof of Supplement `S-lem:level-sums`,
"The curvature of the average" and "The level `j`"): with `a_i = L^{-(k-i)}`,
`Σ_{θ ≠ 0} |θ|^{2α} ‖(dV_i)ˇ(θ)‖² ≤ |T^{(i)}|² a_i^{4+2α} (Σ_l |p + l|^α ‖ĉ(l)‖)²`.  The
curvature of `a_i Q_i A` is `a_i²` times an average of the curvature of `A`
(`S-eq:plaquette-average`), the alias `l` is seen at the momentum `θ(l)` with
`|θ(l)| ≤ a_i |p + l|`, and the aliases with the same `θ` are collected
(`sum_sq_mul_curvatureNormSq_levelField_le` with the weight `|θ|^α`). -/
theorem sum_rpow_mul_curvatureNormSq_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2) ^ α *
        curvatureNormSq (momentum θ) (levelField S k i q c θ) ≤
      ((S.cellNum i : ℝ) ^ 4) ^ 2 * (((S.L : ℝ) ^ (k - i))⁻¹) ^ (4 + 2 * α) *
        (∑ m ∈ box (Blocks.half S.L k), (∑ μ, shift (momentum q) m μ ^ 2) ^ (α / 2) *
          aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m) ^ 2 := by
  have hKa := S.cellNum_div_cellNum hi hk
  have ha : 0 < ((S.L : ℝ) ^ (k - i))⁻¹ := inv_pos.2 (pow_pos (Nat.cast_pos.2 S.L_pos) _)
  -- the weight `|θ|^α`, at most `a_i^α |p + l|^α` at the alias `l`
  have hgG (m : Fin 4 → ℤ) (_ : m ∈ box (Blocks.half S.L k)) :
      (∑ μ, momentum (aliasLabel (S.cellNum i) q m) μ ^ 2) ^ (α / 2) ≤
        ((S.L : ℝ) ^ (k - i))⁻¹ ^ α * (∑ μ, shift (momentum q) m μ ^ 2) ^ (α / 2) := by
    rw [← hKa] at ha ⊢
    refine (Real.rpow_le_rpow (by positivity) (sum_momentum_aliasLabel_sq_le q m)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le]
    congr 2
    push_cast
    ring
  have h := sum_sq_mul_curvatureNormSq_levelField_le S hi hk q c
    (fun θ ↦ by positivity : ∀ θ, 0 ≤ (∑ μ, momentum θ μ ^ 2) ^ (α / 2)) hgG
  generalize ((S.L : ℝ) ^ (k - i))⁻¹ = a at ha h ⊢
  have e : a ^ (4 + 2 * α) = (a ^ 2) ^ 2 * (a ^ α) ^ 2 := by
    rw [Real.rpow_add ha, mul_comm 2 α, Real.rpow_mul ha.le, Real.rpow_ofNat, Real.rpow_ofNat]
    ring
  calc ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2) ^ α *
        curvatureNormSq (momentum θ) (levelField S k i q c θ)
      = ∑ θ with θ ≠ 0, ((∑ μ, momentum θ μ ^ 2) ^ (α / 2)) ^ 2 *
          curvatureNormSq (momentum θ) (levelField S k i q c θ) := by
        refine sum_congr rfl fun θ _ ↦ ?_
        rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ α two_ne_zero]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun θ _ _ ↦
        mul_nonneg (sq_nonneg _) (curvatureNormSq_nonneg _ _)).trans h
    _ = _ := by
        simp only [mul_assoc, ← mul_sum]
        rw [e]
        ring

/-- **The curvature of a level, against `|θ|⁻²`** (the proof of Supplement `S-lem:level-sums`,
"The level `j`", "in the same way"): every momentum `θ(l)` of the field of the level `i` has
`|θ(l)| ≥ a_i |p|`, so that
`Σ_{θ ≠ 0} |θ|⁻² ‖(dV_i)ˇ(θ)‖² ≤ |T^{(i)}|² a_i² |p|⁻² (Σ_l ‖ĉ(l)‖)²`
(`sum_sq_mul_curvatureNormSq_levelField_le` with the weight `|θ|⁻¹`). -/
theorem sum_inv_mul_curvatureNormSq_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2)⁻¹ *
        curvatureNormSq (momentum θ) (levelField S k i q c θ) ≤
      ((S.cellNum i : ℝ) ^ 4) ^ 2 * (((S.L : ℝ) ^ (k - i))⁻¹) ^ 2 *
        (∑ μ, momentum q μ ^ 2)⁻¹ *
        (∑ m ∈ box (Blocks.half S.L k),
          aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m) ^ 2 := by
  have hKa := S.cellNum_div_cellNum hi hk
  have ha : 0 < ((S.L : ℝ) ^ (k - i))⁻¹ := inv_pos.2 (pow_pos (Nat.cast_pos.2 S.L_pos) _)
  have hs := sum_momentum_sq_pos hq
  have ht : 0 < √(∑ μ, momentum q μ ^ 2) := Real.sqrt_pos.2 hs
  -- the weight `|θ|⁻¹`, at most `a_i⁻¹ |p|⁻¹` at every alias
  have hgG (m : Fin 4 → ℤ) (_ : m ∈ box (Blocks.half S.L k)) :
      (√(∑ μ, momentum (aliasLabel (S.cellNum i) q m) μ ^ 2))⁻¹ ≤
        (((S.L : ℝ) ^ (k - i))⁻¹)⁻¹ * (√(∑ μ, momentum q μ ^ 2))⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _), ← hKa]
    exact Real.sqrt_le_sqrt
      (sq_mul_sum_momentum_sq_le_sum_momentum_aliasLabel_sq (S.cellNum_dvd_cellNum hi hk) q m)
  have h := sum_sq_mul_curvatureNormSq_levelField_le S hi hk q c
    (fun θ ↦ by positivity : ∀ θ, 0 ≤ (√(∑ μ, momentum θ μ ^ 2))⁻¹) hgG
  rw [show (∑ μ, momentum q μ ^ 2)⁻¹ = ((√(∑ μ, momentum q μ ^ 2)) ^ 2)⁻¹ by
    rw [Real.sq_sqrt hs.le]]
  generalize ((S.L : ℝ) ^ (k - i))⁻¹ = a at ha h ⊢
  generalize √(∑ μ, momentum q μ ^ 2) = t at ht h ⊢
  calc ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2)⁻¹ *
        curvatureNormSq (momentum θ) (levelField S k i q c θ)
      = ∑ θ with θ ≠ 0, ((√(∑ μ, momentum θ μ ^ 2))⁻¹) ^ 2 *
          curvatureNormSq (momentum θ) (levelField S k i q c θ) := by
        refine sum_congr rfl fun θ _ ↦ ?_
        rw [inv_pow, Real.sq_sqrt (by positivity)]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun θ _ _ ↦
        mul_nonneg (sq_nonneg _) (curvatureNormSq_nonneg _ _)).trans h
    _ = _ := by
        simp only [mul_assoc, ← mul_sum]
        field_simp

/-! ### The sum over the levels -/

/-- **The form of one level** (the proof of Supplement `S-lem:level-sums`, "The sum", one level
`i`, `n = k - i`): `|R_i(V_i)| ≤ π²/4 |T^{(k)}| (C_R C(α)² L^{-2αn} + ε C(0)² L^{2n} |p|⁻²) ‖B̂‖²`,
from `S-eq:level-curvature-bound` (`IsLevelSymbol.norm_symbolForm_le_of_sum_le`), the curvature
sums of the level and `S-eq:alias-summability`, with `|T^{(i)}| = L^{4n} |T^{(k)}|`. -/
theorem norm_symbolForm_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k)
    {r : Site (S.cellNum i) → Matrix (Fin 4) (Fin 4) ℂ} {α CR ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hCR : 0 ≤ CR) (hε : 0 ≤ ε) (hr : IsLevelSymbol r α CR ε) {q : Site (S.cellNum k)}
    (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ‖symbolForm r (levelField S k i q c)‖ ≤ Real.pi ^ 2 / 4 * (S.cellNum k : ℝ) ^ 4 *
      (CR * aliasConst α ^ 2 * ((S.L : ℝ) ^ (-(2 * α))) ^ (k - i) +
        ε * aliasConst 0 ^ 2 * ((S.L : ℝ) ^ 2) ^ (k - i) / ∑ μ, momentum q μ ^ 2) * nsq c := by
  set K : ℝ := (S.cellNum k : ℝ)
  set Kᵢ : ℝ := (S.cellNum i : ℝ)
  set L : ℝ := (S.L : ℝ)
  set a : ℝ := (L ^ (k - i))⁻¹
  set s : ℝ := ∑ μ, momentum q μ ^ 2
  set X := ∑ m ∈ box (Blocks.half S.L k), (∑ μ, shift (momentum q) m μ ^ 2) ^ (α / 2) *
    aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m
  set X₀ := ∑ m ∈ box (Blocks.half S.L k), aliasCurvatureNorm (Blocks.half S.L k) (momentum q) c m
  have hL : 0 < L := Nat.cast_pos.2 S.L_pos
  have hK : 0 < K := Nat.cast_pos.2 (NeZero.pos _)
  have hKᵢ : Kᵢ = L ^ (k - i) * K := by
    simp only [Kᵢ, K, L]
    exact_mod_cast (S.L_pow_sub_mul_cellNum hi hk).symm
  have hs : 0 ≤ s := by positivity
  have hp : ∀ μ, |momentum q μ| ≤ Real.pi := abs_momentum_le q
  have hp0 : momentum q ≠ 0 := fun h ↦ hq (momentum_eq_zero_iff.1 h)
  have hX₀ : 0 ≤ X := sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hX : X ≤ aliasConst α * Real.sqrt (nsq c) :=
    sum_rpow_mul_aliasCurvatureNorm_le _ hα₀ hα₁ hp hp0 c
  have hY₀ : 0 ≤ X₀ := sum_nonneg fun m _ ↦ Real.sqrt_nonneg _
  have hY : X₀ ≤ aliasConst 0 * Real.sqrt (nsq c) := by
    simpa using sum_rpow_mul_aliasCurvatureNorm_le (Blocks.half S.L k) le_rfl one_pos hp hp0 c
  have hX2 : X ^ 2 ≤ aliasConst α ^ 2 * nsq c := by
    calc X ^ 2 ≤ (aliasConst α * Real.sqrt (nsq c)) ^ 2 := pow_le_pow_left₀ hX₀ hX 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]
  have hY2 : X₀ ^ 2 ≤ aliasConst 0 ^ 2 * nsq c := by
    calc X₀ ^ 2 ≤ (aliasConst 0 * Real.sqrt (nsq c)) ^ 2 := pow_le_pow_left₀ hY₀ hY 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]
  -- the volumes and the spacings: `|T^{(i)}| a_i^{4+2α} = |T^{(k)}| L^{-2αn}` and
  -- `|T^{(i)}| a_i² = |T^{(k)}| L^{2n}`
  have ha : 0 < a := by positivity
  have hvol₁ :
      (Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ (4 + 2 * α) = K ^ 4 * (L ^ (-(2 * α))) ^ (k - i) := by
    have e₁ : a ^ (2 * α) = (L ^ (-(2 * α))) ^ (k - i) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hL.le,
        ← Real.rpow_mul_natCast hL.le, neg_mul, Real.rpow_neg hL.le, mul_comm]
    have e₂ : a ^ (4 + 2 * α) = a ^ 4 * a ^ (2 * α) := by
      rw [Real.rpow_add ha]
      norm_cast
    rw [e₂, e₁, hKᵢ]
    simp only [a]
    field_simp
  have hvol₂ : (Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ 2 = K ^ 4 * (L ^ 2) ^ (k - i) := by
    rw [hKᵢ]
    simp only [a]
    field_simp
    ring
  refine (hr.norm_symbolForm_le_of_sum_le hCR hε
    (sum_rpow_mul_curvatureNormSq_levelField_le S hi hk q c hα₀)
    (sum_inv_mul_curvatureNormSq_levelField_le S hi hk hq c)).trans ?_
  calc Real.pi ^ 2 / 4 * (Kᵢ ^ 4)⁻¹ * (CR * ((Kᵢ ^ 4) ^ 2 * a ^ (4 + 2 * α) * X ^ 2) +
        ε * ((Kᵢ ^ 4) ^ 2 * a ^ 2 * s⁻¹ * X₀ ^ 2))
      = Real.pi ^ 2 / 4 * (CR * ((Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ (4 + 2 * α)) * X ^ 2 +
          ε * ((Kᵢ ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * a ^ 2) * s⁻¹ * X₀ ^ 2) := by ring
    _ = Real.pi ^ 2 / 4 * K ^ 4 * (CR * (L ^ (-(2 * α))) ^ (k - i) * X ^ 2 +
          ε * (L ^ 2) ^ (k - i) * s⁻¹ * X₀ ^ 2) := by rw [hvol₁, hvol₂]; ring
    _ ≤ Real.pi ^ 2 / 4 * K ^ 4 * (CR * (L ^ (-(2 * α))) ^ (k - i) * (aliasConst α ^ 2 * nsq c) +
          ε * (L ^ 2) ^ (k - i) * s⁻¹ * (aliasConst 0 ^ 2 * nsq c)) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- `Σ_{j<k} x^{k-1-j} ≤ (1 - x)⁻¹` for `0 ≤ x < 1`: the sum over the levels `j + 1 ≤ k` of a
geometric factor in their depth `k - (j + 1)`. -/
theorem sum_fin_pow_sub_le_of_lt_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (k : ℕ) :
    ∑ j : Fin k, x ^ (k - (j + 1)) ≤ (1 - x)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ (k - (j + 1))) k]
  have h := sum_range_reflect (fun j ↦ x ^ j) k
  simp only [Nat.sub_sub, add_comm 1] at h
  rw [h, range_eq_Ico]
  simpa using geom_sum_Ico_le_of_lt_one hx₀ hx₁ (m := 0) (n := k)

/-- `Σ_{j<k} x^{k-1-j} ≤ x^k (1 - x⁻¹)⁻¹` for `x > 1`. -/
theorem sum_fin_pow_sub_le_of_one_lt {x : ℝ} (hx : 1 < x) (k : ℕ) :
    ∑ j : Fin k, x ^ (k - (j + 1)) ≤ x ^ k * (1 - x⁻¹)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ (k - (j + 1))) k]
  have h := sum_range_reflect (fun j ↦ x ^ j) k
  simp only [Nat.sub_sub, add_comm 1] at h
  rw [h, geom_sum_eq hx.ne']
  have hx₀ : 0 < x - 1 := sub_pos.2 hx
  have hxk : 0 < x ^ k := pow_pos (by linarith) k
  rw [div_le_iff₀ hx₀, show 1 - x⁻¹ = (x - 1) / x by field_simp, inv_div]
  rw [mul_assoc, div_mul_cancel₀ _ hx₀.ne']
  nlinarith

/-- **The sums over the levels** (Supplement `S-lem:level-sums`, `S-eq:level-sums`): for symbols
`r_{j+1}` of the levels `j + 1 ≤ k` with the relations `S-eq:level-symbols`
(`IsLevelSymbol`, `α ∈ (0, 1)`, `C_R, ε ≥ 0`) and the fields `V_{j+1}` of the plane wave
`c e^{ip·y}`, `p ≠ 0`, of `T^{(k)}` (`levelField`),
`|Σ_j R_{j+1}(V_{j+1})| ≤ |T^{(k)}| (π² C(α)² C_R / (4(1 - L^{-2α})) +
  π² C(0)² L^{2k} ε / (4(1 - L^{-2}) |p|²)) ‖B̂‖²`.
The levels are indexed by `j < k`, the level `j + 1`.  The source states the lemma for
`α ∈ (0, 1/2]`; the proof gives it for `α ∈ (0, 1)`, the range of `S-eq:alias-summability`. -/
theorem norm_sum_symbolForm_levelField_le (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k)
    (r : ∀ j : Fin k, Site (S.cellNum (j + 1)) → Matrix (Fin 4) (Fin 4) ℂ) {α CR ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hCR : 0 ≤ CR) (hε : 0 ≤ ε)
    (hr : ∀ j, IsLevelSymbol (r j) α CR ε) {q : Site (S.cellNum k)} (hq : q ≠ 0)
    (c : Fin 4 → ℂ) :
    ‖∑ j : Fin k, symbolForm (r j) (levelField S k (j + 1) q c)‖ ≤
      (S.cellNum k : ℝ) ^ 4 * (Real.pi ^ 2 * aliasConst α ^ 2 * CR /
          (4 * (1 - (S.L : ℝ) ^ (-(2 * α)))) +
        (S.L : ℝ) ^ (2 * k) * (Real.pi ^ 2 * aliasConst 0 ^ 2 * ε /
          (4 * (1 - ((S.L : ℝ) ^ 2)⁻¹))) / ∑ μ, momentum q μ ^ 2) * nsq c := by
  set L : ℝ := (S.L : ℝ)
  set K : ℝ := (S.cellNum k : ℝ)
  set s : ℝ := ∑ μ, momentum q μ ^ 2
  set ρ : ℝ := L ^ (-(2 * α))
  have hL : 1 < L := by simp only [L]; exact_mod_cast (by have := S.three_le_L; omega : 1 < S.L)
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hL₂ : 1 < L ^ 2 := one_lt_pow₀ hL two_ne_zero
  have hs : 0 < s := sum_momentum_sq_pos hq
  have hc := nsq_nonneg c
  have hlevel (j : Fin k) := norm_symbolForm_levelField_le S (Nat.succ_le_of_lt j.is_lt) hk
    hα₀.le hα₁ hCR hε (hr j) hq c
  have hg₁ := sum_fin_pow_sub_le_of_lt_one hρ₀ hρ₁ k
  have hg₂ := sum_fin_pow_sub_le_of_one_lt hL₂ k
  rw [← pow_mul] at hg₂
  have hπ := Real.pi_pos
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hlevel j).trans ?_)
  simp only [← sum_mul, ← mul_sum, sum_add_distrib, ← sum_div]
  calc Real.pi ^ 2 / 4 * K ^ 4 * (CR * aliasConst α ^ 2 * ∑ j : Fin k, ρ ^ (k - (j + 1)) +
        ε * aliasConst 0 ^ 2 * (∑ j : Fin k, (L ^ 2) ^ (k - (j + 1))) / s) * nsq c
      ≤ Real.pi ^ 2 / 4 * K ^ 4 * (CR * aliasConst α ^ 2 * (1 - ρ)⁻¹ +
        ε * aliasConst 0 ^ 2 * (L ^ (2 * k) * (1 - (L ^ 2)⁻¹)⁻¹) / s) * nsq c := by
        gcongr
    _ = _ := by
        field_simp

end CoreLean.WilsonLoop
