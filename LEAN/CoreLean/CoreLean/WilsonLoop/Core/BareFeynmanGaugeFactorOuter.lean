module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorBounds
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorContDiff
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeVanishing
public import CoreLean.WilsonLoop.Core.LaplacianSymbolJetBounds
public import CoreLean.WilsonLoop.Core.MomentumRegions
public import CoreLean.WilsonLoop.Core.OneLoopSymbolJets
public import CoreLean.WilsonLoop.Core.VertexSymbolsJetBounds

/-!
# The integrand of the factor of the Feynman gauge determinant on the outer region

Supplement `S-prop:bare-polarisation`, Step 3: "In the outer region `a' ≥ a/2` … `|θ₁(ℓ, tξ)| ≤
C a⁻⁴`, `|∂_ξ θ₁(ℓ, tξ)| ≤ C a⁻⁵` for `t ∈ [0, 1]`, because the three pieces … are bounded by
`C a⁻⁴`, `C a⁻³`, and `C (a + a') a⁻⁶ a'` and a derivative in `ξ` costs at most one factor `a⁻¹`".

On the outer region `c |ξ| < |ℓ|`, `c > 1`, of the Brillouin zone (`outerPairs`) the distances
`a = d(ℓ)`, `a' = d(ℓ ± ξ)` are all comparable to `|ℓ|`, and so are the weights `a + a'` of the
vertices which vanish at zero momenta.  The degrees of Step 2 then count powers of `|ℓ|`: the
vertices of first order of `S_D 𝒲` have the degree `-1`, its vertex of second order the degree
`-2`, and each derivative in `ξ` costs one factor `|ℓ|⁻¹` (`IsBigOJet` with the cost `|ℓ|⁻¹`).  The
integrand of the factor then has jet bounds with the weight `|ℓ|⁻²`
(`isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer`, from
`isBigOJet_oneLoopSymbol_one`), in particular `‖D³_ξ 𝓜(ℓ, ξ)‖ ≤ C |ℓ|⁻⁵`.

The degrees are counted with `VertexSymbols.HasJetBounds`: a family of vertex symbols has the
degree `d` on the outer region when it has the jet bounds with the weight `|ℓ|^d` and the cost
`|ℓ|⁻¹`, that is, its symbol at `0`, its vertices of first order and its vertex of second order
have the degrees `d`, `d - 1` and `d - 2`, each derivative in `ξ` lowering the degree by one.  The
degrees add under the composition of the symbols and change sign under their inversion.  The
differences `D`, `Dᵀ` have the degree `1` and the Hessian `𝐇` the degree `2`, because they are
smooth and vanish at zero momenta to these orders (`VertexSymbols.IsContDiff.hasJetBounds`); the
propagators `s⁻¹` have the degree `-2`, because `s ≥ (4/π²) d(ℓ + kξ)²` is comparable to `|ℓ|²`.
So the factor `(Dᵀ D)⁻¹ (Dᵀ D)⁻¹ Dᵀ 𝐇_S D + 1` has the degree `-2 - 2 + 1 + 2 + 1 = 0`.  The
identities `𝐇₀ D₀ = 0`, `D₀ᵀ 𝐇₀ = 0`, which lower the degree of the singularities at
`p' ∈ {0, ±p}` on the inner region, are not used here.

The outer region `outerPairs` is defined in `Core/MomentumRegions.lean`, the orders of vanishing
of the symbols of `D`, `Dᵀ`, `𝐇` are in `Core/BareFeynmanGaugeVanishing.lean`, and the jet bounds
of the symbol of the lattice Laplacian in `Core/LaplacianSymbolJetBounds.lean`.

## Main statements

* `VertexSymbols.IsContDiffOff.contDiffAt_toContinuousLinearMap_s₁` and its twins: vertex symbols
  smooth off `2πℤ⁴` are `C^n` in the external momentum off the singular points, in operator norm.
* `isBigOJet_Del0_smul_one_outer`, `isBigOJet_inv_Del0_smul_one_outer`: `s · 1` and the
  propagator `s⁻¹ · 1` have the degrees `2` and `-2` on the outer region.
* `hasJetBounds_bareCovariantDerivativeSymbols_outer`,
  `hasJetBounds_bareAdjointCovariantDerivativeSymbols_outer`,
  `hasJetBounds_bareLevelHessianSymbols_outer`: the degrees `1`, `1`, `2` of `D`, `Dᵀ`, `𝐇`;
  `hasJetBounds_bareGhostSymbols_outer`, `hasJetBounds_bareGhostInverseSymbols_outer`,
  `hasJetBounds_bareOneSubCosetRangeProjSymbols_outer`,
  `hasJetBounds_bareCosetFeynmanOperatorSymbols_outer`,
  `hasJetBounds_bareCosetFeynmanInverseSymbols_outer`,
  `hasJetBounds_bareSchurInternalLineSymbols_outer`, `hasJetBounds_bareSchurHessianSymbols_outer`:
  the degrees `2`, `-2`, `0`, `2`, `-2`, `0`, `2` of `Dᵀ D`, `(Dᵀ D)⁻¹`, `Π`, `h_⊥`, `h_⊥⁻¹`,
  `Π h_⊥⁻¹ Π 𝐇`, `𝐇_S`.
* `hasJetBounds_bareFeynmanGaugeFactorSymbols_outer`: the factor `1 + S_D 𝒲` has the degree `0`.
* `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`,
  `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁'_outer`,
  `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₂_outer`: the bounds of the derivatives
  in `ξ` of the vertices of `S_D 𝒲` on the outer region.
* `isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer` and its twins: the jet bounds of the vertices.
* `isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer`: the jet bounds of the integrand of
  the factor, with the weight `|ℓ|⁻²` and the cost `|ℓ|⁻¹`.

## Implementation notes

The sums and differences of the symbols go through `hasJetBounds_cells_add`,
`hasJetBounds_cells_sub`, `hasJetBounds_cells_withSymbolZero`, with their summands stated first
(`have`) in the instances of the definitions: see the implementation notes of
`Core/BareFeynmanGaugeFactorBounds.lean`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3).
-/

@[expose] public section

open Asymptotics Filter Set EuclideanSpace CoreLean.MomentumSymbols
open scoped Real Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The smoothness of the vertices off the singular points -/

namespace VertexSymbols.IsContDiffOff

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {D : Type*} [Fintype D]
  {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D (G.lieCSubmodule hG)} {n : ℕ}
  (hσ : σ.IsContDiffOff n (cubicLattice (Fin 4) π)) {ℓ η : EuclideanSpace ℝ (Fin 4)}
include hσ

/-- **The vertex `s₁(ℓ, ·)` is `C^n` in the external momentum** at `η`, in operator norm, for
symbols smooth off `2πℤ⁴` and `ℓ, ℓ + η ∉ 2πℤ⁴`: the weak smoothness of the symbols in
`(p', p)` (`VertexSymbols.IsContDiffOff`) along `p ↦ (ℓ, p)`, into the finite-dimensional space
of the operators. -/
theorem contDiffAt_toContinuousLinearMap_s₁ (hℓ : 0 < momentumDist ℓ)
    (hℓη : 0 < momentumDist (ℓ + η)) (ν : Fin 4) (X : LieSpace hG) :
    ContDiffAt ℝ n (fun p ↦ LinearMap.toContinuousLinearMap (σ.s₁ ℓ p ν X)) η :=
  (((hσ.weaklyContDiffAt_s₁ ν X ℓ η (momentumDist_pos_iff.1 hℓ)
    (momentumDist_pos_iff.1 hℓη)).comp_contDiffAt_of_eq (g := fun p ↦ (ℓ, p))
      (contDiffAt_const.prodMk contDiffAt_id) rfl).map
        LinearMap.toContinuousLinearMap.toLinearMap).contDiffAt

/-- **The vertex `s₁'(ℓ + ·, ·)` is `C^n` in the external momentum** at `η`, for symbols smooth
off `2πℤ⁴` and `ℓ, ℓ + η ∉ 2πℤ⁴`. -/
theorem contDiffAt_toContinuousLinearMap_s₁' (hℓ : 0 < momentumDist ℓ)
    (hℓη : 0 < momentumDist (ℓ + η)) (μ : Fin 4) (X : LieSpace hG) :
    ContDiffAt ℝ n (fun p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (ℓ + p) p μ X)) η :=
  (((hσ.weaklyContDiffAt_s₁' μ X (ℓ + η) η (momentumDist_pos_iff.1 hℓη)
    (by rw [add_sub_cancel_right]; exact momentumDist_pos_iff.1 hℓ)).comp_contDiffAt_of_eq
      (g := fun p ↦ (ℓ + p, p)) ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_id)
        rfl).map LinearMap.toContinuousLinearMap.toLinearMap).contDiffAt

/-- **The vertex `s₂(ℓ, ·)` is `C^n` in the external momentum** at `η`, for symbols smooth off
`2πℤ⁴` and `ℓ, ℓ ± η ∉ 2πℤ⁴`. -/
theorem contDiffAt_toContinuousLinearMap_s₂ (hℓ : 0 < momentumDist ℓ)
    (hℓη : 0 < momentumDist (ℓ + η)) (hℓη' : 0 < momentumDist (ℓ - η)) (μ ν : Fin 4)
    (X : LieSpace hG) :
    ContDiffAt ℝ n (fun p ↦ LinearMap.toContinuousLinearMap (σ.s₂ ℓ p μ ν X)) η :=
  (((hσ.weaklyContDiffAt_s₂ μ ν X ℓ η (momentumDist_pos_iff.1 hℓ) (momentumDist_pos_iff.1 hℓη)
    (momentumDist_pos_iff.1 hℓη')).comp_contDiffAt_of_eq (g := fun p ↦ (ℓ, p))
      (contDiffAt_const.prodMk contDiffAt_id) rfl).map
        LinearMap.toContinuousLinearMap.toLinearMap).contDiffAt

end VertexSymbols.IsContDiffOff

/-! ### The degrees of the factors on the outer region -/

section Degrees

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 1 < c) (n : ℕ)

section Scalar

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {k : ℤ}
include hc

/-- **The lattice Laplacian `s · 1` has the degree `2` on the outer region.** -/
theorem isBigOJet_Del0_smul_one_outer :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap
        ((Del0 (x.1 + k • p).ofLp : ℂ) • (1 : Module.End ℂ W)))
      Prod.snd (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have h := (isBigOJet_Del0_add_zsmul (n := n) (isBigO_fst_outerPairs c)
    (eventually_fst_ne_zero_outerPairs (zero_le_one.trans hc.le)) (isBigO_snd_outerPairs hc.le)
    k).smul_const (LinearMap.toContinuousLinearMap (1 : Module.End ℂ W))
  simpa only [map_smul, zpow_ofNat] using h

/-- **The propagator `s⁻¹ · 1` has the degree `-2` on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 2: "`s ≥ (4/π²) a²`"): the inverse of the lattice Laplacian
(`IsBigOJet.inv`), which is bounded below by `d(ℓ + kξ)²`, comparable to `|ℓ|²`
(`isBigO_norm_fst_momentumDist_outerPairs`). -/
theorem isBigOJet_inv_Del0_smul_one_outer (hk : k ∈ Icc (-1 : ℤ) 1) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap
        ((Del0 (x.1 + k • p).ofLp : ℂ)⁻¹ • (1 : Module.End ℂ W)))
      Prod.snd (fun x ↦ ‖x.1‖ ^ (-2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have hk' : |k| ≤ 1 := abs_le.2 hk
  have hc₁ : (1 : ℝ) ≤ c := hc.le
  have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) in 𝓟 (outerPairs c),
      (Del0 (x.1 + k • x.2).ofLp : ℂ) ≠ 0 := eventually_principal.2 fun x hx ↦
    Complex.ofReal_ne_zero.2 (Del0_ofLp_pos
      (momentumDist_add_zsmul_pos_of_mem_outerPairs hc₁ hx hk')).ne'
  have hinv : (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (Del0 (x.1 + k • x.2).ofLp : ℂ)⁻¹) =O[𝓟 (outerPairs c)] fun x ↦ (‖x.1‖ ^ 2)⁻¹ := by
    have h₁ : (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        (Del0 (x.1 + k • x.2).ofLp : ℂ)⁻¹) =O[𝓟 (outerPairs c)]
        fun x ↦ (momentumDist (x.1 + k • x.2) ^ 2)⁻¹ :=
      IsBigO.of_bound (π ^ 2 / 4) <| Eventually.of_forall fun x ↦ by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Del0_nonneg _),
          Real.norm_of_nonneg (by positivity)]
        exact inv_Del0_ofLp_le _
    refine h₁.trans (((isBigO_norm_fst_momentumDist_outerPairs hc hk').pow 2).inv_rev ?_)
    exact (eventually_fst_ne_zero_outerPairs (zero_le_one.trans hc₁)).mono fun x hx h ↦
      absurd (pow_eq_zero_iff two_ne_zero |>.1 h) (norm_ne_zero_iff.2 hx)
  have h := ((isBigOJet_Del0_add_zsmul (n := n) (isBigO_fst_outerPairs c)
    (eventually_fst_ne_zero_outerPairs (zero_le_one.trans hc₁)) (isBigO_snd_outerPairs hc₁)
    k).inv hpos hinv).smul_const (LinearMap.toContinuousLinearMap (1 : Module.End ℂ W))
  simpa only [map_smul, zpow_neg, zpow_ofNat] using h

end Scalar

include hc

omit hc in
/-- The weight `|ℓ|⁰` of the constant symbols is bounded below. -/
private theorem isBigO_one_norm_fst_zpow_zero_outerPairs (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ))
      =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖ ^ (0 : ℤ) := by
  simp only [zpow_zero]
  exact isBigO_refl _ _

/-- **Smooth symbols which vanish at zero momenta have their degree on the outer region**
(`VertexSymbols.IsContDiff.hasJetBounds`). -/
private theorem hasJetBounds_outer_of_isContDiff {D D' : Type*} [Fintype D] [Fintype D']
    {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hσ : σ.IsContDiff ⊤) {d : ℕ} (h : σ.VanishesToOrder d) :
    σ.HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd (fun x ↦ ‖x.1‖ ^ (d : ℤ))
      fun x ↦ ‖x.1‖⁻¹ := by
  simpa only [zpow_natCast] using hσ.hasJetBounds (n := n) le_top le_top h
    (isBigO_fst_outerPairs c) (eventually_fst_ne_zero_outerPairs (zero_le_one.trans hc.le))
    (isBigO_snd_outerPairs hc.le)

/-- **`D` has the degree `1` on the outer region** (Supplement `S-prop:bare-polarisation`, Step 2:
"`|D₀| ≤ a`", "`D₁` contains no difference"). -/
theorem hasJetBounds_bareCovariantDerivativeSymbols_outer :
    (bareCovariantDerivativeSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (1 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  simpa only [Nat.cast_one] using hasJetBounds_outer_of_isContDiff hG hc n (d := 1)
    (isContDiff_bareCovariantDerivativeSymbols hG)
    (vanishesToOrder_bareCovariantDerivativeSymbols hG)

/-- **`Dᵀ` has the degree `1` on the outer region.** -/
theorem hasJetBounds_bareAdjointCovariantDerivativeSymbols_outer :
    (bareAdjointCovariantDerivativeSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst
      Prod.snd (fun x ↦ ‖x.1‖ ^ (1 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  simpa only [Nat.cast_one] using hasJetBounds_outer_of_isContDiff hG hc n (d := 1)
    (isContDiff_bareAdjointCovariantDerivativeSymbols hG)
    (vanishesToOrder_bareAdjointCovariantDerivativeSymbols hG)

/-- **`𝐇` has the degree `2` on the outer region** (Supplement `S-prop:bare-polarisation`, Step 2:
"`|𝐇₂| ≤ C`", "`|𝐇₁| ≤ C(a + a')`, because `𝐇₁` is a trigonometric polynomial which vanishes at
zero momenta"): its symbols vanish to the order `2` at zero momenta
(`vanishesToOrder_bareLevelHessianSymbols`). -/
theorem hasJetBounds_bareLevelHessianSymbols_outer :
    (bareLevelHessianSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  simpa only [Nat.cast_ofNat] using hasJetBounds_outer_of_isContDiff hG hc n (d := 2)
    (isContDiff_bareLevelHessianSymbols hG) (vanishesToOrder_bareLevelHessianSymbols hG)

/-- **`Dᵀ D` has the degree `2` on the outer region**: the composite, with the symbol `s · 1` at
`0`. -/
theorem hasJetBounds_bareGhostSymbols_outer :
    (bareGhostSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  rw [bareGhostSymbols]
  exact ((hasJetBounds_bareAdjointCovariantDerivativeSymbols_outer hG hc n).comp_zpow
    (eventually_norm_fst_ne_zero_outerPairs (zero_le_one.trans hc.le))
    (hasJetBounds_bareCovariantDerivativeSymbols_outer hG hc n)
    (by norm_num)).withSymbolZero fun _ _ ↦ isBigOJet_Del0_smul_one_outer hc n

/-- **`(Dᵀ D)⁻¹` has the degree `-2` on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 2: `|(DᵀD)₁| ≤ C(a + a')` between two propagators). -/
theorem hasJetBounds_bareGhostInverseSymbols_outer :
    (bareGhostInverseSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (-2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  rw [bareGhostInverseSymbols]
  exact (hasJetBounds_bareGhostSymbols_outer hG hc n).inverse_zpow
    (eventually_norm_fst_ne_zero_outerPairs (zero_le_one.trans hc.le))
    fun _ hk ↦ isBigOJet_inv_Del0_smul_one_outer hc n hk

/-- **`Π = 1 - D (Dᵀ D)⁻¹ Dᵀ` has the degree `0` on the outer region.** -/
theorem hasJetBounds_bareOneSubCosetRangeProjSymbols_outer :
    (bareOneSubCosetRangeProjSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (0 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have hr := eventually_norm_fst_ne_zero_outerPairs (ι := Fin 4) (zero_le_one.trans hc.le)
  rw [bareOneSubCosetRangeProjSymbols]
  exact hasJetBounds_cells_sub
    (VertexSymbols.hasJetBounds_const_const 1 (isBigO_one_norm_fst_zpow_zero_outerPairs c))
    ((hasJetBounds_bareCovariantDerivativeSymbols_outer hG hc n).comp_zpow hr
      ((hasJetBounds_bareGhostInverseSymbols_outer hG hc n).comp_zpow hr
        (hasJetBounds_bareAdjointCovariantDerivativeSymbols_outer hG hc n) rfl) (by norm_num))

/-- **`h_⊥ = Π 𝐇 Π + D Dᵀ` has the degree `2` on the outer region**, with the symbol `s · 1` at
`0`. -/
theorem hasJetBounds_bareCosetFeynmanOperatorSymbols_outer :
    (bareCosetFeynmanOperatorSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have hr := eventually_norm_fst_ne_zero_outerPairs (ι := Fin 4) (zero_le_one.trans hc.le)
  have hR := hasJetBounds_bareOneSubCosetRangeProjSymbols_outer hG hc n
  rw [bareCosetFeynmanOperatorSymbols]
  have h₁ : ((bareOneSubCosetRangeProjSymbols hG).comp ((bareLevelHessianSymbols hG).comp
      (bareOneSubCosetRangeProjSymbols hG))).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ :=
    hR.comp_zpow hr ((hasJetBounds_bareLevelHessianSymbols_outer hG hc n).comp_zpow hr hR rfl)
      (by norm_num)
  have h₂ : ((bareCovariantDerivativeSymbols hG).comp
      (bareAdjointCovariantDerivativeSymbols hG)).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst
      Prod.snd (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ :=
    (hasJetBounds_bareCovariantDerivativeSymbols_outer hG hc n).comp_zpow hr
      (hasJetBounds_bareAdjointCovariantDerivativeSymbols_outer hG hc n) (by norm_num)
  exact hasJetBounds_cells_withSymbolZero (hasJetBounds_cells_add h₁ h₂)
    fun _ _ ↦ isBigOJet_Del0_smul_one_outer hc n

/-- **`h_⊥⁻¹` has the degree `-2` on the outer region** (Supplement `S-prop:bare-polarisation`,
Step 2: "`h₀ = s` on coclosed `1`-forms"). -/
theorem hasJetBounds_bareCosetFeynmanInverseSymbols_outer :
    (bareCosetFeynmanInverseSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (-2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  rw [bareCosetFeynmanInverseSymbols]
  exact (hasJetBounds_bareCosetFeynmanOperatorSymbols_outer hG hc n).inverse_zpow
    (eventually_norm_fst_ne_zero_outerPairs (zero_le_one.trans hc.le))
    fun _ hk ↦ isBigOJet_inv_Del0_smul_one_outer hc n hk

/-- **The internal lines `Π h_⊥⁻¹ Π 𝐇` of the Schur Hessian have the degree `0` on the outer
region.** -/
theorem hasJetBounds_bareSchurInternalLineSymbols_outer :
    (bareSchurInternalLineSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (0 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have hr := eventually_norm_fst_ne_zero_outerPairs (ι := Fin 4) (zero_le_one.trans hc.le)
  have hR := hasJetBounds_bareOneSubCosetRangeProjSymbols_outer hG hc n
  rw [bareSchurInternalLineSymbols]
  exact hR.comp_zpow hr ((hasJetBounds_bareCosetFeynmanInverseSymbols_outer hG hc n).comp_zpow hr
    (hR.comp_zpow hr (hasJetBounds_bareLevelHessianSymbols_outer hG hc n) rfl) rfl)
    (by norm_num)

/-- **The Schur Hessian `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇` has the degree `2` on the outer region**, with
the symbol `0` at `0`. -/
theorem hasJetBounds_bareSchurHessianSymbols_outer :
    (bareSchurHessianSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have hH := hasJetBounds_bareLevelHessianSymbols_outer hG hc n
  rw [bareSchurHessianSymbols]
  have h₁ : ((bareLevelHessianSymbols hG).comp (bareSchurInternalLineSymbols hG)).HasJetBounds n
      (𝓟 (outerPairs c)) Prod.fst Prod.snd (fun x ↦ ‖x.1‖ ^ (2 : ℤ)) fun x ↦ ‖x.1‖⁻¹ :=
    hH.comp_zpow (eventually_norm_fst_ne_zero_outerPairs (zero_le_one.trans hc.le))
      (hasJetBounds_bareSchurInternalLineSymbols_outer hG hc n) (by norm_num)
  exact hasJetBounds_cells_withSymbolZero (hasJetBounds_cells_sub hH h₁)
    fun _ _ ↦ by simpa only [Pi.zero_apply, map_zero] using IsBigOJet.zero

/-- **The factor `1 + S_D 𝒲` has the degree `0` on the outer region** (Supplement
`S-prop:bare-polarisation`, Steps 2 and 3): the symbols of `(Dᵀ D)⁻¹ (Dᵀ D)⁻¹ Dᵀ 𝐇_S D + 1` have
the jet bounds of every order with the weight `1` and the cost `|ℓ|⁻¹`, the degrees of the factors
adding up to `-2 - 2 + 1 + 2 + 1 = 0`.  So its vertices of first order have the degree `-1`, its
vertex of second order the degree `-2`, and each derivative in `ξ` costs one factor `|ℓ|⁻¹`. -/
theorem hasJetBounds_bareFeynmanGaugeFactorSymbols_outer :
    (bareFeynmanGaugeFactorSymbols hG).HasJetBounds n (𝓟 (outerPairs c)) Prod.fst Prod.snd
      (fun x ↦ ‖x.1‖ ^ (0 : ℤ)) fun x ↦ ‖x.1‖⁻¹ := by
  have hr := eventually_norm_fst_ne_zero_outerPairs (ι := Fin 4) (zero_le_one.trans hc.le)
  have hΓ := hasJetBounds_bareGhostInverseSymbols_outer hG hc n
  rw [bareFeynmanGaugeFactorSymbols]
  exact hasJetBounds_cells_add (hΓ.comp_zpow hr (hΓ.comp_zpow hr
    ((hasJetBounds_bareAdjointCovariantDerivativeSymbols_outer hG hc n).comp_zpow hr
      ((hasJetBounds_bareSchurHessianSymbols_outer hG hc n).comp_zpow hr
        (hasJetBounds_bareCovariantDerivativeSymbols_outer hG hc n) rfl) rfl) rfl)
    (by norm_num))
    (VertexSymbols.hasJetBounds_const_const 1 (isBigO_one_norm_fst_zpow_zero_outerPairs c))

end Degrees

/-! ### The jet bounds of the vertices and of the integrand on the outer region -/

section Jets

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ}

/-- **The derivatives of the vertices of first order of `S_D 𝒲` on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor `a⁻¹`"): on the
outer pairs, `c > 1`, the derivative of order `j` in `ξ` of the vertex `(S_D 𝒲)₁(ℓ, ξ)` from `ℓ`
to `ℓ + ξ` is `O(|ℓ|⁻¹ |ℓ|⁻ʲ)`.

The vertex is `s⁻² D₀ᵀ 𝐇_{S,1} D₀`, `s⁻²` and `D₀ᵀ` at `ℓ + ξ`, `D₀` at `ℓ`
(`bareFeynmanGaugeFactorSymbols_s₁_eq`), of degree `-4 + 1 + 1 = -2` times the weight `a + a'` of
`𝐇_{S,1}`; on the outer region all the distances are comparable to `|ℓ|`, and a derivative in `ξ`
of a factor of degree `m` has the degree `m - 1`.

The factor has the degree `0` on the outer region
(`hasJetBounds_bareFeynmanGaugeFactorSymbols_outer`), so its vertices of first order have the
degree `-1`. -/
theorem isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer (hc : 1 < c) (j : ℕ)
    (ν : Fin 4) (X : LieSpace hG) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ iteratedFDeriv ℝ j
      (fun p ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ x.1 p ν X))
        x.2) =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖⁻¹ * ‖x.1‖⁻¹ ^ j :=
  (((hasJetBounds_bareFeynmanGaugeFactorSymbols_outer hG hc j).s₁_zero ν X).isBigO j
    le_rfl).congr_right fun x ↦ by simp only [Pi.mul_apply, zpow_zero, one_mul]

/-- **The derivatives of the vertices of first order of `S_D 𝒲` at the conjugate plane waves on
the outer region**: the derivative of order `j` in `ξ` of the vertex `(S_D 𝒲)₁'(ℓ + ξ, ξ)` from
`ℓ + ξ` to `ℓ` is `O(|ℓ|⁻¹ |ℓ|⁻ʲ)`, as
`isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`. -/
theorem isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁'_outer (hc : 1 < c) (j : ℕ)
    (μ : Fin 4) (X : LieSpace hG) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ iteratedFDeriv ℝ j
      (fun p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₁' (x.1 + p) p μ X)) x.2)
      =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖⁻¹ * ‖x.1‖⁻¹ ^ j :=
  (((hasJetBounds_bareFeynmanGaugeFactorSymbols_outer hG hc j).s₁'_add μ X).isBigO j
    le_rfl).congr_right fun x ↦ by simp only [Pi.mul_apply, zpow_zero, one_mul]

/-- **The derivatives of the vertex of second order of `S_D 𝒲` on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3): the derivative of order `j` in `ξ` of `(S_D 𝒲)₂(ℓ, ξ)` is
`O(|ℓ|⁻² |ℓ|⁻ʲ)`: its two channels (`bareFeynmanGaugeFactorSymbols_s₂_eq_add`) are sums of
products of total degree `-2`, counting the weights `a + a'` of the vertices which vanish at zero
momenta (`hasJetBounds_bareFeynmanGaugeFactorSymbols_outer`). -/
theorem isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₂_outer (hc : 1 < c) (j : ℕ)
    (μ ν : Fin 4) (X : LieSpace hG) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ iteratedFDeriv ℝ j
      (fun p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 p μ ν X)) x.2)
      =O[𝓟 (outerPairs c)] fun x ↦ ‖x.1‖⁻¹ ^ 2 * ‖x.1‖⁻¹ ^ j :=
  (((hasJetBounds_bareFeynmanGaugeFactorSymbols_outer hG hc j).s₂ μ ν X).isBigO j
    le_rfl).congr_right fun x ↦ by simp only [Pi.mul_apply, Pi.pow_apply, zpow_zero, one_mul]

/-- **The jet bounds of the vertices of first order of `S_D 𝒲` on the outer region**: on the outer
pairs, `c > 1`, the vertex `(S_D 𝒲)₁(ℓ, ξ)`, as a function of `ξ`, has the jet bounds of every
order with the weight `|ℓ|⁻¹` and the cost `|ℓ|⁻¹`: it is smooth off `2πℤ⁴`
(`isContDiffOff_bareFeynmanGaugeFactorSymbols`), and its derivatives are bounded by
`isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer`. -/
theorem isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer (hc : 1 < c) (n : ℕ) (ν : Fin 4)
    (X : LieSpace hG) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ x.1 p ν X))
      Prod.snd (fun x ↦ ‖x.1‖⁻¹) fun x ↦ ‖x.1‖⁻¹ := by
  refine ⟨eventually_principal.2 fun x hx ↦ ?_, fun j _ ↦
    isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer hG hc j ν X⟩
  obtain ⟨h₀, h₁, -⟩ := momentumDist_pos_of_mem_outerPairs hc.le hx
  exact (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).contDiffAt_toContinuousLinearMap_s₁ h₀
    h₁ ν X

/-- **The jet bounds of the vertices of first order of `S_D 𝒲` at the conjugate plane waves on the
outer region**: the vertex `(S_D 𝒲)₁'(ℓ + ξ, ξ)`, as a function of `ξ`, has the jet bounds of every
order with the weight `|ℓ|⁻¹` and the cost `|ℓ|⁻¹`. -/
theorem isBigOJet_bareFeynmanGaugeFactorSymbols_s₁'_outer (hc : 1 < c) (n : ℕ) (μ : Fin 4)
    (X : LieSpace hG) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₁' (x.1 + p) p μ X))
      Prod.snd (fun x ↦ ‖x.1‖⁻¹) fun x ↦ ‖x.1‖⁻¹ := by
  refine ⟨eventually_principal.2 fun x hx ↦ ?_, fun j _ ↦
    isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁'_outer hG hc j μ X⟩
  obtain ⟨h₀, h₁, -⟩ := momentumDist_pos_of_mem_outerPairs hc.le hx
  exact (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).contDiffAt_toContinuousLinearMap_s₁' h₀
    h₁ μ X

/-- **The jet bounds of the vertex of second order of `S_D 𝒲` on the outer region**: the vertex
`(S_D 𝒲)₂(ℓ, ξ)`, as a function of `ξ`, has the jet bounds of every order with the weight `|ℓ|⁻²`
and the cost `|ℓ|⁻¹`. -/
theorem isBigOJet_bareFeynmanGaugeFactorSymbols_s₂_outer (hc : 1 < c) (n : ℕ) (μ ν : Fin 4)
    (X : LieSpace hG) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ LinearMap.toContinuousLinearMap
        ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 p μ ν X))
      Prod.snd (fun x ↦ ‖x.1‖⁻¹ ^ 2) fun x ↦ ‖x.1‖⁻¹ := by
  refine ⟨eventually_principal.2 fun x hx ↦ ?_, fun j _ ↦
    isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₂_outer hG hc j μ ν X⟩
  obtain ⟨h₀, h₁, h₂⟩ := momentumDist_pos_of_mem_outerPairs hc.le hx
  exact (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).contDiffAt_toContinuousLinearMap_s₂ h₀
    h₁ h₂ μ ν X

variable {hG} in
/-- **`isBigOJet_oneLoopSymbol_one` for vertex symbols between the cells of `𝔤^c`**, with the jet
bounds of the vertices in the instances of `VertexSymbols` rather than in those of the normed space
`D → 𝔤^c` of `oneLoopSymbol` (see the implementation notes of
`Core/BareFeynmanGaugeFactorBounds.lean`). -/
theorem isBigOJet_oneLoopSymbol_one_cells {D : Type*} [Fintype D]
    {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D (G.lieCSubmodule hG)} {α : Type*}
    {l : Filter α} {n : ℕ} {x' x : α → EuclideanSpace ℝ (Fin 4)} {w₁ w₁' w₂ κ : α → ℝ}
    (h₁ : ∀ ν X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' a) p ν X)) x w₁ κ)
    (h₁' : ∀ μ X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' a + p) p μ X)) x w₁' κ)
    (h₂ : ∀ μ ν X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x' a) p μ ν X)) x w₂ κ) :
    IsBigOJet ℝ n l (fun a p ↦ oneLoopSymbol (fun _ ↦ 1) σ.s₁ σ.s₁' σ.s₂ (x' a) p) x
      (fun a ↦ ‖w₂ a‖ + ‖w₁' a * w₁ a‖) κ :=
  isBigOJet_oneLoopSymbol_one h₁ h₁' h₂

/-- **The jet bounds of the integrand of the factor on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3): on the outer pairs, `c > 1`, the one-loop integrand of the
factor family with the propagator `1`, as a function of `ξ`, has the jet bounds of every order with
the weight `|ℓ|⁻²` and the cost `|ℓ|⁻¹`: `‖D^j_ξ 𝓜(ℓ, ξ)‖ ≤ C_j |ℓ|^{-2-j}`.  The tadpole of the
vertex of second order and the bubble of the vertices of first order
(`isBigOJet_oneLoopSymbol_one`) have the weights `|ℓ|⁻²` and `|ℓ|⁻¹ |ℓ|⁻¹`. -/
theorem isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer (hc : 1 < c) (n : ℕ) :
    IsBigOJet ℝ n (𝓟 (outerPairs c))
      (fun x p ↦ oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ x.1 p)
      Prod.snd (fun x ↦ ‖x.1‖⁻¹ ^ 2) fun x ↦ ‖x.1‖⁻¹ := by
  have h₁ := isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer hG hc n
  have h₁' := isBigOJet_bareFeynmanGaugeFactorSymbols_s₁'_outer hG hc n
  have h₂ := isBigOJet_bareFeynmanGaugeFactorSymbols_s₂_outer hG hc n
  generalize bareFeynmanGaugeFactorSymbols hG = W at h₁ h₁' h₂ ⊢
  refine (isBigOJet_oneLoopSymbol_one_cells (x' := Prod.fst) h₁ h₁' h₂).trans_isBigO
    (IsBigO.of_bound 2 (Eventually.of_forall fun x ↦ le_of_eq ?_))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  ring

end Jets

end CoreLean.WilsonLoop
