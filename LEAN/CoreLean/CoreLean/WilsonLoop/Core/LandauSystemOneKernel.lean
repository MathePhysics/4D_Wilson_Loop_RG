module

public import CoreLean.WilsonLoop.Core.LandauGaugeOne
public import CoreLean.WilsonLoop.Core.TowerCurvatureSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointKernel

/-!
# The Landau system at `U = 1` has no kernel

On the torus of the chain for the step `n + 1`, the linearised Landau system at `U = 1`
(`Core/LandauSystemOne.lean`) consists of the constraint `E₁ = Q_{n+1}(1)`, the criticality
`E₂ = Π 𝐇(1)` and the Landau gauge `E₃ = Π' Δ Dᵀ`.  A field `X` of the fine lattice with
`E₁X = E₂X = E₃X = 0` vanishes (`ZeroCouplingSetting.eq_zero_of_chainLandauOne`; the uniqueness of
Core `thm:background-field`(ii) and Supplement `S-lem:level-lift`(ii) at the trivial
configuration), by the argument of `DomainSeq.eq_zero_of_inLandauGauge_oneC` with the Landau gauge
in the form `E₃`:

* `E₂X = 0` and `E₁X = 0` make the curvature of `X` vanish, and `E₁X = 0` its sums, so `X = Dω`
  (`exists_eq_bondGradient_of_bondCurvature_eq_zero`, the discrete Poincaré lemma);
* `D̄_{n+1}(1)P_{n+1}(1)ω = Q_{n+1}(1)X = 0`, so `P_{n+1}(1)ω` is constant, and `ω` is moved into
  `ker P_{n+1}(1)` by a constant (`chainGaugeAverageOne_toLp_const`);
* `E₃X = 0` then gives `Δω = 0` and `X = Dω = 0`.

So the Gram operator `A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃` is injective, and so are its fibres; its symbol is
invertible at the momentum `0` (`isUnit_chainLandauGramSymbol_zero`).  The fibrewise argument of
`inf_ker_chainLandauSymbols_eq_bot` covers only `p ≢ 0`: at `p = 0` the gradient symbol `d̄` has a
kernel and the flat fields include the harmonic forms, and the finite-volume argument above
replaces it.  Together they make the symbol invertible at every momentum
(`exists_hasFibreSymbol_chainLandauGramOne`).

## Main statements

* `ofLp_covariantDerivative_one`, `ZeroCouplingSetting.ofLp_chainLevelGaugeAction_one`: at `U = 1`
  the covariant derivative is the forward difference.
* `ZeroCouplingSetting.chainGaugeAverageOne_toLp_const`: `P_{n+1}(1)` maps the constants to the
  constants.
* `ZeroCouplingSetting.eq_zero_of_chainLandauOne`: **the Landau system at `U = 1` has no kernel**.
* `ZeroCouplingSetting.injective_chainLandauGramOne`: the Gram operator is injective.
* `ZeroCouplingSetting.isUnit_chainLandauGramSymbol_zero`: its symbol is invertible at `0`.

## References

* Core `thm:background-field`(ii), `def:operators`, `def:landau-gauge`.
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:level-lift`(ii), `S-lem:top-taylor`(i),
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-- **The covariant derivative at `U = 1` is the forward difference** `a⁻¹ dλ`. -/
theorem ofLp_covariantDerivative_one {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} (a : ℝ)
    (f : LieSpace.L2 hG (Site n)) :
    (covariantDerivative hG (a : ℂ) (1 : Config N n) f).ofLp =
      a⁻¹ • bondGradient (LieSpace hG) f.ofLp := by
  funext b
  rw [ofLp_covariantDerivative_one_apply, scalarStencilOp_apply, Fintype.sum_option]
  have h0 : (fun _ : Fin 4 ↦ (0 : ZMod n)) = 0 := rfl
  have h1 : (fun μ ↦ (((Pi.single b.1 (1 : ℤ) : Fin 4 → ℤ) μ : ℤ) : ZMod n)) =
      Pi.single b.1 1 := by
    funext μ
    by_cases h : μ = b.1
    · subst h; simp
    · simp [h]
  simp [d0Coeff, bondGradient_apply, h0, h1, smul_sub, neg_add_eq_sub]

namespace ZeroCouplingSetting

open SequenceOperators MultiscaleAverages
open scoped InnerProductSpace TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **At `U = 1` the coarse gauge action of the level `j` is the gradient** `L^{-j} dλ` of the
`𝔤`-valued `0`-forms of the level (`chainLevelGaugeAction_one`). -/
theorem ofLp_chainLevelGaugeAction_one {n j : ℕ} (hj : j ≤ n + 1) (m : ℕ)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    (P.chainLevelGaugeAction n m 1 j f).ofLp =
      ((L : ℝ) ^ j)⁻¹ • bondGradient (LieSpace G.lieInput_of_compactSpace) f.ofLp := by
  rw [P.chainLevelGaugeAction_one hj m, ofLp_covariantDerivative_one]

/-- **The kernel of `D̄_j(1)` is the constants** (`bondGradient_eq_zero_iff`). -/
theorem chainLevelGaugeAction_one_eq_zero_iff {n j : ℕ} (hj : j ≤ n + 1) {m : ℕ}
    {f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))} :
    P.chainLevelGaugeAction n m 1 j f = 0 ↔ ∀ x y, f.ofLp x = f.ofLp y := by
  have hL : ((L : ℝ) ^ j)⁻¹ ≠ 0 := by
    have := (P.neZero_pow j).out
    exact inv_ne_zero (by exact_mod_cast this)
  rw [← WithLp.ofLp_eq_zero, P.ofLp_chainLevelGaugeAction_one hj,
    smul_eq_zero, or_iff_right hL, bondGradient_eq_zero_iff]

/-- **`P_{n+1}(1)` maps the constants to the constants**, times `L^{2(n+1)}`: it is
`L^{2(n+1)} Q'_{n+1}(1)` compressed to `𝔤` (`seqComp_levelGaugeAverage_one`), and `Q'_{n+1}(1)`
reproduces the constants (`Qpcomp_one_const`). -/
theorem chainGaugeAverageOne_toLp_const (n m : ℕ) (v : LieSpace G.lieInput_of_compactSpace) :
    P.chainGaugeAverageOne n m (WithLp.toLp 2 fun _ ↦ v) =
      WithLp.toLp 2 fun _ ↦ ((L : ℝ) ^ (2 * (n + 1))) • v := by
  rw [chainGaugeAverageOne, chainLevelGaugeAverage_one,
    seqComp_levelGaugeAverage_one _ _ _ _ _ _ Average.logU_one, LieSpace.compressL2_apply]
  have hv : LieSpace.valL2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))
      (WithLp.toLp 2 fun _ ↦ v) =
      fun _ ↦ LieSpace.val v := funext fun _ ↦ LieSpace.valL2_apply _ _
  have hL : 2 * (P.chainScales n m).blockRadius + 1 = L := by
    rw [← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]
  refine PiLp.ext fun x ↦ ?_
  rw [LieSpace.ofLp_projL2_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply, hv,
    Qpcomp_one_const Average.logU_one, Pi.smul_apply, hL, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, LieSpace.proj_val,
    Nat.cast_pow]

/-- **`Q_{n+1}(1)X = 0` makes the sums of `X` vanish** in each direction: `Q_{n+1}(1)` is
`L^{2(n+1)} Q_{n+1}` on the fine lattice of the torus (`chainAverageOne_toLp_formCast_eq_zero_iff`),
and `Q_{n+1}` preserves the sums (`Scales.sum_eq_zero_of_levelAverage_eq_zero`). -/
theorem sum_ofLp_eq_zero_of_chainAverageOne_eq_zero {n m : ℕ}
    {X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hX : P.chainAverageOne n m X = 0) (μ : Fin 4) : ∑ x, X.ofLp (μ, x) = 0 := by
  have h := (P.chainScales n m).size_eq_nn
  obtain ⟨A, rfl⟩ : ∃ A, X = WithLp.toLp 2 (formCast _ h A) :=
    ⟨(formCast _ h).symm X.ofLp, by rw [LinearEquiv.apply_symm_apply, WithLp.toLp_ofLp]⟩
  rw [← (P.chainScales n m).sum_eq_zero_of_levelAverage_eq_zero _
    (P.chainAverageOne_toLp_formCast_eq_zero_iff.1 hX) μ]
  exact Fintype.sum_equiv (Site.castEquiv h.symm) _ _ fun _ ↦ rfl

/-- **The critical fields of `Q_{n+1}(1)` with `Q_{n+1}(1)X = 0` are flat**: `E₂X = 0` puts
`𝐇(1)X` in `(ker Q_{n+1}(1))ᗮ` (`chainCriticalityOne_eq_zero_iff`), so
`⟨∂X, ∂X⟩ = ⟪X, 𝐇(1)X⟫ = 0` (`inner_levelHessian_one_eq_curvaturePairing`). -/
theorem bondCurvature_ofLp_eq_zero {n m : ℕ}
    {X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (h₁ : P.chainAverageOne n m X = 0) (h₂ : P.chainCriticalityOne n m X = 0) :
    bondCurvature X.ofLp = 0 := by
  have h := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_ker.2 h₁)
    (P.chainCriticalityOne_eq_zero_iff.1 h₂)
  rwa [inner_levelHessian_one_eq_curvaturePairing, curvaturePairing_self,
    curvatureEnergy_eq_zero_iff] at h

/-- **The Landau system at `U = 1` has no kernel** (the uniqueness of Supplement
`S-lem:level-lift`(ii), Core `thm:background-field`(ii); the finite-volume form of
`inf_ker_chainLandauSymbols_eq_bot`, also at the zero momentum): on the torus of the chain, a
field `X` of the fine lattice with `E₁X = E₂X = E₃X = 0` vanishes.

* `E₁X = 0` and `E₂X = 0` make `X` flat (`bondCurvature_ofLp_eq_zero`) with vanishing sums
  (`sum_ofLp_eq_zero_of_chainAverageOne_eq_zero`), so `X = Dω`
  (`exists_eq_bondGradient_of_bondCurvature_eq_zero`), `D = D̄_0(1)`.
* `D̄_{n+1}(1)P_{n+1}(1)ω = Q_{n+1}(1)Dω = 0`
  (`chainAverageOne_comp_chainLevelGaugeAction_one`), so `P_{n+1}(1)ω` is constant
  (`chainLevelGaugeAction_one_eq_zero_iff`), and `ω` may be shifted by a constant into
  `ker P_{n+1}(1)` (`chainGaugeAverageOne_toLp_const`) without changing `Dω`.
* `E₃X = 0` puts `ΔDᵀX = Δ²ω` in `(ker P_{n+1}(1))ᗮ`
  (`chainGaugeAverageKerProjOne_eq_starProjection`), so `Δω = 0`, then `Dω = 0`, `ω` being in
  `ker P_{n+1}(1)` (`LinearMap.apply_eq_zero_of_adjoint_comp_self_apply_mem_orthogonal` with
  `T = Δ`, then `T = D`). -/
theorem eq_zero_of_chainLandauOne {n m : ℕ}
    {X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (h₁ : P.chainAverageOne n m X = 0) (h₂ : P.chainCriticalityOne n m X = 0)
    (h₃ : P.chainLandauGaugeOne n m X = 0) : X = 0 := by
  set D := P.chainLevelGaugeAction n m 1 0
  -- `X = Dω`: `X` is flat with vanishing sums
  obtain ⟨l, hl⟩ := exists_eq_bondGradient_of_bondCurvature_eq_zero
    (P.bondCurvature_ofLp_eq_zero h₁ h₂) (P.sum_ofLp_eq_zero_of_chainAverageOne_eq_zero h₁)
  set ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) := WithLp.toLp 2 l
  have hXD : X = D ω := PiLp.ext fun b ↦ by
    rw [P.ofLp_chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, inv_one, one_smul,
      WithLp.ofLp_toLp, ← hl]
  -- `P_{n+1}(1)ω` is constant, and `ω` is shifted into `ker P_{n+1}(1)`
  have hPω := (P.chainLevelGaugeAction_one_eq_zero_iff (m := m)
      (f := P.chainGaugeAverageOne n m ω) le_rfl).1 <| by
    rw [← LinearMap.comp_apply, ← P.chainAverageOne_comp_chainLevelGaugeAction_one,
      LinearMap.comp_apply, ← hXD, h₁]
  have hL : ((L : ℝ) ^ (2 * (n + 1))) ≠ 0 := by
    have := (P.neZero_pow (2 * (n + 1))).out
    exact_mod_cast this
  set ω' := ω - WithLp.toLp 2 fun _ ↦
    ((L : ℝ) ^ (2 * (n + 1)))⁻¹ • (P.chainGaugeAverageOne n m ω).ofLp 0
  have hPω' : P.chainGaugeAverageOne n m ω' = 0 := by
    rw [map_sub, chainGaugeAverageOne_toLp_const, sub_eq_zero]
    refine PiLp.ext fun x ↦ ?_
    rw [WithLp.ofLp_toLp, smul_smul, mul_inv_cancel₀ hL, one_smul, hPω x 0]
  have hDω' : D ω' = X := by
    rw [map_sub, hXD, sub_eq_self]
    exact (P.chainLevelGaugeAction_one_eq_zero_iff (Nat.zero_le _)).2 fun _ _ ↦ rfl
  -- `E₃X = 0`: `Δ²ω' ∈ (ker P_{n+1}(1))ᗮ` gives `Δω' = 0`, then `Dω' = 0`
  rw [chainLandauGaugeOne, LinearMap.comp_apply, LinearMap.comp_apply,
    chainGaugeAverageKerProjOne_eq_starProjection, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, ← hDω', chainLaplacianOne] at h₃
  have hΔ : (LinearMap.adjoint D ∘ₗ D) ω' = 0 :=
    LinearMap.apply_eq_zero_of_adjoint_comp_self_apply_mem_orthogonal hPω' (by
      rwa [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint])
  rw [← hDω']
  exact LinearMap.apply_eq_zero_of_adjoint_comp_self_apply_mem_orthogonal hPω'
    (hΔ ▸ Submodule.zero_mem _)

/-- **The Gram operator of the Landau system at `U = 1` is injective**: `⟪AX, X⟫` is
`‖E₁X‖² + ‖E₂X‖² + ‖E₃X‖²` (`chainLandauGramOne`), and the system has no kernel
(`eq_zero_of_chainLandauOne`). -/
theorem injective_chainLandauGramOne (n m : ℕ) : Function.Injective (P.chainLandauGramOne n m) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro X hX
  rw [LinearMap.mem_ker] at hX
  have h := congrArg (fun Y ↦ ⟪Y, X⟫_ℝ) hX
  simp only [chainLandauGramOne, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left,
    LinearMap.adjoint_inner_left, inner_zero_left, real_inner_self_eq_norm_sq] at h
  obtain ⟨h₁₂, h₃⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)).1 h
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h₁₂
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero]
    at h₁ h₂ h₃
  exact P.eq_zero_of_chainLandauOne h₁ h₂ h₃

/-- **The Gram operator commutes with the translations of the top lattice**: so do `E₁`, `E₂`,
`E₃` (`isIntertwiningMap_chainAverageOne`, `isIntertwiningMap_chainCriticalityOne`,
`isIntertwiningMap_chainLandauGaugeOne`) and their transposes, the translations being unitary. -/
theorem isIntertwiningMap_chainLandauGramOne {n m : ℕ} :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.chainLandauGramOne n m) := by
  have h₁ := P.isIntertwiningMap_chainAverageOne (n := n) (m := m)
  have h₂ := P.isIntertwiningMap_chainCriticalityOne (n := n) (m := m)
  have h₃ := P.isIntertwiningMap_chainLandauGaugeOne (n := n) (m := m)
  exact (((h₁.adjoint (P.isUnitary_levelBondRep _ _ _ _) (P.isUnitary_levelBondRep _ _ _ _)).comp
    h₁).add ((h₂.adjoint (P.isUnitary_levelBondRep _ _ _ _)
      (P.isUnitary_levelBondRep _ _ _ _)).comp h₂)).add
    ((h₃.adjoint (P.isUnitary_levelBondRep _ _ _ _) (P.isUnitary_levelSiteRep _ _ _ _)).comp h₃)

/-- **The symbol of the Gram operator is invertible at the momentum `0`** (Supplement
`S-lem:top-taylor` (i), `S-sec:symbols`; the Landau system at `U = 1` has no kernel): for any
fibre symbol `s` of the complex extension of `A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃` along the chain, `s(0)`
is eventually the fibre of `A` at the trivial character
(`HasFibreSymbol.eventually_blochFibre_zero`), which is injective as `A` is
(`injective_chainLandauGramOne`, `RealForm.extend_injective`,
`Representation.IsIntertwiningMap.injective_blochFibre`). -/
theorem isUnit_chainLandauGramSymbol_zero (n : ℕ)
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hs : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) (fun m ↦ P.complexChainLandauGramOne n m)
      s) :
    IsUnit (s 0) := by
  obtain ⟨m, hm⟩ := hs.eventually_blochFibre_zero.exists
  have hi := (P.isIntertwiningMap_chainLandauGramOne (n := n) (m := m)).extendHom_translationL2
    (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  rw [RealForm.extendHom_self] at hi
  rw [← hm, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  have hinj := (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend_injective
    (P.injective_chainLandauGramOne n m)
  -- the fibre of the extension as an operator on the `𝔤^c`-valued functions, and on the
  -- complexified `PiLp`, are the same map with instances which agree only after unfolding
  convert hi.injective_blochFibre (c := P.towerBondChart n m 0 (Nat.zero_le _))
    (c' := P.towerBondChart n m 0 (Nat.zero_le _)) (χ := planeWave 0) hinj using 1

end ZeroCouplingSetting

end CoreLean.WilsonLoop
