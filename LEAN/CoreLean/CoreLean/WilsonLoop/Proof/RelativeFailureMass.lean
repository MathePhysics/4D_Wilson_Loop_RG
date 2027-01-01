module

public import CoreLean.WilsonLoop.Core.UntreatedMass
import CoreLean.WilsonLoop.Core.BoxLayerPoints
import CoreLean.WilsonLoop.Core.UntreatedNumbers

/-!
# The failure estimate before the costs are absorbed — Supplement `eq:excess-tests`

Let `X` be a small and old component of order `n` on which the operation has not acted, and let
`Z = Z_h ∩ X` be its old region, of the order `h = n - N`. The proof of Core `lem:untreated-factor`
bounds the relative factor of `X` with the weight `1 - P_X` in two moves. The failure of a test
gains `e^{-T}`, with `T = 2 c_⋆ ℓ^p`, and the orders `h ≤ m < n` cost at most
`e^{(N + 1)(4 B + 3)}`, with `B = C ℓ^{4r+1}`. Then half of the gain pays for the costs.

The integration on the excess (Supplement, the proof of `eq:excess-tests`) needs the estimate
between the two moves: there the gain is shared with the shell estimate, and the costs are absorbed
only after the interpolation of the two.

## Main statements

* `CoreLean.WilsonLoop.StepFrame.UntreatedChain.relative_failure_le`:
  `e^u 𝔗_n(X; 1 - P_X) ≤ e^{-T + (N + 1)(4 B + 3)} e^v 𝔗_h(Z)`, if `u` exceeds `v` by at most the
  sum of the costs of the orders.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:excess-tests` and its proof.
* Core (`BALABAN_CORE.tex`), `def:component-factor`, `def:relative-factor`, `lem:untreated-factor`.
-/

public section

open Finset

open scoped ENNReal

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The relative factor of a component in which the operation fails, before the costs are
absorbed** (Supplement, the first estimate for `E₀` in the proof of `eq:excess-tests`; Core, the
proof of `lem:untreated-factor`, step (6), the first inequality of its last display).

The component `X` of the term `t`, the chain from the term `t₀` of the order `h = P.oldOrder n`, and
the lower bound `T` of the action and of the Gaussian gain at a first failure are those of
`StepFrame.UntreatedChain.weightedMass_le`. The numbers `u` and `v` are the exponents of the
relative factors of `X` and of `Z = Z_h ∩ X` (Core `def:relative-factor`): the numbers, the boundary
terms and the cells. Assume that, for `B ≥ 0`,

* the Gaussian integrals `κ m`, the inverse normalisations of the gauge fixing of the steps and the
  bounds of the gauge fixing of the stages are at most `e^B` at every order `h ≤ m < n`;
* `u ≤ v + ∑ m, cost m`, with `cost m ≤ B`.

Then `e^u 𝔗_n(X; 1 - P_X) ≤ e^{-T + (N + 1)(4 B + 3)} e^v 𝔗_h(Z)`, with `N = P.depth`. In the source
`T = 2 c_⋆ ℓ^p` and `B = C ℓ^{4r+1}`. The mass `𝔗_h(Z)` may be infinite. -/
theorem StepFrame.UntreatedChain.relative_failure_le {Φ : StepFrame C G} {hL : 28 ≤ C.L}
    {K : StepConsts G} {S : Finset (Site C.size)} {n : ℕ} {P : ROperationParams}
    {t₀ : FormedTerm C G (P.oldOrder n)} {t : FormedTerm C G n} {b : t.1.Field → t₀.1.Field}
    (hc : Φ.UntreatedChain hL K S t₀ t b) (X : t.1.label.largeComponents)
    (hX : t.1.label.IsSmallOld P.toOperationParams X.1)
    (hSX : S = (C.pi n t.1.label.ord_le).unionSites X.1)
    {κ : ℕ → ℝ≥0∞}
    (hκ : ∀ m, P.oldOrder n ≤ m → m < n →
      ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) ^
        (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ κ m)
    (Y₀ : t₀.1.label.largeComponents)
    (hY₀ : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 =
      t.1.label.Z (P.oldOrder n) ∩ (C.pi n t.1.label.ord_le).unionSites X.1)
    {Q₀ : ROperationParams} (hstar : Q₀.aStar = P.aStar)
    {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {B₃ : ℝ}
    (H : hX.StagesMinimal hL (Φ.c.stageNumbers Φ.s.g) B₃) {R : SignedPerm (Fin 4)} {s T : ℝ}
    (hbox : t.1.label.IsBoxMeasurable P X.1 (Φ.c.stageNumbers Φ.s.g) R s)
    (hε : ∀ m, P.oldOrder n + m < n → 0 < (Φ.c.historyTests.ε (P.oldOrder n + m)).toReal)
    (hg : ∀ m, P.oldOrder n + m < n → 0 < Φ.s.g (P.oldOrder n + m))
    (hϑ : ∀ m, P.oldOrder n + m < n →
      T ≤ WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM / (8 * N) *
        ((Φ.c.historyTests.ϑ (P.oldOrder n + m)).toReal / Φ.s.g (P.oldOrder n + m)) ^ 2)
    (hw : ∀ x ∈ (C.pi n t.1.label.ord_le).unionSites X.1,
      1 / (2 * Φ.s.g n ^ 2) ≤ invCouplingSq Φ.s.g t.1.action.cutoff n x)
    (hT : ∀ x ψ, t.1.bareDensity Φ.c Φ.Sp t.2 X x ψ ≠ 0 →
      ∀ V' Gj, t.1.label.StageOrbit P X.1 (t.1.data (t.2.replace X x ψ)) P.depth V' →
      hX.FailsFirst hL (Φ.c.stageNumbers Φ.s.g) R s V' Gj →
      ∀ U ∈ t.1.label.componentConfigs X.1 Φ.c heM₁ (2 * P.aStar) V',
        T ≤ 1 / (2 * Φ.s.g n ^ 2) * regionAction (fun _ ↦ 1)
          (plaquettesIn ((C.pi n t.1.label.ord_le).unionSites X.1) \
            plaquettesIn (t.1.label.Z (P.oldOrder n) ∩ (C.pi n t.1.label.ord_le).unionSites X.1))
          U.toConfig + Gj)
    (B u v : ℝ) (cost : ℕ → ℝ) (hB : 0 ≤ B)
    (hκB : ∀ m ∈ Ico (P.oldOrder n) n, κ m ≤ ENNReal.ofReal (Real.exp B))
    (hcost : ∀ m ∈ Ico (P.oldOrder n) n, cost m ≤ B)
    (huv : u ≤ v + ∑ m ∈ Ico (P.oldOrder n) n, cost m)
    (hstep : ∀ m : Fin P.depth, (gaugeNormalisation G (Φ.s.g (P.oldOrder n + m))
        (Φ.c.historyTests.ε (P.oldOrder n + m)).toReal ^
        ((C.L ^ 4 - 1) * #(t.1.label.stepGaugePoints X.1 (hX.isActive.oldOrder_add_lt m.2))))⁻¹ ≤
      Real.exp B)
    (hstage : ∀ m : Fin P.depth, t.1.label.stageGaugeFixingBound P.toOperationParams X.1
        (Φ.c.stageNumbers Φ.s.g) (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) ≤
      Real.exp B) :
    ENNReal.ofReal (Real.exp u) *
      weightedMass Φ.c Φ.Sp t.2 P heM₁ (2 * P.aStar) Φ.s.g X
        (fun x ψ ↦ ENNReal.ofReal (1 - t.1.operationAverageFactor P hL
          (Φ.c.stageNumbers Φ.s.g) X.1 R s (t.2.replace X x ψ))) ≤
      ENNReal.ofReal (Real.exp (-T + (P.depth + 1 : ℝ) * (4 * B + 3))) *
        (ENNReal.ofReal (Real.exp v) *
          t₀.1.componentMass Φ.c Φ.Sp t₀.2 Q₀ heM₁ (2 * Q₀.aStar) Φ.s.g Y₀) := by
  have hd : P.oldOrder n + P.depth = n := hX.oldOrder_add_depth
  have hmass := hc.weightedMass_le X hX hSX hκ Y₀ hY₀ hstar (heM₁ := heM₁) H hbox hε hg hϑ hw hT
  -- the costs of the orders `h ≤ m < n`
  have hprod := prod_cost_le (h := P.oldOrder n) (d := P.depth) (T := T) hB (κ := κ)
    (by rwa [hd]) (c := cost) (by rwa [hd])
    (fun m ↦ inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G _ _) _)) hstep hstage
    (t₀.1.componentMass Φ.c Φ.Sp t₀.2 Q₀ heM₁ (2 * Q₀.aStar) Φ.s.g Y₀)
  rw [hd] at hprod
  -- the exponents of the two relative factors
  have hexp : ENNReal.ofReal (Real.exp u) ≤ ENNReal.ofReal (Real.exp v) *
      ENNReal.ofReal (Real.exp (∑ m ∈ Ico (P.oldOrder n) n, cost m)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 huv)
  refine (mul_le_mul' hexp hmass).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hprod).trans_eq ?_
  rw [neg_add_eq_sub, ← mul_assoc, mul_comm]

end CoreLean.WilsonLoop
