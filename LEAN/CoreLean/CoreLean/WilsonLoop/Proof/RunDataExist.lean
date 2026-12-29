module

public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist
public import CoreLean.WilsonLoop.Proof.StepNumbers

/-!
# Run data with the Core's numbers of the steps exist — [WL] `prop:construction-admissible`

[WL] `app:constants` chooses the constants in stages: the numbers of the Core for the group and `L`
(stage 2), then the block sizes `M₂`, `M` (stage 3), then the thresholds, with `A₁ / A₀` small, and
`γ` last (stage 6).  This file carries the choice out for the hypotheses of the Core on the numbers
of a step (`RunData.IsStepNumbers`).  The conditions between the constants of the construction and
the numbers of the Core, `PreCouplingConstants.FitsStepConstants`, can be met with every prescribed
value of the other constants; and for all constants which satisfy them and all small `γ`, the run
data of every tube setting formed with the Core's numbers satisfy the hypotheses of the steps.

## Main definitions

* `DensityConstants.ofMinimiser`: constants of densities with given numbers of `thm:minimiser`, a
  given block size `M_c`, the mean transports, and given data of the operation, rate and radii of
  the collection.
* `PreCouplingConstants.withRatio`: the constants with a given ratio `A₁ / A₀`.

## Main statements

* `PreCouplingConstants.exists_ratio_fitsStepConstants`: the conditions hold for all constants with
  `M_c ≤ M₂` and `κ_s ≤ ¼`, once their ratio `A₁ / A₀` is replaced by one which depends on the
  numbers of the Core only and is below any given bound.
* `PreCouplingConstants.eventually_isStepNumbers_runData`: for constants chosen before `γ` which fit
  the numbers of the Core, for all small `γ`, the run data of every tube setting formed from any
  constants of densities with these numbers satisfy the hypotheses of the Core on the steps at every
  order of every history.  Constants of densities with these numbers are
  `DensityConstants.ofMinimiser`, so such run data exist.

## Implementation notes

* The conditions of `prop:history-regular` on the run (`TubeSetting.HasRegularHistories`) are proved
  in `Proof/HistoryRegularRun.lean` (`PreCouplingConstants.eventually_hasRegularHistories`), for run
  data with the numbers of `RunData.HasPreCouplingNumbers` whose operations have numbers `M₀`,
  `a_⋆` fixed before `γ` (`DensityConstants.HasOperationNumbers`).
* All numbers which enter the densities are arguments: those which no condition here reads are free
  in `eventually_isStepNumbers_runData`, and no value of them is chosen in this file, apart from the
  bounds of the families of terms in `DensityConstants.ofMinimiser`.

## References

* [WL] `app:constants`, stages 2, 3 and 6, `prop:construction-admissible`.
* Core, `def:density`, `thm:minimiser`, `lem:old-tests`, `thm:step-identity`,
  `prop:boundary-change`, `thm:fluctuation-coordinates`.
-/

@[expose] public section

open Filter

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### Constants of densities -/

/-- **Constants of densities with given numbers `K` of `thm:minimiser`**, a block size
`M_c = L^{eMc}` with `L² M_c ≤ M` and `M_c ≥ L (R₂ + 1) M₁`, the mean transports, a rate `κ`, radii
of the collection, the factor `f_R` and the common radii `θ_i`, `𝔡_i` of the boundary and relic
terms, data of the operation of every order and a number `s` of the box backgrounds (Core
`def:density`, `eq:block-size`, `eq:layer-condition`, `eq:deviation-test`, `def:collection`,
`def:density`(v)).  The bounds and the radii of the families of terms have the value `1`, and a user
sets them by `DensityConstants.withTermBounds`; the thresholds, the radii `α_{0,j}`, `α_{1,j}`, the
softness, and the depth and the thresholds of the operation are placeholders, which
`ParameterConstants.TubeSetting.runData` replaces by the parameters of the tube. -/
@[simps r minimiser eMc 𝔱 κ fR rotationRadius boundaryFieldRadius collection op boxSmallness]
def DensityConstants.ofMinimiser {C : CubeSystem} {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (K : MinimiserConstants G r C.L) (eMc : ℕ) (he : eMc + 2 ≤ C.eM)
    (hK : C.L * (K.R₂ + 1) * K.M₁ ≤ C.L ^ eMc) (κ : ℝ) (ρ : CollectionRadii) (fR : ℝ)
    (θ 𝔡 : ℕ → ℝ) (op : ℕ → ROperationParams) (s : ℝ) : DensityConstants C G where
  r := r
  hr := hr
  hG := hG
  minimiser := K
  eMc := eMc
  heMc := ((Nat.le_add_right _ _).trans he).trans C.eM_le_mT
  eMc_add_two_le := he
  L_mul_R₂_add_one_mul_M₁_le := hK
  κs := 1
  ε _ := 1
  ϑ _ := 1
  𝔱 := TransportRule.mean C.toScales hr hG
  κ := κ
  E₀ := 1
  ᾱ₀ := 1
  ᾱ₁ := 1
  Ec _ := 1
  α₀ _ := 1
  α₁ _ := 1
  ϱ _ := 1
  B₀ := 1
  fR := fR
  rotationRadius := θ
  boundaryFieldRadius := 𝔡
  collection := ρ
  op := op
  boxSmallness := s

/-- The constants `ofMinimiser` have the numbers which they are formed with. -/
theorem DensityConstants.hasPreCouplingNumbers_ofMinimiser {C : CubeSystem} {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (K : MinimiserConstants G r C.L) (eMc : ℕ)
    (he : eMc + 2 ≤ C.eM) (hK : C.L * (K.R₂ + 1) * K.M₁ ≤ C.L ^ eMc) (κ : ℝ)
    (ρ : CollectionRadii) (fR : ℝ) (θ 𝔡 : ℕ → ℝ) (op : ℕ → ROperationParams) (s : ℝ) :
    (ofMinimiser hr hG K eMc he hK κ ρ fR θ 𝔡 op s).HasPreCouplingNumbers K eMc :=
  ⟨rfl, rfl, rfl⟩

/-- **The run data of a tube have the numbers of the constants they are formed from.** -/
theorem DensityConstants.HasPreCouplingNumbers.runData {L : ℕ} {PC : ParameterConstants L}
    {S : PC.TubeSetting} {c₀ : DensityConstants S.cubeSystem G} {r : ℝ}
    {K : MinimiserConstants G r L} {eMc : ℕ} (h : c₀.HasPreCouplingNumbers K eMc)
    (O : OldTestsConstants) (Km : ℝ≥0∞) (hL : 28 ≤ L) :
    (S.runData c₀ O Km hL).HasPreCouplingNumbers K eMc O :=
  ⟨⟨h.minimiser_eq, h.eMc_eq, h.usesMeanTransports⟩, rfl⟩

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L) {eMc : ℕ} {Q : StepConstants}

/-! ### The conditions between the constants can be met -/

/-- **The constants with `A₁ = ρ A₀`**, and all the others as given ([WL] `app:constants`, stage 6:
`A₁` is chosen with `A₁ / A₀` small).  They fit the numbers `Q` of the Core if
`ρ ≤ min {c₈, (π/2) C₁₂}` (`fitsStepConstants_withRatio`). -/
@[simps toConstructionExponents toFlowConstants eM₂ A₀ A₁ Cα₀ Cα₁ κs]
def withRatio {ρ : ℝ} (hρ : 0 < ρ) : PreCouplingConstants L :=
  { C with
    A₁ := ρ * C.A₀
    A₁_pos := mul_pos hρ C.A₀_pos }

/-- **The conditions between the constants are met by a small ratio `A₁ / A₀`**, whatever the other
constants, as soon as `M_c ≤ M₂` and `κ_s ≤ ¼`: `A₁ = ρ A₀` with `ρ ≤ min {c₈, (π/2) C₁₂}`.  The
bound on `ρ` is positive (`StepConstants.min_c₈_C₁₂_pos`). -/
theorem fitsStepConstants_withRatio (he : eMc ≤ C.eM₂) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ ≤ min Q.O.c₈ (Real.pi / 2 * Q.O.C₁₂)) (hκ : C.κs ≤ 1 / 4) :
    (C.withRatio hρ).FitsStepConstants eMc Q where
  eMc_le := he
  κs_le := hκ
  A₁_le_c₈_mul := mul_le_mul_of_nonneg_right (hρ'.trans (min_le_left _ _)) C.A₀_pos.le
  A₁_le_C₁₂_mul :=
    (mul_le_mul_of_nonneg_right (hρ'.trans (min_le_right _ _)) C.A₀_pos.le).trans_eq
      (mul_assoc _ _ _)

/-- **The choice of the constants at stage 6 of [WL] `app:constants`**, in its order: after the
numbers `Q` of the Core and any bound `ρ₀ > 0` there is a ratio `ρ ≤ ρ₀` such that all constants
with `M_c ≤ M₂` and `κ_s ≤ ¼` fit the numbers `Q` once their `A₁` is `ρ A₀`.

The bound `ρ₀` is for the conditions of [WL] and the Supplement on `A₁ / A₀` which
`FitsStepConstants` does not contain (`K_B A₁ ≤ 3 c₈ A₀`).  The other constants come after `ρ`, so
that they can depend on it: `A₀` is taken large for a lower bound on `A₀` and, as `A₁ = ρ A₀`, for
one on `A₁`; then `C^α_0`, `C^α_1`, and last `γ_♯`, which depends on all of them. -/
theorem exists_ratio_fitsStepConstants (L : ℕ) (eMc : ℕ) (Q : StepConstants) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ ∧ ∀ C : PreCouplingConstants L, eMc ≤ C.eM₂ →
      C.κs ≤ 1 / 4 → (C.withRatio hρ).FitsStepConstants eMc Q :=
  ⟨_, lt_min hρ₀ Q.min_c₈_C₁₂_pos, min_le_left _ _, fun C he hκ ↦
    C.fitsStepConstants_withRatio he _ (min_le_right _ _) hκ⟩

/-! ### The existence of the run data -/

variable {C}

/-- **For all constants chosen before `γ` which fit the numbers of the Core, the steps of the run
data `TubeSetting.runData` satisfy the hypotheses of the Core for all small `γ`** ([WL]
`prop:construction-admissible`, `thm:densities`, `app:constants`; Core `thm:minimiser`,
`lem:old-tests`, `thm:step-identity`, `prop:boundary-change`, `thm:fluctuation-coordinates`): let
`Q` be numbers of the results of the Core on a step for the numbers `K` of `thm:minimiser` and the
block size `M_c`, and let the constants `C` satisfy the conditions `FitsStepConstants` against them.
Then for every small `γ` which satisfies the conditions `eq:gamma-conditions` and `eq:gamma-depth`,
every tube setting, all constants `c₀` of densities with the numbers `K`, the block size `M_c` and
the mean transports (`DensityConstants.HasPreCouplingNumbers`), and every `K_m ≥ 1`, the run data
formed from `c₀`, `Q.O` and `K_m` are run data of the tube, and satisfy the hypotheses of the step
at every order of every history.

The other numbers of `c₀` (the rate `κ`, the bounds and the radii of the families of terms, the
radii of the collection, the width, `M₀` and `a_⋆` of the operations, the number `s` of the box
backgrounds) and `K_m` are free, and the run data have them. -/
theorem eventually_isStepNumbers_runData (hL : 28 ≤ L) {r : ℝ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} (hQ : K.IsStepConstants hr hG eMc Q)
    (hC : C.FitsStepConstants eMc Q) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (c₀ : DensityConstants S.cubeSystem G)
      {Km : ℝ≥0∞}, c₀.HasPreCouplingNumbers K eMc → 1 ≤ Km →
        S.IsRunData (S.runData c₀ Q.O Km hL) ∧
        ∀ x, S.tube.IsHistory S.K S.k x →
          ∀ n < S.k, (S.runData c₀ Q.O Km hL).IsStepNumbers (S.parameterSystem x).coupling n := by
  refine (eventually_isStepNumbers hQ hC).mono ?_
  intro γ hγ S h c₀ Km hc₀ hKm
  have hnum := hc₀.runData Q.O Km hL
  have hR := S.isRunData_runData c₀ (hnum.isStepConstants hQ).isOldTestsConstants hKm hL
  exact ⟨hR, h _ hR hnum⟩

end PreCouplingConstants

end WilsonLoop

end CoreLean
