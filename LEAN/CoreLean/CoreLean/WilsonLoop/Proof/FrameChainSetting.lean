module

public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.StepWorld
public import CoreLean.WilsonLoop.Core.TorusAgreement

/-!
# The torus of a step frame is a torus of the chain of a setting

The Core's step (`thm:small-field-step`, `thm:step-density`) is carried out on the tori
`C.onTorus m h` of a cube system `C`, with the frames `Φ : StepFrame (C.onTorus m h) G` of
`step_density_tori`; the coefficients `β_{k+1}` of [WL] (`eq:beta-definition`) are limits of the
moments of the step functional on the tori `𝕋_m` of the chain of a setting
(`ZeroCouplingSetting.chainScales`, [WL] `lem:infinite-volume`, the chain `𝔗_∞`).  This file
relates the two. As the block exponent grows, `ZeroCouplingSetting.ofFrame` tends to
`ZeroCouplingSetting.blockRegime` with the frame's log radius and numbers of `thm:minimiser`
fixed. The scales of a cube system with `k = n + 1` steps are those of a torus of the chain
for the step `n + 1`. When the block exponents and separations agree, its torus sequence at
level `j + 1` is the sequence at that level of the chain (`ZeroCouplingSetting.levelSeqDom`).

## Main definitions

* `StepFrame.HasMinimalOrbit`: the conclusion of `thm:minimiser` holds at the frame's numbers.
* `ZeroCouplingSetting.ofFrame`: a setting with the log radius and the numbers of `thm:minimiser`
  of a frame, and a given block exponent.

## Main statements

* `Scales.ext`: scales are determined by `L`, `k` and `m_𝕋`.
* `CubeSystem.toScales_eq_chainScales`: a cube system with `k = n + 1` steps and
  `m_𝕋 = e + m + 1` has the scales of the torus `𝕋_m` of the chain for the step `n + 1`.
* `CubeSystem.toSeqDom_torus_eq_levelSeqDom`: its torus sequence of the level `j + 1` with the
  block exponent and the separation of the setting is the sequence of the level `j + 1` of the
  chain.
* `ZeroCouplingSetting.eventually_ofFrame` transfers each eventual property in `blockRegime`
  to the settings of a fixed frame for all sufficiently large block exponents.

## Implementation notes

* **The minimiser of the frame.**  A frame does not keep the fact that `thm:minimiser` holds at
  its numbers, so it is the hypothesis `StepFrame.HasMinimalOrbit` here.  The frames of
  `exists_stepWorld_tori` and `step_density_tori` have it: their numbers are given ones at which
  `thm:minimiser` holds (`DensityConstants.HasMinimiser.isMinimalOrbit`).
* **The block exponent and the separation.**  The setting of a frame takes its own block exponent
  `e` and separation, not those of the frame: the objects on the tori of the chain do not read them
  (`torusLevelFunctional_congr_params`), and the coefficient of the frame's step functional needs
  only the log radius and the numbers `a^v_0`, `a^v_1` of the frame
  (`DensityConstants.stepCoeff_eq_stepMoment`).  The filter `ZeroCouplingSetting.blockRegime` asks
  only that `L^e` be large. The product `2 B₃ a^v_1` stays fixed and positive, so it cannot
  tend to zero as required by `ZeroCouplingSetting.regime`.
* **Placement.**  `Scales.ext` and `CubeSystem.onTorus_L` (and its siblings) belong next to
  `Scales` (`Core/Scales.lean`) and `CubeSystem.onTorus` (`Core/TorusAgreement.lean`); they are
  here because editing those files rebuilds most of the library, and are to move there when those
  files are next opened.

## References

* [WL] `eq:beta-definition`, `lem:infinite-volume`, Section 4.1 (the chain `𝔗_∞`).
* Core `def:lattices`, `def:sequence`, `thm:minimiser`, `thm:small-field-step`,
  `thm:step-density`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Scales and torus sequences -/

/-- Two scales with the same blocking factor, number of steps and side of the torus are equal. -/
@[ext]
theorem Scales.ext {S S' : Scales} (hL : S.L = S'.L) (hk : S.k = S'.k) (hmT : S.mT = S'.mT) :
    S = S' := by
  cases S
  cases S'
  cases hL
  cases hk
  cases hmT
  rfl

/-- **The torus sequences of equal scales, block exponents and separations are equal.** -/
theorem DomainSeq.toSeqDom_torus_congr {S S' : Scales} (hS : S = S') {e e' : ℕ} (he : e = e')
    {R R' : ℕ} [NeZero R] [NeZero R'] (hR : R = R') (hSe : e ≤ S.mT) (hSe' : e' ≤ S'.mT) {p : ℕ}
    (hp : p ≤ S.k) (hp' : p ≤ S'.k) :
    (DomainSeq.torus S e hSe R p hp).toSeqDom = (DomainSeq.torus S' e' hSe' R' p hp').toSeqDom := by
  subst hS he hR
  rfl

namespace CubeSystem

variable (C : CubeSystem) {m : ℕ} (h : C.mT ≤ m)

@[simp] theorem onTorus_L : (C.onTorus m h).L = C.L := rfl

@[simp] theorem onTorus_k : (C.onTorus m h).k = C.k := rfl

@[simp] theorem onTorus_mT : (C.onTorus m h).mT = m := rfl

@[simp] theorem onTorus_eM : (C.onTorus m h).eM = C.eM := rfl

variable {C} {L : ℕ}

/-- **The scales of a cube system are those of a torus of the chain** ([WL] `lem:infinite-volume`,
the chain `𝔗_∞`): with `L` steps of blocking, `k = n + 1` steps and `m_𝕋 = e + m + 1`, they are the
scales of the torus `𝕋_m` of the chain of `P` for the step `n + 1`. -/
theorem toScales_eq_chainScales (P : ZeroCouplingSetting G L) {n m : ℕ} (hL : C.L = L)
    (hk : C.k = n + 1) (hm : C.mT = P.e + m + 1) : C.toScales = P.chainScales n m :=
  Scales.ext hL hk hm

/-- **The torus sequence of the level `j + 1` of a cube system is the sequence of the level
`j + 1` of the chain** (Core `def:sequence`; [WL] `lem:infinite-volume`): for a cube system with
the scales of the torus `𝕋_m` of the chain for the step `n + 1` (`toScales_eq_chainScales`), the
block exponent `e` of `P` and the separation `R` of `P`, the sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}`
(`DomainSeq.torus`) is `P.levelSeqDom n m j`. -/
theorem toSeqDom_torus_eq_levelSeqDom (P : ZeroCouplingSetting G L) {n m j : ℕ} (hL : C.L = L)
    (hk : C.k = n + 1) (hm : C.mT = P.e + m + 1) (he : C.eM = P.e) {R : ℕ} [NeZero R]
    (hR : R = P.R) (hjk : j + 1 ≤ C.k) (hj : j ≤ n) :
    (DomainSeq.torus C.toScales C.eM C.eM_le_mT R (j + 1) hjk).toSeqDom = P.levelSeqDom n m j hj :=
  DomainSeq.toSeqDom_torus_congr (toScales_eq_chainScales P hL hk hm) he hR _ _ _ _

end CubeSystem

/-! ### The setting of a frame -/

namespace StepFrame

variable {C : CubeSystem} (Φ : StepFrame C G)

/-- **The conclusion of `thm:minimiser` holds at the numbers of the frame** (Core
`thm:minimiser`): the numbers `Φ.c.minimiser` with the log radius `Φ.c.r`.

The frames of `exists_stepWorld_tori` and `step_density_tori` have it, by the clause `HasMinimiser`
of these theorems (`DensityConstants.HasMinimiser.isMinimalOrbit`).  It also follows from a
`StepWorld` at any step of the frame, by the field `isMinimalOrbit` of its setting
(`IsHistoryFrames.hasMinimalOrbit` for the frames of a history). -/
def HasMinimalOrbit : Prop :=
  Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG

end StepFrame

namespace ZeroCouplingSetting

variable {C : CubeSystem} (Φ : StepFrame C G)

/-- **A setting with the numbers of a frame** ([WL] `lem:infinite-volume`: the chain is formed
with the numbers of the construction): the log radius `Φ.c.r` and the numbers `Φ.c.minimiser` of
`thm:minimiser` of the frame, at which `thm:minimiser` holds (`StepFrame.HasMinimalOrbit`), with
any block exponent `e ≥ eM₁` and the separation `R = 27 + R₂ L^{eM₁}`.  The blocking factor is at
least `49` at the frames of `step_density_tori` (`StepWorld.fortyNine_le_L`).

The block exponent and the separation of the setting need not be those of the frame: the objects
on the tori of the chain do not read them (`torusLevelFunctional_congr_params`), and the
coefficient of the step functional of the frame is a moment of the chain of any setting with the
frame's log radius and numbers `a^v_0`, `a^v_1` (`DensityConstants.stepCoeff_eq_stepMoment`).
Thus we may increase `e` to satisfy any eventual property in `blockRegime`
(`eventually_ofFrame`). -/
def ofFrame (hK : Φ.HasMinimalOrbit) (h49 : 49 ≤ C.L) (e : ℕ) (he : Φ.c.minimiser.eM₁ ≤ e) :
    ZeroCouplingSetting G C.L where
  odd_L := C.odd_L
  fortyNine_le_L := h49
  r := Φ.c.r
  isLogRadius := Φ.c.hr
  K := Φ.c.minimiser
  isMinimalOrbit := hK
  e := e
  R := 27 + Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁
  twentySeven_le_R := Nat.le_add_right _ _
  eM₁_le := he
  R₂_mul_le :=
    calc Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁
        ≤ 27 + Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁ := Nat.le_add_left _ _
      _ ≤ (27 + Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁) * C.L ^ e :=
        Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)

variable (hK : Φ.HasMinimalOrbit) (h49 : 49 ≤ C.L) (e : ℕ) (he : Φ.c.minimiser.eM₁ ≤ e)

@[simp] theorem ofFrame_r : (ofFrame Φ hK h49 e he).r = Φ.c.r := rfl

@[simp] theorem ofFrame_K : (ofFrame Φ hK h49 e he).K = Φ.c.minimiser := rfl

@[simp] theorem ofFrame_e : (ofFrame Φ hK h49 e he).e = e := rfl

@[simp] theorem ofFrame_R :
    (ofFrame Φ hK h49 e he).R = 27 + Φ.c.minimiser.R₂ * C.L ^ Φ.c.minimiser.eM₁ := rfl

/-- The numbers `a^v_0` of the setting of a frame and of the frame agree. -/
theorem ofFrame_a₀v : (ofFrame Φ hK h49 e he).K.a₀v = Φ.c.a₀v := rfl

/-- The numbers `a^v_1` of the setting of a frame and of the frame agree. -/
theorem ofFrame_a₁v : (ofFrame Φ hK h49 e he).K.a₁v = Φ.c.a₁v := rfl

variable {Φ hK h49} in
/-- **What holds in the block regime holds at the settings of a frame with a large block exponent**
([WL] `lem:infinite-volume`). A property that holds for large `M = L^e` holds at
`ofFrame Φ hK h49 e he` for every large `e`. -/
theorem eventually_ofFrame {Q : ZeroCouplingSetting G C.L → Prop}
    (h : ∀ᶠ P in blockRegime G C.L, Q P) :
    ∀ᶠ e in Filter.atTop, ∀ he : Φ.c.minimiser.eM₁ ≤ e, Q (ofFrame Φ hK h49 e he) := by
  obtain ⟨Mc, hMc⟩ := eventually_blockRegime_iff.1 h
  filter_upwards [Filter.eventually_ge_atTop Mc] with e hMe he
  exact hMc _ (hMe.trans (Nat.lt_pow_self C.one_lt_L).le)

end ZeroCouplingSetting

namespace StepWorld

variable {C : CubeSystem} {Φ : StepFrame C G}

/-- The gauge group of a step world is connected ([WL] `sec:lattice-theory`),
in the form used by the first and second families in `lem:infinite-volume`. -/
theorem connectedSpace (𝒲 : StepWorld Φ) : ConnectedSpace G.carrier :=
  isConnected_iff_connectedSpace.1 𝒲.connected

/-- The blocking factor of a frame with a `StepWorld` is at least `49` (Core `lem:activity-sum`). -/
theorem fortyNine_le_L (𝒲 : StepWorld Φ) : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49

end StepWorld

end CoreLean.WilsonLoop
