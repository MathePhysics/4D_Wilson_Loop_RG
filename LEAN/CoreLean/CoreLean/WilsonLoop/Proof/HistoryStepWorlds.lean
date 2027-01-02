module

public import CoreLean.WilsonLoop.Core.ConstructionRun
public import CoreLean.WilsonLoop.Core.StepDensityTheorem
public import CoreLean.WilsonLoop.Proof.CoreRunBridges
public import CoreLean.WilsonLoop.Proof.FrameChainSetting
public import CoreLean.WilsonLoop.Proof.RunBackgroundPair

/-!
# Frames of the Core on all larger tori for the histories of a tube

[WL] `prop:construction-admissible` applies Core `thm:step-density` to the histories of a tube,
with constants which depend neither on the tube nor on the history, the order or the torus, and
[WL] `lem:infinite-volume`(i) takes half the side of each torus as the reference length of the
coefficients.  This file is the specialisation of the Core's choice of the constants on all tori
(`exists_stepWorld_tori_uniform`) to these data: the input to the induction on the step, before a
run is constructed.

## Main definitions

* `HasStepWorldTori`: the last universal clause of `exists_stepWorld_tori_uniform`, for given
  threshold data and given constants of the terms, and any lower bound of the exponent of `M₂`.
* `HasStepWorldToriWith`: the same with a property of the frames, such as that their constants have
  given numbers of `thm:minimiser` and a given block size `M_c`, and that they have given numbers of
  the bases of the pairs.
* `ParameterConstants.TubeSetting.IsHistoryFrames`: a family of frames on all larger tori belongs
  to a history of the tube, with half the side as the reference length.

## Main statements

* `StepFrame.IsFor.abs_inv_sq_sub_le`: a frame at the numbers of a history has the bound
  `|g_{j-1}⁻² - g_j⁻²| ≤ b^* + C_W` on the decrements, in the form of `StepWorld.stepHolds`.
* `HasStepWorldTori.exists_isHistoryFrames`: at given numbers with the clause, there are frames for
  every history on every torus which admits the last step;
  `HasStepWorldToriWith.exists_isHistoryFrames` is the version with a property of the frames.
* `ParameterConstants.TubeSetting.IsHistoryFrames.hasMinimalOrbit`: `thm:minimiser` holds at the
  numbers of any such frames, if there is a step.
* `ParameterConstants.TubeSetting.IsHistoryFrames.seqAgree`: the spaces of pairs of the frames do
  not depend on the reference sequence.
* `exists_isHistoryFrames_tori`: the constants of the Core exist in the order of
  `exists_stepWorld_tori_uniform`, for constants of the construction chosen before `γ`; the frames
  have the numbers of `thm:minimiser` and the block size `M_c` which are fixed with `L` and `G`, and
  given numbers of the bases of the pairs.

## Implementation notes

* **The block size `M₂`.**  As in Core `def:parameters`, `M₂ = L^{eM₂}` is any block size with
  `M_c ≤ M₂` and `L² M₂ ≤ M`: the Core gives `M_c = L^{eMc}` with `eMc + 2 ≤ e`, the second
  condition is the field `eM₂_add_two_le` of `PreCouplingConstants`, and `eMc ≤ C.eM₂` is a lower
  bound on `M₂` which the constants `C` of [WL] can meet together with their own.
* **The numbers of the minimiser** are not a field of `IsHistoryFrames`: that the frames have the
  given ones (`DensityConstants.HasMinimiser`) is a separate conclusion, and then `thm:minimiser`
  holds at them with no condition on the number of steps (`HasMinimiser.isMinimalOrbit`).  It fixes
  `M_c`, so it is not part of `HasStepWorldTori`, where `ec` is only a lower bound of the exponent
  of `M₂` and may be raised.
* **The numbers of the bases of the pairs** (`StepFrame.nb`, Core `def:chain-base`) are given, as
  in the Core's theorem; like the minimiser they enter through the property of the frames of
  `HasStepWorldToriWith`, so that `HasStepWorldTori` asks nothing about them.
* **One choice of the step constants** serves all the steps and all the tori of a history
  (`IsHistoryFrames.exists_stepConsts`), as a run asks for (`StepFrame.Run`).
* **The bound `b` of the decrements** is chosen before `γ`, and the window constant `C_W` belongs to
  the tube, so `b^* + C_W ≤ b` is a hypothesis on the tube ([WL] `app:constants`, stage 6:
  `b̄ = b^* + C_W`).
* **The equality `q₁ = q₀`** is a hypothesis of the Core's theorem, and the choice of [WL]
  `app:constants`, stage 0.  `ConstructionExponents.IsStageZero` asks only for `q₀ ≤ q₁ < q₀ + r`,
  so the equality is a separate hypothesis; the exponents `ConstructionExponents.wl` have it.

## References

* [WL] `prop:construction-admissible`, `lem:infinite-volume`(i), `app:constants`.
* Core `def:parameters`, `def:admissible`, `thm:step-density`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The decrements at the numbers of a history -/

/-- **The decrements of the couplings of a frame at a history** ([WL]
`prop:construction-admissible`): a frame, on any torus, at the numbers of the steps of a history of
the tube has `|g_{j-1}⁻² - g_j⁻²| ≤ b` for `1 ≤ j ≤ k`, if `b^* + C_W ≤ b`.  This is the hypothesis
on the decrements of `StepWorld.stepHolds` (Core `thm:step-density`) at every order `n ≤ k`. -/
theorem StepFrame.IsFor.abs_inv_sq_sub_le {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
    {x : ℕ → ℝ} {C : CubeSystem} {Φ : StepFrame C G} {κ κ₀ E₀c cθ ch b : ℝ}
    (h : Φ.IsFor ((S.parameterSystem x).stepNumbers S.ref) κ κ₀ E₀c cθ ch)
    (hx : S.tube.IsHistory S.K S.k x) (hb : PC.bUpp + S.tube.CW ≤ b) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ S.k) :
    |(Φ.s.g (j - 1) ^ 2)⁻¹ - (Φ.s.g j ^ 2)⁻¹| ≤ b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hd := (hx.abs_sub_le hjk).trans hb
  simp only [zpow_neg, zpow_ofNat] at hd
  rw [h.s_eq]
  exact hd

/-! ### The clause of the Core on all tori -/

variable (G) in
/-- **The last universal clause of `exists_stepWorld_tori_uniform`** (Core `thm:step-density`),
at given threshold data `D` with `γ` in the place of `D.γ`, block exponent `e` of `M`, lower bound
`ec` of the exponent of `M₂` (that of `M_c`, or a larger one), rates `κ` and `κ₀`, constants
`E^c_0`, `c_θ` and `c_h` of the terms, and a bound `b` of the decrements: for every cube system with
`M₂ ≥ L^{ec}` and all admissible numbers of the steps there are frames on all larger tori, with
arbitrary reference lengths between `M` and the side, classes of relic terms, numbers of the
operations and smallness of the boxes, and one choice of the constants of the step for all the steps
on all these tori. The numbers of the bases of the pairs, which the Core also prescribes, are left
free here (`HasStepWorldToriWith` prescribes them). -/
def HasStepWorldTori [ConnectedSpace G.carrier] (L : ℕ) (D : ThresholdData) (e ec : ℕ)
    (κ κ₀ E₀c cθ ch b γ : ℝ) (hγ : 0 < γ) : Prop :=
  ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
    C.L = L → C.eM = e → ec ≤ C.eM₂ →
    20 * C.M * C.L ^ C.k < C.size → (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) →
    s.κs ≤ 1 / 4 →
    ∀ ℓr : ∀ m, C.mT ≤ m → ℝ, (∀ m h, (C.M : ℝ) ≤ ℓr m h ∧ ℓr m h ≤ ellT C.L m) →
    ∀ (𝓕 : ∀ m h, RelicClasses N (C.onTorus m h)) (op : ℕ → ROperationParams) (s₀ : ℝ),
    ∃ Φ : ∀ m (h : C.mT ≤ m), StepFrame (C.onTorus m h) G,
      (∀ m h, (Φ m h).IsFor s κ κ₀ E₀c cθ ch ∧ (Φ m h).ℓr = ℓr m h ∧
        (Φ m h).Sp.relicFamilies = 𝓕 m h ∧ (Φ m h).c.op = op ∧ (Φ m h).c.boxSmallness = s₀ ∧
        ∀ q, (Φ m h).Sp.relicNumber q = relicCount (C.onTorus m h) s.ĝ q.1) ∧
      ∃ K : StepConsts G, ∀ n (hk : n < C.k) m h,
        (Φ m h).SeqAgree ((Φ m h).atStep (C := C.onTorus m h) hk).D₀ ∧
        ∃ 𝒲 : StepWorld ((Φ m h).atStep (C := C.onTorus m h) hk),
          𝒲.consts = K ∧ StepRegionNums (C := C.onTorus m h) 𝒲 hk b

/-- **The clause of `exists_stepWorld_tori_uniform` with a property of the frames** (Core
`thm:step-density`): as `HasStepWorldTori`, and all the frames have the property `P`.  The Core
gives it for the frames whose constants have the numbers of `thm:minimiser` and the block size `M_c`
fixed with `L` and `G` (`DensityConstants.HasMinimiser`), at the exponent `ec` of this `M_c`, and
which have given numbers of the bases of the pairs (`StepFrame.nb`). -/
def HasStepWorldToriWith [ConnectedSpace G.carrier]
    (P : ∀ {C : CubeSystem}, StepFrame C G → Prop) (L : ℕ) (D : ThresholdData) (e ec : ℕ)
    (κ κ₀ E₀c cθ ch b γ : ℝ) (hγ : 0 < γ) : Prop :=
  ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
    C.L = L → C.eM = e → ec ≤ C.eM₂ →
    20 * C.M * C.L ^ C.k < C.size → (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) →
    s.κs ≤ 1 / 4 →
    ∀ ℓr : ∀ m, C.mT ≤ m → ℝ, (∀ m h, (C.M : ℝ) ≤ ℓr m h ∧ ℓr m h ≤ ellT C.L m) →
    ∀ (𝓕 : ∀ m h, RelicClasses N (C.onTorus m h)) (op : ℕ → ROperationParams) (s₀ : ℝ),
    ∃ Φ : ∀ m (h : C.mT ≤ m), StepFrame (C.onTorus m h) G,
      (∀ m h, (Φ m h).IsFor s κ κ₀ E₀c cθ ch ∧ P (Φ m h) ∧ (Φ m h).ℓr = ℓr m h ∧
        (Φ m h).Sp.relicFamilies = 𝓕 m h ∧ (Φ m h).c.op = op ∧ (Φ m h).c.boxSmallness = s₀ ∧
        ∀ q, (Φ m h).Sp.relicNumber q = relicCount (C.onTorus m h) s.ĝ q.1) ∧
      ∃ K : StepConsts G, ∀ n (hk : n < C.k) m h,
        (Φ m h).SeqAgree ((Φ m h).atStep (C := C.onTorus m h) hk).D₀ ∧
        ∃ 𝒲 : StepWorld ((Φ m h).atStep (C := C.onTorus m h) hk),
          𝒲.consts = K ∧ StepRegionNums (C := C.onTorus m h) 𝒲 hk b

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The frames of a history on all larger tori** ([WL] `prop:construction-admissible`,
`lem:infinite-volume`(i); Core `thm:step-density`): the frames `Φ m h` on the tori of side `2 L^m`,
`m ≥ m_𝕋`, are at the numbers of the steps of the history `x`, with half the side as the reference
length and with the given classes of relic terms, numbers of the operations and smallness of the
boxes; the decrements of their couplings are at most `b`; and one choice of the constants of the
step serves all the steps on all the tori. -/
structure IsHistoryFrames [ConnectedSpace G.carrier] (S : PC.TubeSetting) (x : ℕ → ℝ)
    (κ κ₀ E₀c cθ ch b : ℝ) (𝓕 : ∀ m h, RelicClasses N (S.cubeSystem.onTorus m h))
    (op : ℕ → ROperationParams) (s₀ : ℝ)
    (Φ : ∀ m (h : S.cubeSystem.mT ≤ m), StepFrame (S.cubeSystem.onTorus m h) G) : Prop where
  /-- The frames are at the numbers of the steps of the history. -/
  isFor : ∀ m h, (Φ m h).IsFor ((S.parameterSystem x).stepNumbers S.ref) κ κ₀ E₀c cθ ch
  /-- The reference length is half the side ([WL] `lem:infinite-volume`(i)). -/
  refLength_eq : ∀ m h, (Φ m h).ℓr = ellT L m / 2
  /-- The classes of the relic terms are the given ones. -/
  relicFamilies_eq : ∀ m h, (Φ m h).Sp.relicFamilies = 𝓕 m h
  /-- The number of the relic terms is `𝒩_X` (Core `def:density`). -/
  relicNumber_eq : ∀ m h q,
    (Φ m h).Sp.relicNumber q = relicCount (S.cubeSystem.onTorus m h) S.ref q.1
  /-- The numbers of the operations are the given ones. -/
  op_eq : ∀ m h, (Φ m h).c.op = op
  /-- The smallness of the boxes is the given one. -/
  boxSmallness_eq : ∀ m h, (Φ m h).c.boxSmallness = s₀
  /-- The decrements of the couplings, in the form of `StepWorld.stepHolds` at the order `S.k`. -/
  abs_inv_sq_sub_le : ∀ m h j, 1 ≤ j → j ≤ S.k →
    |((Φ m h).s.g (j - 1) ^ 2)⁻¹ - ((Φ m h).s.g j ^ 2)⁻¹| ≤ b
  /-- One choice of the constants of the step serves all the steps on all the tori. -/
  exists_stepConsts : ∃ K : StepConsts G, ∀ n (hk : n < S.k) m h,
    (Φ m h).SeqAgree ((Φ m h).atStep (C := S.cubeSystem.onTorus m h) hk).D₀ ∧
    ∃ 𝒲 : StepWorld ((Φ m h).atStep (C := S.cubeSystem.onTorus m h) hk),
      𝒲.consts = K ∧ StepRegionNums (C := S.cubeSystem.onTorus m h) 𝒲 hk b

/-- **`thm:minimiser` holds at the numbers of the frames of a history** (Core `thm:minimiser`), if
there is a step: the setting of the step at any order contains this statement, and the change of the
reference sequence keeps the constants of the frame. -/
theorem IsHistoryFrames.hasMinimalOrbit [ConnectedSpace G.carrier] {S : PC.TubeSetting}
    {x : ℕ → ℝ} {κ κ₀ E₀c cθ ch b s₀ : ℝ}
    {𝓕 : ∀ m h, RelicClasses N (S.cubeSystem.onTorus m h)} {op : ℕ → ROperationParams}
    {Φ : ∀ m (h : S.cubeSystem.mT ≤ m), StepFrame (S.cubeSystem.onTorus m h) G}
    (hΦ : S.IsHistoryFrames x κ κ₀ E₀c cθ ch b 𝓕 op s₀ Φ) (hk : 0 < S.k) (m : ℕ)
    (h : S.cubeSystem.mT ≤ m) : (Φ m h).HasMinimalOrbit := by
  obtain ⟨K, hK⟩ := hΦ.exists_stepConsts
  obtain ⟨-, 𝒲, -, -⟩ := hK 0 hk m h
  exact 𝒲.setting.isMinimalOrbit

/-- **The spaces of pairs of the frames of a history do not depend on the reference sequence** (Core
`def:pair-space`, `thm:step-density`): those of each frame agree with those over the reference
sequence of every step. This is the clause `IsHistoryCoreRun.seqAgree` of a run on such a frame. -/
theorem IsHistoryFrames.seqAgree [ConnectedSpace G.carrier] {S : PC.TubeSetting}
    {x : ℕ → ℝ} {κ κ₀ E₀c cθ ch b s₀ : ℝ}
    {𝓕 : ∀ m h, RelicClasses N (S.cubeSystem.onTorus m h)} {op : ℕ → ROperationParams}
    {Φ : ∀ m (h : S.cubeSystem.mT ≤ m), StepFrame (S.cubeSystem.onTorus m h) G}
    (hΦ : S.IsHistoryFrames x κ κ₀ E₀c cθ ch b 𝓕 op s₀ Φ) (m : ℕ) (h : S.cubeSystem.mT ≤ m)
    (j : ℕ) (hj : j < S.k) :
    (Φ m h).SeqAgree ((Φ m h).atStep (C := S.cubeSystem.onTorus m h) hj).D₀ := by
  obtain ⟨_, hK⟩ := hΦ.exists_stepConsts
  exact (hK j hj m h).1

end ParameterConstants.TubeSetting

open ParameterConstants.TubeSetting in
/-- **Frames for every history on all larger tori, with a property of the frames** ([WL]
`prop:construction-admissible`, `lem:infinite-volume`(i); Core `thm:step-density`): as
`HasStepWorldTori.exists_isHistoryFrames`, from the clause of the Core with a property `P` of the
frames, which the frames of the history then have. -/
theorem HasStepWorldToriWith.exists_isHistoryFrames [ConnectedSpace G.carrier] {L : ℕ}
    {PC : ParameterConstants L} {P : ∀ {C : CubeSystem}, StepFrame C G → Prop} {ec : ℕ}
    {κ κ₀ E₀c cθ ch b γ : ℝ} {hγ : 0 < γ}
    (H : HasStepWorldToriWith P L PC.admissibleConstants.thresholdData PC.m ec κ κ₀ E₀c cθ ch b γ
      hγ)
    (hec : ec ≤ PC.eM₂) (hle : PC.γ ≤ γ) (hL : 5 ≤ L) (hκs : PC.κs ≤ 1 / 4)
    {S : PC.TubeSetting} (hS : S.Admits) (hb : PC.bUpp + S.tube.CW ≤ b) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x)
    (𝓕 : ∀ m h, RelicClasses N (S.cubeSystem.onTorus m h)) (op : ℕ → ROperationParams) (s₀ : ℝ) :
    ∃ Φ : ∀ m (h : S.cubeSystem.mT ≤ m), StepFrame (S.cubeSystem.onTorus m h) G,
      S.IsHistoryFrames x κ κ₀ E₀c cθ ch b 𝓕 op s₀ Φ ∧ ∀ m h, P (Φ m h) := by
  have hℓ (m : ℕ) (h : S.cubeSystem.mT ≤ m) :
      (S.cubeSystem.M : ℝ) ≤ ellT L m / 2 ∧ ellT L m / 2 ≤ ellT L m := by
    obtain ⟨h₁, h₂⟩ := hS.refLength_mem_window h
    exact ⟨(le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)).trans h₁, h₂⟩
  obtain ⟨Φ, hΦ, hstep⟩ := H S.cubeSystem ((S.parameterSystem x).stepNumbers S.ref)
    (isAdmissible_stepNumbers_of_le hx hγ fun j _ ↦ (S.tube.ref_le_gamma _).trans hle)
    rfl rfl hec hS.twenty_mul_lt_size (fun _ ↦ hS.fiveHundredSixteen_mul_le_size hL) hκs
    (fun m _ ↦ ellT L m / 2) hℓ 𝓕 op s₀
  choose hFor hP hRef hFam hOp hBox hNum using hΦ
  exact ⟨Φ,
    { isFor := hFor
      refLength_eq := hRef
      relicFamilies_eq := hFam
      relicNumber_eq := hNum
      op_eq := hOp
      boxSmallness_eq := hBox
      abs_inv_sq_sub_le := fun m h _ hj hjk ↦ (hFor m h).abs_inv_sq_sub_le hx hb hj hjk
      exists_stepConsts := hstep }, hP⟩

open ParameterConstants.TubeSetting in
/-- **Frames for every history on all larger tori, at given numbers** ([WL]
`prop:construction-admissible`, `lem:infinite-volume`(i); Core `thm:step-density`): if the clause of
the Core holds at the threshold data of the constants `PC` and an `ec ≤ eM₂`, with any `γ ≥ PC.γ` in
the place of `PC.γ`, then for every tube setting which admits the last step, with `b^* + C_W ≤ b`,
and every history of its tube there are frames on all larger tori with half the side as the
reference length, for arbitrary classes of relic terms, numbers of the operations and smallness of
the boxes. -/
theorem HasStepWorldTori.exists_isHistoryFrames [ConnectedSpace G.carrier] {L : ℕ}
    {PC : ParameterConstants L} {ec : ℕ} {κ κ₀ E₀c cθ ch b γ : ℝ} {hγ : 0 < γ}
    (H : HasStepWorldTori G L PC.admissibleConstants.thresholdData PC.m ec κ κ₀ E₀c cθ ch b γ hγ)
    (hec : ec ≤ PC.eM₂) (hle : PC.γ ≤ γ) (hL : 5 ≤ L) (hκs : PC.κs ≤ 1 / 4)
    {S : PC.TubeSetting} (hS : S.Admits) (hb : PC.bUpp + S.tube.CW ≤ b) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x)
    (𝓕 : ∀ m h, RelicClasses N (S.cubeSystem.onTorus m h)) (op : ℕ → ROperationParams) (s₀ : ℝ) :
    ∃ Φ : ∀ m (h : S.cubeSystem.mT ≤ m), StepFrame (S.cubeSystem.onTorus m h) G,
      S.IsHistoryFrames x κ κ₀ E₀c cθ ch b 𝓕 op s₀ Φ := by
  have H' : HasStepWorldToriWith (G := G) (fun _ ↦ True) L PC.admissibleConstants.thresholdData
      PC.m ec κ κ₀ E₀c cθ ch b γ hγ := by
    intro C s hs hCL he hM₂ hsize hR hκ ℓr hℓ 𝓕 op s₀
    obtain ⟨Φ, hΦ, hstep⟩ := H C s hs hCL he hM₂ hsize hR hκ ℓr hℓ 𝓕 op s₀
    exact ⟨Φ, fun m h ↦ ⟨(hΦ m h).1, trivial, (hΦ m h).2⟩, hstep⟩
  obtain ⟨Φ, hΦ, -⟩ := H'.exists_isHistoryFrames hec hle hL hκs hS hb hx 𝓕 op s₀
  exact ⟨Φ, hΦ⟩

/-- **The constants of the Core for the histories of the tubes** ([WL]
`prop:construction-admissible`, `app:constants`; Core `thm:step-density`), in the order of
`exists_stepWorld_tori_uniform`: there are numbers `Kₘ` at which `thm:minimiser` holds and a block
size `M_c = L^{eMc}` such that for `κ ≥ κ₁`, `κ₀ > 8` and `M = L^e` large, `L² M_c ≤ M` and there is
a bound `c_A` of `A₁ / A₀` such that for all constants `C` of the construction chosen before `γ`
with this `M` and `M₂ ≥ M_c`, the inequalities of stage 0, `q₁ = q₀`, `A₁ ≤ c_A A₀` and `κ_s ≤ 1/4`,
and every bound `b ≥ 0` there are constants `E^c_0`, `c_θ`, `c_h` and a bound `γ₅` with which for
every `γ ≤ γ₅` which is small for `C`, every tube of the class with `b^* + C_W ≤ b`, every torus
which admits the last step, and every history there are frames on all larger tori
(`IsHistoryFrames`) with the numbers `Kₘ` and `M_c` of the minimiser and given numbers `nb` of the
bases of the pairs.

The numbers `Kₘ`, `eMc`, `κ`, `κ₀`, `c_A`, `E^c_0`, `c_θ`, `c_h` and `γ₅` are uniform in the tube,
the cutoff, the order, the history and the torus. The step constants and the other numbers of the
frames (`E₀`, `ᾱ₀`, `ᾱ₁`, `B₀`, `f_R` and those of the reference coefficients) are chosen after the
history, where [WL] `prop:construction-admissible` has all the constants uniform
(`MathePhysics/4D_Wilson_Loop_RG#95`). -/
theorem exists_isHistoryFrames_tori (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    (hLo : Odd L) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ),
      Kₘ.IsMinimalOrbit hr hG ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
    eMc + 2 ≤ e ∧ ∃ cA : ℝ, 0 < cA ∧
    ∀ C : PreCouplingConstants L, C.m = e → eMc ≤ C.eM₂ → C.toConstructionExponents.IsStageZero →
      C.q₁ = C.q₀ → C.A₁ ≤ cA * C.A₀ → C.κs ≤ 1 / 4 → ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < γ₅ ∧
    ∀ (γ : ℝ) (hγ : C.IsSmallCoupling γ), γ ≤ γ₅ →
    ∀ S : (C.toParameterConstants γ hγ).TubeSetting, S.Admits → C.bUpp + S.tube.CW ≤ b →
    ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x →
    ∀ (𝓕 : ∀ m h, RelicClasses N (S.cubeSystem.onTorus m h)) (op : ℕ → ROperationParams) (s₀ : ℝ)
      (nb : BaseNumbers),
    ∃ Φ : ∀ m (h : S.cubeSystem.mT ≤ m), StepFrame (S.cubeSystem.onTorus m h) G,
      S.IsHistoryFrames x κ κ₀ E₀c cθ ch b 𝓕 op s₀ Φ ∧
        ∀ m h, (Φ m h).c.HasMinimiser Kₘ eMc ∧ (Φ m h).nb = nb := by
  obtain ⟨r, hr, Kₘ, eMc, hKₘ, _, κ₁, H⟩ := exists_stepWorld_tori_uniform G hG hsimple hL hLo
    (Q := fun _ _ _ ↦ True) fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial
  refine ⟨r, hr, Kₘ, eMc, hKₘ, κ₁, fun κ κ₀ hκ hκ₀ ↦ ?_⟩
  obtain ⟨e₀, H⟩ := H κ κ₀ hκ hκ₀
  refine ⟨e₀, fun e he ↦ ?_⟩
  obtain ⟨hMc, cA, hcA, H⟩ := H e he
  refine ⟨hMc, cA, hcA, fun C hm hm₂ hC hq hA hκs b hb ↦ ?_⟩
  -- the threshold data at an auxiliary small coupling; the Core replaces its `γ`
  obtain ⟨γ₁, hγ₁⟩ := C.eventually_isSmallCoupling.exists
  have hr₂ : (2 : ℝ) ≤ C.r := by exact_mod_cast C.two_le_r
  obtain ⟨E₀c, cθ, ch, γ₅, hE, hθ, hh, hγ₅, H⟩ :=
    H (C.toParameterConstants γ₁ hγ₁).admissibleConstants.thresholdData
      (lt_trans (by norm_num) hC.thirtySeven_div_two_lt_p₀)
      (lt_of_le_of_lt (by change C.p₀ + 2 ≤ C.p₀ + 3 * C.r; linarith) hC.p₀_add_three_mul_r_lt)
      (C.p₀_add_cascadeExponent_add_one_lt_q₀ hC) hq hA b hb
  refine ⟨E₀c, cθ, ch, γ₅, hE, hθ, hh, hγ₅, fun γ hγ hle S hS hbS x hx 𝓕 op s₀ nb ↦ ?_⟩
  subst hm
  have hT : HasStepWorldToriWith (fun Φ ↦ Φ.c.HasMinimiser Kₘ eMc ∧ Φ.nb = nb) L
      (C.toParameterConstants γ hγ).admissibleConstants.thresholdData C.m eMc κ κ₀ E₀c cθ ch b γ
      hγ.γ_pos := by
    intro C' s hs hCL he hM₂ hsize hR hκ ℓr hℓ 𝓕' op' s₀'
    obtain ⟨Φ, hΦ, hstep⟩ :=
      H γ hγ.γ_pos hle C' s hs hCL he hM₂ hsize hR hκ ℓr hℓ 𝓕' op' s₀' nb
    choose hFor hMin hRef hFam hOp hBox hNb hNum using hΦ
    exact ⟨Φ, fun m h ↦ ⟨hFor m h, ⟨hMin m h, hNb m h⟩, hRef m h, hFam m h, hOp m h, hBox m h,
      hNum m h⟩, hstep⟩
  exact hT.exists_isHistoryFrames hm₂ le_rfl ((by norm_num : 5 ≤ 49).trans hL) hκs hS hbS hx 𝓕 op s₀

end CoreLean.WilsonLoop

end
