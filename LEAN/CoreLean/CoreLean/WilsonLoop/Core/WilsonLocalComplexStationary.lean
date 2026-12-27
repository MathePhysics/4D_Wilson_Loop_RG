module

public import CoreLean.WilsonLoop.Core.LabelActionStationary
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexOrders

/-!
# The first order of the lumped action in the fields of the stages

Step B, (B1)(i) of the proof of `prop:wilson-local-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): `∑_{p ⊂ X} f'_p = 0` for the directions `δB_j`, at
every `𝔠`.  This is the stationarity of the action of `c^{(0)}_X` in the coordinates of the stages
(`HasSupportMovedMinimiser.exists_hasFDerivAt_action_pairLabelConfig`) at the data of the last stage
for the averages `e^{i𝔠}V` and any box field `B'`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasFDerivAt_lumpedAction_stage`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(i)), `lem:label-data-complex`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
  {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- **The first order of the action on `X` in the fields `B_j` vanishes** (Core,
`prop:wilson-local-complex`, Step B, (B1)(i)): there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every
`a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with
the following property.  In the setting of `prop:box-pair` at `r_⋄`, with
`K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, let `Z` be the real centre with the averages `V` and vanishing
fields, with regular data.  Then for all `𝔠` and `B'` with `‖𝔠‖_∞, ‖B'‖_∞ ≤ r_⋄` the action of
`c^{(0)}_X` on all the plaquettes of `X`, at the averages `e^{i𝔠}V` and the fields
`(B', (g_jB_j)_j)`, has the derivative `0` in `(g_jB_j)_j` at `0`.  The Core has the case
`B' = 0`. -/
theorem HasSupportMovedMinimiser.exists_hasFDerivAt_lumpedAction_stage
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) {rd : ℝ}, 0 < rd →
      (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀ →
      ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) rd V →
      ∀ {R : SignedPerm (Fin 4)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V V.toConfig 0 F →
      Z.coord = (fun _ _ ↦ 0) → hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {B' : hX.BoxCoordinates hL hG},
      ‖𝔠‖ ≤ rd → ‖B'‖ ≤ rd →
      HasFDerivAt (fun A : ℓ.ComplexStageCoordinates P.toOperationParams X hG ↦
        hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F 1 (𝔠, (B', A)))
        (0 : _ →L[ℂ] ℂ) 0 := by
  obtain ⟨c₁, hc₁, hlast⟩ := hbox.exists_isMoveOn_lastStageData hC₂₄
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := hS.exists_hasFDerivAt_action_pairLabelConfig hMc
  refine ⟨max 32 Kc, c₀, hKc.trans (le_max_right _ _), hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha ha₀
  refine ⟨min c (min c₁ c₁₄), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rd hrd h16 h5 V hV R F Z hZd hZc hZ hsm 𝔠 B' h𝔠 hB'
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  obtain ⟨hsm, hsm₁⟩ := le_min_iff.1 hsm
  have hK32 : (32 : ℝ) ≤ max 32 Kc := le_max_left _ _
  have hK₁ : (1 : ℝ) ≤ max 32 Kc := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + C₂₄ * (C.M : ℝ) ^ 7) * rd := ⟨_, rfl⟩
  rw [← hx] at hsm hsm₁
  have hx₀ : 0 < x := by rw [hx]; positivity
  have hxsm : C₂₄ * (C.M : ℝ) ^ 7 * rd ≤ min c₁ c₁₄ :=
    calc C₂₄ * (C.M : ℝ) ^ 7 * rd ≤ x := by rw [hx]; nlinarith
      _ ≤ max 32 Kc ^ (P.depth + 1) * x := le_mul_of_one_le_left hx₀.le (one_le_pow₀ hK₁)
      _ ≤ _ := hsm₁
  have hnear := Label.IsSmallOld.isNearRealFields_zero (hX := hX) (hL := hL) V (c := 𝔠)
    (x := (B', 0)) (r := rd) h𝔠 (by rw [Prod.norm_mk, norm_zero]; exact max_le hB' hrd.le)
  have hW := hlast C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX rd rd hrd
    le_rfl h16 h5 (hxsm.trans (min_le_right _ _)) (hxsm.trans (min_le_left _ _)) V hV R _
    hnear.isMoveOn _ 0 F (fun i hi b _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hc₁.le⟩)
    hnear.box
  -- the data of the last stage, a move of those of the centre
  obtain ⟨W, hWdef⟩ : ∃ W, W = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ rd R V (𝔠.move V)
    B'.toField F := ⟨_, rfl⟩
  have hW' (i) (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      (Z.data.toComplex i) (max 32 Kc * x) (W i) := by
    rw [hZd, hWdef]
    refine (hW i hi).mono subset_rfl ?_
    rw [mul_assoc, ← hx]
    exact mul_le_mul_of_nonneg_right hK32 hx₀.le
  have hy : Kc ^ P.depth * (max 32 Kc * x) ≤ c := by
    refine le_trans ?_ hsm
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _)
      (by positivity)
  have key := H h𝔫 h𝔱 hZ (y := max 32 Kc * x) (by positivity) hy (fun m hm ↦ by
    rw [hZc, Label.StageCoordinates.toForms, map_zero, norm_zero]
    positivity) hW'
  have hfun : (fun A : ℓ.ComplexStageCoordinates P.toOperationParams X hG ↦
      hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F 1 (𝔠, (B', A))) =
        fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1
          (hX.pairLabelConfig hL 𝔫 Z W A.toForms 0) := by
    rw [hWdef]
    rfl
  rw [hfun]
  exact key

end CoreLean.WilsonLoop
