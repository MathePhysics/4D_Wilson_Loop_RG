module

public import CoreLean.WilsonLoop.Core.CubeAverages
public import CoreLean.WilsonLoop.Core.MeanTransportTests
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.StageDataTests

/-!
# The deviation tests of a stage at a cube — `prop:preparatory-tests`(v)

Let `Û = U^{(m+1)}_{n,X}` be the new background of the stage `m`, `j = h + m`, with the properties
`Label.IsSmallOld.StageNewBackground` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`prop:preparatory-tests`), and `□` a cube of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`.  The set `□^{∼4}`
lies in the layer `j + 1` of the sequence of `Û`, so that `V^{(m+1)}_{j+1} = M^{j+1}(Û)` there.  By
`lem:cube-comparison` and `lem:two-averages` the reference field
`V^{(j)}_□ = M^j(U_{j+1,□}(V^{(m+1)}_{j+1}))` of the cube is near that of the component,
`V^{(j)}_X = M^j(Û)`, on `(□^{∼2})^*` (`eq:preparatory-eta1`).  At the bonds of this set with no end
in `Ω_{j+1}` the field `𝖵_j` is `V_j`, which is near `V^{(j)}_X`.

## Main statements

Under `Label.IsSmallOld.StageNewBackground`:

* `bondDeviation_cubeReferenceField_le`: `eq:preparatory-eta1`.
* `bondDeviation_stageStepField_le_of_notMem`: `eq:preparatory-deviation` at the bonds with no end
  in `Ω_{j+1}`.

Geometry (`lem:preparatory-geometry`(iii), (iv)): `Label.cubeSupport_subset_oldNbhd_sdiff`,
`Label.IsSmallOld.cubeSupport_subset_stageLocalSeq_Ω`.

## References

* Core, `prop:preparatory-tests`(v), `eq:preparatory-eta1`, `eq:preparatory-deviation`,
  `lem:preparatory-geometry`, `lem:cube-comparison`, `lem:two-averages`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup Cubes

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The cubes of the annuli of `W_j` -/

/-- **For a cube `□` of `𝗌_{j+1}` in `W_j^{∼k} \ W_j^{∼(i+1)}` the set `□^{∼l}`, `L + l ≤ L²`, lies
in `W_j^{∼(k+1)} \ W_j^{∼i}`** (Core, the proofs of `lem:box-tests` and of
`prop:preparatory-tests`(v)): it lies in the cubes of `𝗋_{j+1}` which touch that of the centre
of `□`. -/
theorem cubeSupport_subset_oldNbhd_sdiff {X : Finset (C.pi n ℓ.ord_le).Idx} {j k i : ℕ} (hj : j < n)
    {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X j k \ ℓ.oldNbhd X j (i + 1))) {l : ℕ} (hl : C.L + l ≤ C.L ^ 2) :
    cubeSupport C (j + 1) (hj.trans_le ℓ.ord_le) c l ⊆ ℓ.oldNbhd X j (k + 1) \ ℓ.oldNbhd X j i := by
  obtain ⟨h₁, h₂⟩ := mem_sdiff.1 (CubeGrid.mem_inner.1 hc (CubeGrid.centre_mem_sites c))
  rw [oldNbhd_of_lt hj, CubeGrid.mem_unionSites] at h₁ h₂
  rw [oldNbhd_of_lt hj, oldNbhd_of_lt hj]
  refine subset_sdiff.2 ⟨?_, CubeSystem.disjoint_cubeSupport_unionSites le_rfl _ c ?_ hl⟩
  · refine (CubeSystem.cubeSupport_subset_unionSites_enlarge_cubeOf le_rfl
      (hj.trans_le ℓ.ord_le) c hl).trans ?_
    rw [enlargeIter_succ]
    exact CubeGrid.unionSites_mono (enlarge_mono (singleton_subset_iff.2 h₁))
  · rwa [← enlargeIter_succ]

namespace IsSmallOld

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- `W_j^{∼10}` does not meet `Ω_{j+2}` (Core, `lem:preparatory-geometry`(iii)):
`W_j^{∼10} ⊂ W_{j+1} ⊂ X \ Ω_{j+2}` for `j + 1 < n`, and `Ω_{n+1} = ∅`. -/
theorem notMem_Ω_of_mem_oldNbhd {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X j 10) : x ∉ ℓ.Ω (j + 2) := by
  rcases (Nat.succ_le_of_lt hjn).lt_or_eq with h | h
  · have h' := oldNbhd_mono (Nat.zero_le 8) (hX.oldNbhd_subset_oldNbhd_succ hj h le_rfl hx)
    rw [← hX.sdiff_Ω (j + 1) (by omega) h] at h'
    exact (mem_sdiff.1 h').2
  · rw [ℓ.Ω_of_lt (j + 2) (by omega)]
    exact notMem_empty x

/-- **The set `□^{∼4}` of a cube `□` of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`, `j = h + m`, lies in the
domain of the index `j + 1` of the localised sequence of the stage `m + 1`** (Core, the proof of
`prop:preparatory-tests`(v)), for `R_{j+1} ≥ 8` and `M_c ≤ M₂`: it lies outside
`W_j^{∼5} ⊃ Z''_{j+1}`, and more than `M₂ R_{j+1} a_{j+1}` away from the complement of `X`, as
`□^{∼5} ⊂ X`. -/
theorem cubeSupport_subset_stageLocalSeq_Ω (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (hM₂ : 𝔫.cubeTest.eMc ≤ C.eM₂) {m : ℕ} (hm : P.oldOrder n + m < n)
    (hR : 8 ≤ C.R (P.oldOrder n + m + 1))
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 9 \ ℓ.oldNbhd X (P.oldOrder n + m) 6)) :
    cubeSupport C (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le) c 4 ⊆
      (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) := by
  have hk := hm.trans_le ℓ.ord_le
  have hj := Nat.le_add_right (P.oldOrder n) m
  have hX₁₀ := hX.oldNbhd_subset_unionSites hj hm le_rfl
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 (cubeSupport_subset_oldNbhd_sdiff hm hc (by nlinarith) hx)
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω,
    minimalΩ_of_le (Nat.succ_le_of_lt hm), mem_inter]
  refine ⟨?_, C.mem_minimalDomain_of_le_dinf (by omega) 𝔫.M₁_le 𝔫.eMc_add_two_le hk
    (fun z hz ↦ ?_) (y := x) (by simp) le_rfl⟩
  · rw [stageΩ_of_le (by omega)]
    exact (mem_reducedΩ_iff_of_mem_unionSites (by omega) (hX₁₀ hx₁)).2 fun h ↦
      hx₂ (oldNbhd_mono (by norm_num) (hX.reducedRegion_succ_subset_oldNbhd hj hm h))
  · have h : C.M₂ * C.R (P.oldOrder n + m + 1) * C.L ^ (P.oldOrder n + m + 1) ≤
        Blocks.dinf x z - 1 := by
      have h := (C.m _ hk).distGE_unionSites_enlargeIter
        (CubeGrid.refine (C.m _ hk) (C.s _ hk) {c}) 4 1 x hx z (mem_compl.2 fun h ↦ hz
          (hX₁₀ (mem_sdiff.1 (cubeSupport_subset_oldNbhd_sdiff hm hc (l := 5) (by nlinarith) h)).1))
      rwa [C.m_side, one_mul] at h
    have hpow := Nat.mul_le_mul_right (C.L ^ (P.oldOrder n + m + 1))
      (CubeSystem.four_mul_pow_add_two_le hR hM₂)
    have := Nat.pow_pos (n := P.oldOrder n + m + 1) C.L_pos
    change _ * C.L ^ (P.oldOrder n + m + 1) < _
    rw [Blocks.dinf_comm]
    rw [add_mul] at hpow ⊢
    omega

omit hX in
/-- **The bonds of `(□^{∼2})^*` with no end in `Ω_{j+1}`** (Core, the proof of
`prop:preparatory-tests`(v)), for a cube `□` of `𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`: their ends lie
in `X \ Ω_{j+1}` and outside `W_j^{∼5}`, hence have a number of the scale `j` in the cascade. -/
theorem mem_bondsWithin_cascadeLayer {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n ≤ j)
    (hjn : j < n) {c : (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.oldNbhd X j 9 \ ℓ.oldNbhd X j 6))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hjn.trans_le ℓ.ord_le) c)
    (hb' : b ∉ C.bondsMeeting j (hjn.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1))) :
    b ∈ C.bondsWithin j (hjn.trans_le ℓ.ord_le).le (ℓ.cascadeLayer P X j) := by
  have key {x : Site C.size} (hx : x ∈ cubeSupport C (j + 1) (hjn.trans_le ℓ.ord_le) c 4)
      (hx' : x ∉ ℓ.Ω (j + 1)) : x ∈ ℓ.cascadeLayer P X j := by
    obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 (cubeSupport_subset_oldNbhd_sdiff hjn hc (by nlinarith) hx)
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨hX.oldNbhd_subset_unionSites hj hjn le_rfl hx₁, hx'⟩,
      fun h ↦ hx₂ ?_⟩
    rcases hj.eq_or_lt with rfl | hj'
    · exact oldNbhd_mono (by norm_num) (cascadeInner_oldOrder (ℓ := ℓ) (P := P) ▸ h)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj'
      rw [cascadeInner_of_oldOrder_lt hj'] at h
      exact oldNbhd_mono (by norm_num) (hX.oldNbhd_subset_oldNbhd_succ (by omega) hjn (by norm_num)
        (hX.reducedRegion_succ_subset_oldNbhd (by omega) (by omega) h))
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
  exact Scales.mem_bondsWithin.2 ⟨key h₁ fun h ↦ hb' (Scales.mem_bondsMeeting.2 (Or.inl h)),
    key h₂ fun h ↦ hb' (Scales.mem_bondsMeeting.2 (Or.inr h))⟩

end Geometry

/-! ### The reference field of the cube against that of the component -/

variable [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {α ν : ℝ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}
  [NeZero N] {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
  {cA Cs cs : ℝ}

/-- **`eq:preparatory-eta1`** (Core, `prop:preparatory-tests`(v), "the cube"): let `□` be a cube of
`𝗌_{j+1}` in `W_j^{∼9} \ W_j^{∼6}`, `j = h + m`, `R_{j+1} ≥ 8`, and let `Û = U^{(m+1)}_{n,X}` have
the properties `StageNewBackground` with a bound `α` which is small as in `lem:cube-comparison` and
`lem:two-averages`.  Then at the bonds `b` of `(□^{∼2})^*`

`‖V^{(j)}_□(b) V^{(j)}_X(b)⁻¹ - 1‖ ≤ 4 K₃ C_c C_s α e^{-½ δ₂ M₂ R_{j+1}}`,

which is the Core's `η₁` for `α = 2 B₃ a_⋆`. -/
theorem StageNewBackground.bondDeviation_cubeReferenceField_le
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h' : K.TwoAveragesComparison hr hG eMc Kd Q cA) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α 0) (hα : α ≤ cA)
    (hα' : 4 * Q.Cc * (Cs * α) < cA) (hR : 8 ≤ C.R (P.oldOrder n + m + 1))
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 9 \ ℓ.oldNbhd X (P.oldOrder n + m) 6))
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ deviationBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c) :
    bondDeviation (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
          (P.oldOrder n + m + 1))) (hX.stageReferenceField hL 𝔫 m hm W) b ≤
      ENNReal.ofReal (4 * Q.K₃ * Q.Cc * (Cs * α) *
        Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1))))) := by
  have hj := hm.trans_le ℓ.ord_le
  have hfield (V : GField G (C.cellNum (P.oldOrder n + m + 1))) :
      𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 (P.oldOrder n + m) hj c V =
        (K.cubeTestParams hr hG C eMc hS.eMc_le_mT).cubeReferenceField 𝔫.𝔱
          (P.oldOrder n + m) hj c V := by rw [hS.cubeTest_eq]
  rw [hfield, CubeTestParams.cubeReferenceField_eq_fieldAverage]
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have ht : TransportRule.ofRetained C.toScales hr hG .mean = 𝔫.𝔱 := by
    rw [TransportRule.ofRetained_mean]
    exact h𝔱.symm
  have hcrit := hU.isCritical
  have hax := hU.isAxialGaugeOn
  rw [hS.a₀v_eq] at hcrit
  rw [← ht] at hax
  have hYΩ := hX.cubeSupport_subset_stageLocalSeq_Ω hL 𝔫 hS.eMc_le_eM₂ hm hR hc
  have hY : cubeSupport C _ hj c 4 ⊆ ℓ.oldNbhd X (P.oldOrder n + m) 10 :=
    (cubeSupport_subset_oldNbhd_sdiff hm hc (by nlinarith)).trans sdiff_subset
  have hYX := (hYΩ.trans (DomainSeq.Ω_anti _ (Nat.succ_pos _))).trans
    (hX.stageLocalSeq_Ω_one_subset hL 𝔫 (m + 1))
  have hp (x : Site C.size) (μ ρ : Fin 4) (hx : plaqCorners x μ ρ ⊆ cubeSupport C _ hj c 4) :=
    hU.plaqDev_le _ hj x μ ρ (hx.trans (subset_inter hYX hYΩ))
  have key := h.cubeComparison hS.isMinimalOrbit hs rfl (by omega)
    (heMc := hS.eMc_le_mT) hS.R₂_mul_M₁_le hS.eMc_le_eM₂ .mean
    le_rfl (hS.stageSupport hX hL (m + 1)) hcrit hax hj hR c (subset_inter hYX hYΩ) hp
    (V := ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
      (P.oldOrder n + m + 1)) (B := 0) (fun b hb ↦ ?_) (fun b _ ↦ by simp) hsm
  · rw [TransportRule.ofRetained_mean] at key
    have := h'.bondDeviation_le_of_cubeComparison rfl (by omega) hS.R₂_mul_M₁_le hS.eMc_le_eM₂ hsm
      (zero_le_one.trans hs.one_le) hα (by linarith) hR key (fun b _ ↦ by simp) hp hb
    rw [stageReferenceField_eq_fieldAverage_stageNewField, ← h𝔱.transport_eq] at *
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  · obtain ⟨h₁, h₂⟩ := hX.mem_layerBonds_of_subset_stageLocalSeq_Ω hL 𝔫 (m := m + 1) hj hYΩ
      (fun x hx ↦ hX.notMem_Ω_of_mem_oldNbhd (Nat.le_add_right _ _) hm (hY hx)) hb
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    have h₃ := hU.isCritical.1.2 _ hj b h₂ (hYX hb₁) (hYX hb₂)
    rw [hX.stageLocalData_of_mem hL 𝔫 hj h₁, stageNewField, SupportField.restrict_extend] at h₃
    rw [stageNewField]
    simp only [Pi.zero_apply, LieSpace.expChart_zero, one_mul]
    exact h₃.symm

/-- **`eq:preparatory-deviation` at the bonds with no end in `Ω_{j+1}`** (Core,
`prop:preparatory-tests`(v)): let `□`, `Û` and `α` be as in `bondDeviation_cubeReferenceField_le`,
let `ν` be the bound of the deviation of the data `V^{(m)}` from the averages of `Û`, and let

`ν ≤ ϑ_j`, `8 K₃ C_c C_s α e^{-½ δ₂ M₂ R_{j+1}} ≤ ϑ_{j+1}` and `ϑ_{j+1} ≤ 2 ϑ_j`.

Then `‖𝖵_j(b) V^{(j)}_□(b)⁻¹ - 1‖ ≤ 2 ϑ_j` at the bonds `b` of `(□^{∼2})^*` with no end in
`Ω_{j+1}`, for every outer variable `A`.  The first two conditions are `eq:preparatory-conditions`
for `ν` a multiple of `δ'_j` and `α` one of `a_⋆`. -/
theorem StageNewBackground.bondDeviation_stageStepField_le_of_notMem
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h' : K.TwoAveragesComparison hr hG eMc Kd Q cA) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α 0) (hα : α ≤ cA)
    (hα' : 4 * Q.Cc * (Cs * α) < cA) (hR : 8 ≤ C.R (P.oldOrder n + m + 1))
    (hν : ENNReal.ofReal ν ≤ 𝔫.ϑ (P.oldOrder n + m))
    (hαϑ : ENNReal.ofReal (8 * Q.K₃ * Q.Cc * (Cs * α) *
      Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (P.oldOrder n + m + 1))))) ≤ 𝔫.ϑ (P.oldOrder n + m + 1))
    (hϑ : 𝔫.ϑ (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ϑ (P.oldOrder n + m))
    (A : Fin 4 × Site (C.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG)
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      (ℓ.oldNbhd X (P.oldOrder n + m) 9 \ ℓ.oldNbhd X (P.oldOrder n + m) 6))
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ deviationBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c)
    (hb' : b ∉ C.bondsMeeting (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
      (ℓ.Ω (P.oldOrder n + m + 1))) :
    bondDeviation (ℓ.stageStepField X 𝔫 (P.oldOrder n + m) hm A W)
        (𝔫.cubeTest.cubeReferenceField 𝔫.𝔱 (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) c
          (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
            (P.oldOrder n + m + 1))) b ≤ 2 * 𝔫.ϑ (P.oldOrder n + m) := by
  have h₁ := hU.bondDeviation_le
    (hX.mem_bondsWithin_cascadeLayer hL (Nat.le_add_right _ _) hm hc hb hb')
  have h₂ := hU.bondDeviation_cubeReferenceField_le hS h𝔱 h h' hs hsm hα hα' hR hc hb
  rw [bondDeviation_comm] at h₂
  rw [bondDeviation_congr (V' := W (P.oldOrder n + m)) (ite_eq_right hb') rfl, two_mul]
  refine (bondDeviation_le_add _ (hX.stageReferenceField hL 𝔫 m hm W) _ b).trans
    (add_le_add (h₁.trans hν) (h₂.trans ?_))
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1
    (le_trans (le_of_eq ?_) (hαϑ.trans hϑ))
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end IsSmallOld

end Label

end CoreLean.WilsonLoop
