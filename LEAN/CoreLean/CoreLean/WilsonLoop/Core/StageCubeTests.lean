module

public import CoreLean.WilsonLoop.Core.PlaquetteTestAction
public import CoreLean.WilsonLoop.Core.StageCascadeStep
public import CoreLean.WilsonLoop.Core.StageCubes

/-!
# The tests of the cubes at a stage — `prop:preparatory-tests`(ii), (iii)

Where the factors of the stage `m`, `j = h + m`, do not vanish, the cubes `□` of `𝗌_j` in
`X ∩ (Ω_j^{∼4} \ Ω_{j+1}^∼)` pass their test at the fields `V^{(m)}_j`, and those of `𝗌_{j+1}` in
`X ∩ (Ω_{j+1}^{∼4} \ Ω_{j+2}^∼)` at the fields `V^{(m+1)}_{j+1}` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:preparatory-tests`(ii), (iii)).  In `□^{∼4}` the
field is `e^{iB}` times the average of `Û = U^{(m+1)}_{n,X}`, with the function `B` of
`eq:preparatory-b` for (ii) and `B = 0` for (iii).  So `lem:cube-comparison` bounds the plaquettes
of the minimal configuration of the cube by those of `Û`, which `χ^{(m+1)}_X` bounds by the
thresholds of the cascade.

## Main statements

* `Label.IsSmallOld.plaqDev_le_exp_mul_cascadeThreshold`: the plaquettes where `χ^{(m)}_X ≠ 0` are
  at most `e^{κ_s} T_m(p)` (`eq:preparatory-cascade`).
* `Label.IsSmallOld.StageNewBackground.test_le_add`: the test of a cube against the plaquettes
  of `Û`.
* `Label.IsSmallOld.StageNewBackground.test_le`: (ii).
* `Label.IsSmallOld.StageNewBackground.test_succ_le`: (iii).

## References

* Core, `prop:preparatory-tests`(ii), (iii), `eq:preparatory-cascade`, `lem:cube-comparison`,
  `lem:preparatory-geometry`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- The conditions of `lem:cube-comparison` for a bound `ν` of `B` contain those for a smaller
one. -/
theorem MinimiserConstants.IsCubeComparisonSmall.mono_right [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} {L eMc : ℕ}
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
    {Cs cs α ν ν' : ℝ} (h : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν) (hν' : 0 ≤ ν')
    (hν : ν' ≤ ν) : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν' :=
  { h with
    ν_nonneg := hν'
    le_a₁v := by linarith [h.le_a₁v]
    le_aCirc := by linarith [h.le_aCirc]
    le_r := by linarith [h.le_r] }

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The layers of the sequences in the shell -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
include hX

/-- The shell of the index `i ≤ h + m`, `i < n`, lies in the domain of the index `i` of the
localised sequence of the stage `m` (Core, `lem:preparatory-geometry`(iv)). -/
theorem stageShell_subset_stageLocalSeq_Ω {i m : ℕ} (hi : P.oldOrder n ≤ i)
    (him : i ≤ P.oldOrder n + m) (hin : i < n) :
    ℓ.stageShell P X i ⊆ (hX.stageLocalSeq hL 𝔫 m).Ω i := fun x hx ↦ by
  rw [hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m hin.le (hX.stageShell_subset_componentInterior hin hx),
    stageΩ_of_le him]
  exact hX.stageShell_subset_reducedΩ hi hin.le hx

include hL 𝔫 in
/-- The shell of the index `i ≤ h + m`, `i < n`, lies in the support `X ∩ W⁺` of the stages, as the
index `h ≥ 1` and the domain of the index `1` lies in it. -/
theorem stageShell_subset_componentSupport {i m : ℕ} (hi : P.oldOrder n ≤ i)
    (him : i ≤ P.oldOrder n + m) (hin : i < n) : ℓ.stageShell P X i ⊆ ℓ.componentSupport X :=
  (hX.stageShell_subset_stageLocalSeq_Ω hL 𝔫 hi him hin).trans
    ((DomainSeq.Ω_anti _ (hX.isActive.one_le_oldOrder.trans hi)).trans
      (hX.stageLocalSeq_Ω_one_subset hL 𝔫 m))

/-- **The bonds of `T^{(j)}` in a part `Y` of the domain of the index `j = h + m` of the localised
`m`-th sequence which does not meet `Ω_{j+1}` are bonds of the layer `j` of the `m`-th sequence**,
and of the localised one (Core, `lem:preparatory-geometry`(iv)); here `j ≤ n`. -/
theorem mem_layerBonds_of_subset_stageLocalSeq_Ω {m : ℕ} (hj : P.oldOrder n + m ≤ C.k)
    {Y : Finset (Site C.size)} (hY : Y ⊆ (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m))
    (hY' : ∀ x ∈ Y, x ∉ ℓ.Ω (P.oldOrder n + m + 1))
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ C.bondsWithin _ hj Y) :
    b ∈ (hX.stageSeq hL m).layerBonds _ hj ∧ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ hj := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hsub (i : ℕ) : (hX.stageLocalSeq hL 𝔫 m).Ω i ⊆ (hX.stageSeq hL m).Ω i :=
    DomainSeq.localisedSeq_Ω_subset i
  have key {x : Site C.size} (hx : x ∈ Y) : x ∉ (hX.stageSeq hL m).Ω (P.oldOrder n + m + 1) := by
    rw [stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
    exact hY' x hx
  exact ⟨(DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hsub _ (hY h₁)), key h₁, key h₂⟩,
    (DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hY h₁), fun h ↦ key h₁ (hsub _ h),
      fun h ↦ key h₂ (hsub _ h)⟩⟩

/-- **The bonds of `T^{(j)}` in a part `Y` of `X ∩ (Ω''_j \ Ω_{j+1})`, `j = h + m`, are bonds of the
layer `j` of the `m`-th sequence**, and of the localised one (Core,
`lem:preparatory-geometry`(iv)). -/
theorem mem_layerBonds_of_mem_bondsWithin {m : ℕ} (hm : P.oldOrder n + m < n)
    {Y : Finset (Site C.size)}
    (hY : Y ⊆ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (P.oldOrder n + m + 1))
    (hY' : Y ⊆ ℓ.reducedΩ P X (P.oldOrder n + m)) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le Y) :
    b ∈ (hX.stageSeq hL m).layerBonds _ (hm.trans_le ℓ.ord_le).le ∧
      b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ (hm.trans_le ℓ.ord_le).le := by
  refine hX.mem_layerBonds_of_subset_stageLocalSeq_Ω hL 𝔫 _ (fun x hx ↦ ?_)
    (fun x hx ↦ (mem_sdiff.1 (hY hx)).2) hb
  rw [hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m hm.le
    (hX.unionSites_sdiff_Ω_subset_componentInterior hm (hY hx)),
    stageΩ_of_le le_rfl]
  exact hY' hx

/-- **The bonds of `T^{(j)}` in the shell of the index `j = h + m` are bonds of the layer `j` of the
`m`-th sequence**, and of the localised one (Core, `lem:preparatory-geometry`(iv)). -/
theorem mem_layerBonds_of_mem_bondsWithin_stageShell {m : ℕ} (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le (ℓ.stageShell P X (P.oldOrder n + m))) :
    b ∈ (hX.stageSeq hL m).layerBonds _ (hm.trans_le ℓ.ord_le).le ∧
      b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ (hm.trans_le ℓ.ord_le).le :=
  hX.mem_layerBonds_of_mem_bondsWithin hL 𝔫 hm sdiff_subset
    (hX.stageShell_subset_reducedΩ (Nat.le_add_right _ _) hm.le) hb

end Geometry

/-! ### The plaquettes of the cascade -/

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}

/-- **`eq:preparatory-cascade`** (Core): where `χ^{(m)}_X` does not vanish, the plaquettes `p` of
`X^{∼-1}` have `|U^{(m)}_{n,X}(∂p) - 1| ≤ e^{κ_s} T_m(p)`, as `(1 + κ_c)^{N+1} ≤ e^{κ_s}` for
`κ_c = κ_s/(N + 1)`. -/
theorem plaqDev_le_exp_mul_cascadeThreshold {W : Data G C.toScales} (hκ : 0 < 𝔫.κs)
    (hm : P.oldOrder n + m ≤ n) (h : hX.cascadeFunction hL 𝔫 m W ≠ 0)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentInterior X)) :
    (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp 𝔫.κs) * ℓ.cascadeThreshold P X 𝔫.ε m p := by
  by_cases hT : ℓ.cascadeThreshold P X 𝔫.ε m p = ⊤
  · rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  refine (hX.plaqDev_le_of_cascadeFunction_ne_zero hL hκ hm h hp hT).trans ?_
  gcongr
  have hc := (P.cascadeSoftness_pos hκ).le
  calc (1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth - m + 1)
      ≤ (1 + P.cascadeSoftness 𝔫.κs) ^ (P.depth + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ Real.exp (P.cascadeSoftness 𝔫.κs) ^ (P.depth + 1) := by
        gcongr
        linarith [Real.add_one_le_exp (P.cascadeSoftness 𝔫.κs)]
    _ = Real.exp 𝔫.κs := by
        rw [← Real.exp_nat_mul, ROperationParams.cascadeSoftness]
        congr 1
        push_cast
        field_simp

/-! ### The tests -/

variable [NeZero N] {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
  {Cs cs α ν : ℝ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}

/-- **The test of a cube against the plaquettes of `Û`** (Core, the proof of
`prop:preparatory-tests`(ii), (iii); `lem:cube-comparison`): let `□` be a cube of `𝗌_i`, `R_i ≥ 8`,
with `□^{∼4}` in `X` and in the domain of the index `i` of the sequence of `Û`, and
`V = e^{iB} M^i(Û)` on the bonds of `T^{(i)}` in `□^{∼4}` with `‖B‖ ≤ ν'`.  If the plaquettes of `Û`
in `□^∼` are at most `T (a₀/a_i)²`, then

`f_□(V) ≤ T + 10 C_c (ν' + 2 e^{-δ₂ M₂ R_i} (C_s α + ν'))`. -/
theorem StageNewBackground.test_le_add (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesAxialOrMeanTransports)
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    {ν' : ℝ} (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν') {i : ℕ} (hi : i ≤ C.k)
    (hR : 8 ≤ C.R i) {c : (C.s i hi).Idx}
    (hY : cubeSupport C i hi c 4 ⊆ ℓ.componentSupport X ∩
      (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω i)
    {V : GField G (C.cellNum i)} {B : Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG}
    (hV : ∀ b ∈ C.bondsWithin i hi (cubeSupport C i hi c 4), V b.1 b.2 =
      LieSpace.expChart (B b) *
        fieldAverage C.toScales 𝔫.cubeTest.hr i hi (hX.stageNewField hL 𝔫 m hm W) b.1 b.2)
    (hB : ∀ b ∈ C.bondsWithin i hi (cubeSupport C i hi c 4), ‖LieSpace.val (B b)‖ ≤ ν')
    {T : ℝ≥0∞} (hT : ∀ p ∈ plaquettesIn (cubeSupport C i hi c 1),
      (plaqDev (hX.stageNewField hL 𝔫 m hm W) p : ℝ≥0∞) ≤
        T * ENNReal.ofReal ((C.spacing 0 / C.spacing i) ^ 2)) :
    𝔫.cubeTest.test i hi c V ≤ T + ENNReal.ofReal
      (10 * Q.Cc * (ν' + 2 * Real.exp (-(Q.δ₂ * (C.M₂ * C.R i))) * (Cs * α + ν'))) := by
  obtain ⟨t, ht⟩ := hS.exists_ofRetained_eq h𝔱
  have htest {U : SupportField G (cubeSupport C i hi c 4)}
      (hreg : IsRegularCubeData C hr eMc K.M₁ hS.eMc_le_mT i hi c K.a₁v V)
      (hU : IsMinimal hr (cubeSeq C eMc K.M₁ hS.eMc_le_mT i hi c) (cubeSupport C i hi c 4) hG K.a₀v
        (cubeData C hr i hi V) U) :
      𝔫.cubeTest.test i hi c V = cubeTestValue C i hi c U := by
    rw [hS.cubeTest_eq]
    exact hS.isMinimalOrbit.cubeTest_eq_of_isMinimal hS.L_eq hS.R₂_mul_M₁_le hS.eMc_le_eM₂ hreg hU
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hcrit := hU.isCritical
  have hax := hU.isAxialGaugeOn
  rw [hS.a₀v_eq] at hcrit
  rw [← ht] at hax
  rcases eq_or_ne T ⊤ with rfl | hT'
  · rw [top_add]
    exact le_top
  have key := h.cubeComparison hS.isMinimalOrbit hs rfl (by omega)
    (heMc := hS.eMc_le_mT) hS.R₂_mul_M₁_le hS.eMc_le_eM₂ t
    le_rfl (hS.stageSupport hX hL (m + 1)) hcrit hax hi hR c hY
    (fun x μ ρ hx ↦ hU.plaqDev_le i hi x μ ρ (hx.trans hY)) hV hB hsm
  have hdef := key.isAxialMinimiserDefined
  have hCs : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hs.one_le) hsm.α_nonneg
  have hν := hsm.ν_nonneg
  have hCc := Q.Cc_nonneg
  have hb : 0 ≤ 10 * Q.Cc * (ν' + 2 * Real.exp (-(Q.δ₂ * (C.M₂ * C.R i))) * (Cs * α + ν')) := by
    positivity
  rw [htest hdef.1 (axialMinimiser_spec hdef.1 hdef.2).1, ← ENNReal.ofReal_toReal hT',
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hb]
  refine C.plaqTestValue_le_of_forall_plaqDev_le _
    (add_nonneg ENNReal.toReal_nonneg hb) fun p hp ↦ ?_
  rw [SupportField.plaqDev_extend_congr _ (cubeData C _ i hi V).background _
    (plaquettesIn_mono (cubeSupport_mono C i hi c (by norm_num)) hp),
    C.le_mul_spacing_zero_div_sq_iff']
  refine (key.plaqDev_le p.1 p.2.1 p.2.2 (mem_plaquettesIn.1 hp).2).trans
    (add_le_add_left ?_ _)
  rw [← C.le_mul_spacing_zero_div_sq_iff']
  have h₁ := hT p hp
  rw [← ENNReal.ofReal_toReal hT', ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_coe_nnreal] at h₁
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₁

/-- **A cube of the shell passes its test** (Core, the proof of `prop:preparatory-tests`(ii),
(iii)): let `□` be a cube of `𝗌_i`, `h ≤ i ≤ h + m + 1`, `i < n`, `R_i ≥ 8`, with `□^{∼4}` in the
shell of the index `i`, and `V = e^{iB} M^i(Û)` on the bonds of `T^{(i)}` in `□^{∼4}` with
`‖B‖ ≤ ν'`.  If the thresholds `T_{m+1}` in the shell are at most `c₀ ε_i (a₀/a_i)²` with
`0 ≤ c₀ ≤ 1 - ¼ β`, `κ_s ≤ ¼ β`, `χ^{(m+1)}_X` does not vanish at `V^{(m+1)}`, and

`10 C_c (ν' + 2 e^{-δ₂ M₂ R_i} (C_s α + ν')) ≤ (1 - ¼ β - c₀) ε_i`,

then `f_□(V) ≤ ε_i`. -/
theorem StageNewBackground.test_le_of_subset_stageShell
    (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesAxialOrMeanTransports)
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    {ν' : ℝ} (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν') (hκ : 0 < 𝔫.κs)
    (hκβ : 𝔫.κs ≤ P.β / 4) {i : ℕ} (hi : P.oldOrder n ≤ i) (him : i ≤ P.oldOrder n + (m + 1))
    (hin : i < n) (hR : 8 ≤ C.R i) {c : (C.s i (hin.trans_le ℓ.ord_le).le).Idx}
    (hY : cubeSupport C i (hin.trans_le ℓ.ord_le).le c 4 ⊆ ℓ.stageShell P.toOperationParams X i)
    {V : GField G (C.cellNum i)} {B : Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG}
    (hV : ∀ b ∈ C.bondsWithin i (hin.trans_le ℓ.ord_le).le
      (cubeSupport C i (hin.trans_le ℓ.ord_le).le c 4), V b.1 b.2 = LieSpace.expChart (B b) *
        fieldAverage C.toScales 𝔫.cubeTest.hr i (hin.trans_le ℓ.ord_le).le
          (hX.stageNewField hL 𝔫 m hm W) b.1 b.2)
    (hB : ∀ b ∈ C.bondsWithin i (hin.trans_le ℓ.ord_le).le
      (cubeSupport C i (hin.trans_le ℓ.ord_le).le c 4), ‖LieSpace.val (B b)‖ ≤ ν')
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₀β : c₀ ≤ 1 - P.β / 4)
    (hT : ∀ p : Site C.size × Fin 4 × Fin 4,
      plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.stageShell P.toOperationParams X i →
        ℓ.cascadeThreshold P X 𝔫.ε (m + 1) p ≤ C.cascadeNumber 𝔫.ε c₀ i)
    (hε : ENNReal.ofReal
      (10 * Q.Cc * (ν' + 2 * Real.exp (-(Q.δ₂ * (C.M₂ * C.R i))) * (Cs * α + ν'))) ≤
        ENNReal.ofReal (1 - P.β / 4 - c₀) * 𝔫.ε i)
    (hχ : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) ≠ 0) :
    𝔫.cubeTest.test i (hin.trans_le ℓ.ord_le).le c V ≤ 𝔫.ε i := by
  have hi' := (hin.trans_le ℓ.ord_le).le
  have hβ := P.β_pos
  have hYX : cubeSupport C i hi' c 4 ⊆ ℓ.componentSupport X :=
    hY.trans (hX.stageShell_subset_componentSupport hL 𝔫 hi him hin)
  have h₁ := cubeSupport_mono C i hi' c (by norm_num : 1 ≤ 4)
  refine (hU.test_le_add hS h𝔱 h hs hsm hi' hR
    (subset_inter hYX (hY.trans (hX.stageShell_subset_stageLocalSeq_Ω hL 𝔫 hi him hin))) hV hB
    (T := ENNReal.ofReal (c₀ + P.β / 4) * 𝔫.ε i) fun p hp ↦ ?_).trans ?_
  · have hpY := (mem_plaquettesIn.1 hp).2.trans (h₁.trans hY)
    have h₂ := hX.plaqDev_le_exp_mul_cascadeThreshold (hL := hL) hκ (by omega) hχ
      (plaquettesIn_mono (h₁.trans (hY.trans (hX.stageShell_subset_componentInterior hin))) hp)
    rw [stageNewField, SupportField.plaqDev_extend_congr _ 1 _
      (plaquettesIn_mono (h₁.trans hYX) hp)]
    refine (h₂.trans (mul_le_mul_right (hT p hpY) _)).trans ?_
    rw [CubeSystem.cascadeNumber, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    -- `e^{κ_s} c₀ ≤ c₀ + ¼ β`, as `(1 - ¼ β) e^{β/4} ≤ 1`
    have e₁ := Real.exp_le_exp.2 hκβ
    have e₂ : (1 - P.β / 4) * Real.exp (P.β / 4) ≤ 1 := by
      have := Real.one_sub_le_exp_neg (P.β / 4)
      calc _ ≤ Real.exp (-(P.β / 4)) * Real.exp (P.β / 4) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    have e₃ : c₀ * Real.exp (P.β / 4) ≤ 1 := (mul_le_mul_of_nonneg_right hc₀β
      (Real.exp_pos _).le).trans e₂
    nlinarith [mul_le_mul_of_nonneg_left e₁ hc₀, Real.exp_pos (P.β / 4)]
  · refine (add_le_add_right hε _).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by linarith),
      show c₀ + P.β / 4 + (1 - P.β / 4 - c₀) = 1 by ring, ENNReal.ofReal_one, one_mul]

/-- **`prop:preparatory-tests`(ii)** (Core): let `Û = U^{(m+1)}_{n,X}` have the properties
`StageNewBackground` with the bounds `α` and `ν`, small as in `lem:cube-comparison`, `κ_s ≤ ¼ β`,
`ε_{j+1} ≤ 2 ε_j`, `R_j ≥ 8`, `j = h + m`, and

`10 C_c (2 ν + 2 e^{-δ₂ M₂ R_j} (C_s α + 2 ν)) ≤ ½ β ε_j`.

If `χ^{(m+1)}_X` does not vanish at `V^{(m+1)}`, then `f_□(V^{(m)}_j) ≤ ε_j` for the cubes `□` of
`𝗌_j` in `X ∩ (Ω_j^{∼4} \ Ω_{j+1}^∼)`, for `j = h` for those with `□^{∼4} ∩ W_h^{∼1} = ∅`. -/
theorem StageNewBackground.test_le (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesAxialOrMeanTransports)
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α (2 * ν)) (hκ : 0 < 𝔫.κs)
    (hκβ : 𝔫.κs ≤ P.β / 4) (hR : 8 ≤ C.R (P.oldOrder n + m))
    (hε : 𝔫.ε (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ε (P.oldOrder n + m))
    (hνε : ENNReal.ofReal (10 * Q.Cc * (2 * ν +
      2 * Real.exp (-(Q.δ₂ * (C.M₂ * C.R (P.oldOrder n + m)))) * (Cs * α + 2 * ν))) ≤
        ENNReal.ofReal (P.β / 2) * 𝔫.ε (P.oldOrder n + m))
    (hχ : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) ≠ 0)
    {c : (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).enlargeSites 4
          (ℓ.Ω (P.oldOrder n + m)) \
          (C.r (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).enlargeSites 1
            (ℓ.Ω (P.oldOrder n + m + 1)))))
    (hd : m = 0 → Disjoint (cubeSupport C (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le c 4)
      (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    𝔫.cubeTest.test (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le c (W (P.oldOrder n + m)) ≤
      𝔫.ε (P.oldOrder n + m) := by
  obtain rfl := hS.r_eq
  have hν : 0 ≤ ν := by linarith [hsm.ν_nonneg]
  have hβ := P.β_pos
  have hβ' := P.β_le
  have hCs : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hs.one_le) hsm.α_nonneg
  have hj := (hm.trans_le ℓ.ord_le).le
  have hY := hX.cubeSupport_subset_stageShell hL (Nat.le_add_right _ _) hm hc fun h₀ ↦ by
    obtain rfl : m = 0 := by omega
    exact hd rfl
  obtain ⟨B, hB, hBν, -⟩ := hU.exists_eqOnLayers_expMul hν (by linarith [hsm.le_r])
  refine hU.test_le_of_subset_stageShell hS h𝔱 h hs hsm hκ hκβ (Nat.le_add_right _ _) (by omega)
    hm hR hY (B := B _) (fun b hb ↦ ?_)
    (fun b _ ↦ (hBν _ b).trans (by nlinarith [Real.pi_le_four]))
    (c₀ := 1 - 3 / 4 * P.β) (by linarith) (by linarith)
    (fun p hp ↦ hX.cascadeThreshold_succ_le_of_subset_stageShell hL hm hε hp) ?_ hχ
  · have hb' := Scales.bondsWithin_mono hY hb
    obtain ⟨h₁, h₂⟩ := hX.mem_layerBonds_of_mem_bondsWithin_stageShell hL 𝔫 hm hb'
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb'
    have hsub := hX.stageShell_subset_componentSupport hL 𝔫 (Nat.le_add_right _ m) le_rfl hm
    have h₃ := hB.layer _ hj b h₂ (hsub hb₁) (hsub hb₂)
    rw [hX.stageLocalData_of_mem hL 𝔫 hj h₁] at h₃
    rw [h₃, Data.expMul_apply, Data.averages_apply_of_le _ _ hj]
  · rwa [show 1 - P.β / 4 - (1 - 3 / 4 * P.β) = P.β / 2 by ring]

/-- **`prop:preparatory-tests`(iii)** (Core): let `j = h + m`, `j + 1 < n`, let
`Û = U^{(m+1)}_{n,X}` have the properties `StageNewBackground` with the bounds `α` and `ν`, small as
in `lem:cube-comparison`, `κ_s ≤ ¼ β`, `R_{j+1} ≥ 8`, and

`20 C_c C_s α e^{-δ₂ M₂ R_{j+1}} ≤ ¼ β ε_{j+1}`.

If `χ^{(m+1)}_X` does not vanish at `V^{(m+1)}`, then `f_□(V^{(m+1)}_{j+1}) ≤ ε_{j+1}` for the cubes
`□` of `𝗌_{j+1}` in `X ∩ (Ω_{j+1}^{∼4} \ Ω_{j+2}^∼)`. -/
theorem StageNewBackground.test_succ_le (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesAxialOrMeanTransports)
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α (2 * ν)) (hκ : 0 < 𝔫.κs)
    (hκβ : 𝔫.κs ≤ P.β / 4) (hR : 8 ≤ C.R (P.oldOrder n + m + 1))
    (hαε : ENNReal.ofReal (20 * Q.Cc * (Cs * α) *
      Real.exp (-(Q.δ₂ * (C.M₂ * C.R (P.oldOrder n + m + 1))))) ≤
        ENNReal.ofReal (P.β / 4) * 𝔫.ε (P.oldOrder n + m + 1))
    (hχ : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) ≠ 0)
    (hm' : P.oldOrder n + m + 1 < n)
    {c : (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).enlargeSites 4
          (ℓ.Ω (P.oldOrder n + m + 1)) \
          (C.r (P.oldOrder n + m + 2) (hm'.trans_le ℓ.ord_le)).enlargeSites 1
            (ℓ.Ω (P.oldOrder n + m + 2))))) :
    𝔫.cubeTest.test (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le) c
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W
          (P.oldOrder n + m + 1)) ≤
      𝔫.ε (P.oldOrder n + m + 1) := by
  have hβ := P.β_pos
  have hβ' := P.β_le
  have hj := hm.trans_le ℓ.ord_le
  have hY := hX.cubeSupport_subset_stageShell hL (by omega) hm' hc fun h₀ ↦ by omega
  refine hU.test_le_of_subset_stageShell hS h𝔱 h hs (hsm.mono_right le_rfl hsm.ν_nonneg) hκ hκβ
    (by omega) le_rfl hm' hR hY (B := 0) (fun b hb ↦ ?_) (fun b _ ↦ by simp)
    (c₀ := 1 - P.β / 2) (by linarith) (by linarith)
    (fun p hp ↦ hX.cascadeThreshold_le_of_subset_stageShell (m := m + 1) hm' hp) ?_ hχ
  · have hb' := Scales.bondsWithin_mono hY hb
    obtain ⟨h₁, h₂⟩ :=
      hX.mem_layerBonds_of_mem_bondsWithin_stageShell (m := m + 1) hL 𝔫 hm' hb'
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb'
    have hsub := hX.stageShell_subset_componentSupport hL 𝔫 (m := m + 1)
      (Nat.le_add_right _ (m + 1)) le_rfl hm'
    have h₃ := hU.isCritical.1.2 _ hj b h₂ (hsub hb₁) (hsub hb₂)
    rw [hX.stageLocalData_of_mem hL 𝔫 hj h₁, stageNewField, SupportField.restrict_extend] at h₃
    rw [stageNewField]
    simp only [Pi.zero_apply, LieSpace.expChart_zero, one_mul]
    exact h₃.symm
  · rw [show 1 - P.β / 4 - (1 - P.β / 2) = P.β / 4 by ring]
    refine le_of_eq_of_le (congrArg _ ?_) hαε
    rw [zero_add, add_zero, Nat.add_assoc]
    ring

end Label.IsSmallOld

end CoreLean.WilsonLoop
