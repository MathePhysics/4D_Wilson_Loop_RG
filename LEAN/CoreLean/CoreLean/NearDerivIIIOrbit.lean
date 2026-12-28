module

public import CoreLean.NearDerivIIIPair
public import CoreLean.NearDerivTrivial
public import CoreLean.RetainedSupportCovariance
public import CoreLean.RetainedSupportMovedMinimiserUniform

@[expose] public section

/-! # `prop:near-derivatives`(iii): the configurations of gauge-related real data

Proof of `prop:near-derivatives`(iii): "For real `V` the data `V` is regular with the constant `C'_dε_* = a^v_1`, and the
configuration `W^Z_j(log V)` is the minimal configuration of `𝖲_j` on `Z` for `V` in the axial gauge of `id`, by
Theorem `thm:background-field`(iii) […]; by Lemma `lem:problem-covariance` its transform by `ĝ` is minimal for
`V^ĝ = V^g` […]; so it is in the orbit of `W^Z_j(log V^g)` under `𝒢_𝐁`, by Theorem `thm:minimiser`(ii) on the support `Z`
and the remark after it. The same argument applies to the configurations `e^{ia₀𝓗(log V)}` and `e^{ia₀𝓗(log V^g)}` of the
pairs […], so that the transform of the first by `ĝ` and the second lie in one orbit of `𝒢_𝐁`."

For `𝔤`-valued data `B` in the polydisc of the chart the configuration `C(B) = (e^{ia₀𝓗(B)})^{u(B)}` of the chart, `u(B)` with
values in `G`, is minimal for the data `V_B = e^{iB}` (`RetainedSupportMovedMinimiserAt`, its real clause). The data `V_B`
lie in `G` and are regular with the constant `C_{MD}‖B‖_∞` (`retained_background_moved_supported_regular`, the trivial data
being regular with every constant), so that the orbit statement of the minimal sequence holds at `V_B` with the constant
`B₃C_{MD}‖B‖_∞` (`zone_setting_facts`); `C(B)`, minimal, is critical and lies in this orbit, hence is regular with that
constant (`gauge_supported_regular`). For `‖B‖_∞ ⩽ r₃` this constant is below the threshold of
`retained_support_problem_covariance`, so that `C(B₁)^g` is critical, regular, and in the fibre of `V_{B₁}^g = V_{B₂}`,
hence in the orbit at `V_{B₂}`, which contains `C(B₂)`. Undoing the gauge transformations `u(Bᵢ)` gives
`e^{ia₀𝓗(B₂)} = (e^{ia₀𝓗(B₁)})^w` on the bonds of `Z`, `w` with values in `G` (`zone_real_orbit`).
* `restrictSupport_gauge`, `retainedBaseFieldBounds_mono`, `zone_real_orbit`, `interior_of_far`,
  `near_real_invariance`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The restriction of a gauge transform is the gauge transform of the restriction. -/
theorem restrictSupport_gauge (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T)))
    (Y : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → Matˣ) :
    restrictSupport T W (Y.gauge u) = gaugeSupportedConfig T W u (restrictSupport T W Y) := by
  funext b
  obtain ⟨⟨μ, x⟩, hb⟩ := b
  have hv : ∀ y : Site (SequenceAverages.N0 T), (μ, y) ∈ supportBondSet T W →
      supportedConfigValue T W (restrictSupport T W Y) μ y = Y μ y := fun y hy => by
    unfold supportedConfigValue
    rw [dif_pos hy]
    rfl
  show u x * Y μ x * (u (x + unit _ μ))⁻¹ =
    u x * supportedConfigValue T W (restrictSupport T W Y) μ x * (u (x + unit _ μ))⁻¹
  rw [hv x hb]

omit [NeZero N] in
theorem retainedBaseFieldBounds_mono {T : SeqDom} {hG : G.LieInput} {Wf : Set (Site (SequenceAverages.N0 T))}
    {U : Config N (SequenceAverages.N0 T)} {α α' : ℝ} (h : RetainedBaseFieldBounds hG Wf U α) (hα : α ≤ α') :
    RetainedBaseFieldBounds hG Wf U α' := fun j hj => by
  obtain ⟨h1, h2⟩ := h j hj
  refine ⟨fun μ ν x hP => (h1 μ ν x hP).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)),
    fun μ x hx hx' h6 => (h2 μ x hx hx' h6).trans ?_⟩
  have := Lattices.sp_pos (k := T.k) T.Lpos j
  exact div_le_div_of_nonneg_right hα (by positivity)

open Classical in
/-- **The configurations of gauge-related real data are gauge-related** on the bonds of `Z` (see the module
documentation). -/
theorem zone_real_orbit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j hj) (B₁ B₂ : LBond (zoneT S Q Z j hj) → Mat),
      (∀ cb, B₁ cb ∈ G.lie) → (∀ cb, B₂ cb ∈ G.lie) → ‖B₁‖ ≤ r₃ → ‖B₂‖ ≤ r₃ →
      ‖B₁‖ < Q.P.C_d * cubeEps S Q → ‖B₂‖ < Q.P.C_d * cubeEps S Q →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
      gaugeLayerData (zoneT S Q Z j hj) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₁) g =
        retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₂ →
    ∃ w : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
        gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) w
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
            (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  obtain ⟨δc, hδc, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (min (P₀.aV1 / CM) (min (δc / (P₀.B₃ * CM)) (P₀.aV0 / (P₀.B₃ * CM)))) :=
    ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by
    rw [hr₃d]
    exact lt_min hrM (lt_min (div_pos haV1 hCM) (lt_min (div_pos hδc (by positivity)) (div_pos haV0 (by positivity))))
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  have hr₃δ : P₀.B₃ * (CM * r₃) ≤ δc := by
    have : r₃ ≤ δc / (P₀.B₃ * CM) := by
      rw [hr₃d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hr₃a : P₀.B₃ * (CM * r₃) ≤ P₀.aV0 := by
    have : r₃ ≤ P₀.aV0 / (P₀.B₃ * CM) := by
      rw [hr₃d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ c B₁ B₂ hB₁ hB₂ hB₁r hB₂r hB₁c hB₂c g hg hrel
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  obtain ⟨hcol, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q Z j hj).L = R₀.L := hSL
  -- the orbits at the moved data
  have horb : ∀ B : LBond (zoneT S Q Z j hj) → Mat, (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ →
      RetainedSupportedMinimalOrbitAt hG (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B) Q.P.aV0 (Q.P.B₃ * (CM * ‖B‖)) :=
    fun B hB hBr => by
      obtain ⟨hG', hreg⟩ := hMD (zoneT S Q Z j hj) hTL hRM Z hWide (zoneV0 S Q Z j hj) ‖B‖ (norm_nonneg _) (hBr.trans hr₃M)
        (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
      refine hOrbC _ _ (by positivity) ?_ hG' hreg
      rw [e_aV1]
      exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1
  -- the minimisers of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  have hmin : ∀ B : LBond (zoneT S Q Z j hj) → Mat, (∀ cb, B cb ∈ G.lie) → ‖B‖ < Q.P.C_d * cubeEps S Q →
      ∃ u : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
        SupportedMinimalField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) Q.P.aV0 (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B)
          (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge u)) := fun B hB hBr => by
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBr (fun cb => G.lie_subset_lieC (hB cb))
    obtain ⟨-, hu, -, hm⟩ := hreal hB
    exact ⟨_, hu, hm⟩
  obtain ⟨u₁, hu₁, hm₁⟩ := hmin B₁ hB₁ hB₁c
  obtain ⟨u₂, hu₂, hm₂⟩ := hmin B₂ hB₂ hB₂c
  set M₁ := restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge u₁) with hM₁
  set M₂ := restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) ((zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))).gauge u₂) with hM₂
  -- `M₁` is regular with the constant `B₃C_{MD}‖B₁‖`
  obtain ⟨U₁, hU₁reg, -, hiff₁, hcrit₁⟩ := horb B₁ hB₁ hB₁r
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff₁ M₁).1 ⟨hm₁.1, hm₁.2.1, hcrit₁ M₁ hm₁⟩
  have hM₁reg : SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) M₁ (Q.P.B₃ * (CM * ‖B₁‖)) := by
    rw [hv₁]; exact gauge_supported_regular (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) hComplex v₁ hv₁G U₁ hU₁reg
  -- `M₁^g` is critical, regular, and in the fibre of `e^{iB₂}`
  have hα : 0 ≤ Q.P.B₃ * (CM * ‖B₁‖) := by rw [e_B₃]; positivity
  have hαr : Q.P.B₃ * (CM * ‖B₁‖) ≤ P₀.B₃ * (CM * r₃) := by
    rw [e_B₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB₁r hCM.le) hB₃0.le
  obtain ⟨hbij, -, hcritmap, -, -⟩ := hCov (zoneT S Q Z j hj) hTL hRM ((zoneT S Q Z j hj).ef ⁻¹' Z) hcol _ hα (hαr.trans hr₃δ)
    (retainedBackgroundMovedData (zoneV0 S Q Z j hj) B₁) g hg
  have hXmem := hbij.mapsTo ⟨hm₁.1, hM₁reg⟩
  have hXcrit := hcritmap M₁ ⟨hm₁.1, hM₁reg⟩ (hcrit₁ M₁ hm₁)
  rw [hrel] at hXmem
  have hXreg : SupportedRegularField (zoneT S Q Z j hj) hG ((zoneT S Q Z j hj).ef ⁻¹' Z) (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁) Q.P.aV0 :=
    ⟨hXmem.2.1, retainedBaseFieldBounds_mono hXmem.2.2 (by rw [e_aV0]; exact hαr.trans hr₃a)⟩
  -- the orbit at `e^{iB₂}`
  obtain ⟨U₂, -, -, hiff₂, hcrit₂⟩ := horb B₂ hB₂ hB₂r
  obtain ⟨v, hvG, -, hv⟩ := (hiff₂ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁)).1 ⟨hXmem.1, hXreg, hXcrit⟩
  obtain ⟨v', hv'G, -, hv'⟩ := (hiff₂ M₂).1 ⟨hm₂.1, hm₂.2.1, hcrit₂ M₂ hm₂⟩
  have hU₂ : U₂ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) v⁻¹ (gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) g M₁) := by
    rw [hv, gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
  have hM₂' : M₂ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (v' * v⁻¹ * g) M₁ := by
    rw [hv', hU₂, gaugeSupportedConfig_gaugeSupportedConfig, gaugeSupportedConfig_gaugeSupportedConfig, mul_assoc]
  -- undo `u(B₁)`, `u(B₂)`
  have hR₁ : M₁ = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) u₁ (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) :=
    restrictSupport_gauge (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) _ u₁
  have hR₂ : restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) = gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) u₂⁻¹ M₂ := by
    have h := restrictSupport_gauge (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
      (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) u₂
    have h1 := gaugeSupportedConfig_gaugeSupportedConfig u₂ u₂⁻¹ (restrictSupport (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
    have h2 : gaugeSupportedConfig (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (u₂⁻¹ * u₂)
        (restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))) =
        restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)
          (zoneE (S := S) c B₂ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) := by
      rw [inv_mul_cancel]; exact gaugeSupportedConfig_one _
    exact h2.symm.trans (h1.symm.trans (congrArg _ h.symm))
  refine ⟨u₂⁻¹ * (v' * v⁻¹ * g) * u₁, fun x => ?_, ?_⟩
  · have := G.carrier.inv_mem (hu₂ x)
    have := G.carrier.inv_mem (hvG x)
    exact G.carrier.mul_mem (G.carrier.mul_mem ‹_› (G.carrier.mul_mem (G.carrier.mul_mem (hv'G x) ‹_›) (hg x)))
      (hu₁ x)
  · have e1 := gaugeSupportedConfig_gaugeSupportedConfig u₁ (v' * v⁻¹ * g) (restrictSupport (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
    have e2 := gaugeSupportedConfig_gaugeSupportedConfig ((v' * v⁻¹ * g) * u₁) u₂⁻¹ (restrictSupport (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef ⁻¹' Z) (zoneE (S := S) c B₁ : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
    refine hR₂.trans ((congrArg _ (hM₂'.trans ((congrArg _ hR₁).trans e1))).trans ?_)
    rw [e2]
    congr 1
    simp only [mul_assoc]

/-- **The bonds of a set at the depth `½Ma_n` in `Z` are interior bonds of the fine sites of `Z`**, for `n ⩾ 1`. -/
theorem interior_of_far {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn1 : 1 ≤ n) {Z X : Set (Tor (ellT S.L S.mT))}
    (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) :
    ∀ μ x, x ∈ bondsOf (fineSet S X) μ → IsInteriorBond S (S.ef ⁻¹' Z) μ x := by
  intro μ x hx
  have ha := a0_pos S
  obtain ⟨h60, hG1, hG2⟩ := gridSide_facts S Q hM hn1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hfarG : 2 * a0 S < gridSide S (S.L ^ S.mM) n / 2 := by
    have hG0 : 0 ≤ gridSide S (S.L ^ S.mM) (n - 1) := (gridSide_pos S S.mM (n - 1)).le
    have h4 : 3 * gridSide S (S.L ^ S.mM) (n - 1) ≤ gridSide S (S.L ^ S.mM) n := by
      rw [hG1]; exact mul_le_mul_of_nonneg_right hL3 hG0
    have h5 : 60 * a0 S ≤ gridSide S (S.L ^ S.mM) (n - 1) := le_trans (mul_le_mul_of_nonneg_right h60 ha.le) hG2
    linarith only [h4, h5, ha]
  -- the sites within `2a₀` of `x` lie in `Z`
  have hin : ∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef x) ≤ 2 * a0 S → y ∈ S.ef ⁻¹' Z := fun y hy => by
    by_contra hyZ
    have := hfar (S.ef x) hx.1 (S.ef y) hyZ
    rw [dist_comm] at this
    linarith only [this, hy, hfarG]
  have d1 : ∀ (z : Site (SequenceAverages.N0 S)) κ, dist (S.ef (z + unit _ κ)) (S.ef z) ≤ a0 S :=
    fun z κ => WalkFamilies.dist_ef_add_unit z κ
  have d1' : ∀ (z : Site (SequenceAverages.N0 S)) κ, dist (S.ef (z - unit _ κ)) (S.ef z) ≤ a0 S := fun z κ => by
    have := d1 (z - unit _ κ) κ
    rw [sub_add_cancel, dist_comm] at this
    exact this
  have tri := fun a b c : Site (SequenceAverages.N0 S) => dist_triangle (S.ef a) (S.ef b) (S.ef c)
  refine ⟨⟨hin x (by rw [dist_self]; positivity), hin _ (by linarith only [d1 x μ, ha])⟩, fun ν _ => ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · exact hin x (by rw [dist_self]; positivity)
  · exact hin _ (by linarith only [d1 x μ, ha])
  · exact hin _ (by linarith only [d1 x ν, ha])
  · exact hin _ (by linarith only [d1 (x + unit _ μ) ν, d1 x μ, tri (x + unit _ μ + unit _ ν) (x + unit _ μ) x])
  · exact hin _ (by linarith only [d1' x ν, ha])
  · exact hin _ (by linarith only [d1 (x - unit _ ν) μ, d1' x ν, tri (x - unit _ ν + unit _ μ) (x - unit _ ν) x])
  · have e : x - unit (SequenceAverages.N0 S) ν + unit _ ν = x := sub_add_cancel _ _
    exact hin _ (by rw [e, dist_self]; positivity)
  · have e : x - unit (SequenceAverages.N0 S) ν + unit _ μ + unit _ ν = x + unit _ μ := by abel
    exact hin _ (by rw [e]; linarith only [d1 x μ, ha])

open Classical in
/-- **The real invariance** of `prop:near-derivatives`(iii): `𝐄̃_X(B₂) = 𝐄̃_X(B₁)` for `𝔤`-valued data with
`e^{iB₂(c)} = g(c₋)e^{iB₁(c)}g(c₊)⁻¹` (`gaugeLayerData` of the moved data) and `g` with values in `G`, at data whose pairs lie
in `𝔘^c_j(X; α₀, α₁)`. -/
theorem near_real_invariance (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {α₀ α₁ E₀ κ : ℝ} (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ),
    ∀ z ∈ S.TL j ∩ X, ∀ B₁ B₂ : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG,
      (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) → ‖B₁‖ ≤ r₃ → ‖B₂‖ ≤ r₃ →
      ‖B₁‖ < Q.P.C_d * cubeEps S Q → ‖B₂‖ < Q.P.C_d * cubeEps S Q →
      restrictPair S X (zoneE c (dataL hG _ B₁)) (current (aC S) hG (zoneE c (dataL hG _ B₁))) ∈
        T.dom.set X →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk))) → Matˣ, (∀ x, g x ∈ G.carrier) →
      gaugeLayerData (zoneT S Q Z j (hjn.trans hnk))
          (retainedBackgroundMovedData (zoneV0 S Q Z j (hjn.trans hnk)) (dataL hG _ B₁)) g =
        retainedBackgroundMovedData (zoneV0 S Q Z j (hjn.trans hnk)) (dataL hG _ B₂) →
      nearTerm c T.E X z B₂ = nearTerm c T.E X z B₁ := by
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_real_orbit G hG hGc hconn R₀ P₀ hP₀
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM n j hnk hj1 hjn Z X hZ hXl hfar c α₀ α₁ E₀ κ T z hz B₁ B₂ hB₁ hB₂ hB₁r hB₂r hB₁c hB₂c
    hp₁ g hg hrel
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hn1 : 1 ≤ n := hj1.trans hjn
  obtain ⟨w, hwG, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ c (dataL hG _ B₁) (dataL hG _ B₂) hB₁ hB₂
    (by rw [norm_dataL]; exact hB₁r) (by rw [norm_dataL]; exact hB₂r) (by rw [norm_dataL]; exact hB₁c)
    (by rw [norm_dataL]; exact hB₂c) g hg hrel
  have hYW : ∀ b ∈ supportBondSet S (S.ef ⁻¹' Z), zoneE c (dataL hG _ B₂) b.1 b.2 =
      ((zoneE c (dataL hG _ B₁)).gauge w) b.1 b.2 := fun b hb => by
    have h := congrFun hW ⟨b, hb⟩
    have hv : supportedConfigValue (zoneT S Q Z j (hjn.trans hnk)) ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j (hjn.trans hnk)) ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)
          (zoneE (S := S) c (dataL hG _ B₁) : Config N (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk)))))
          b.1 b.2 = zoneE c (dataL hG _ B₁) b.1 b.2 := by
      unfold supportedConfigValue
      exact dif_pos hb
    exact h.trans (congrArg (fun M => w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 S) b.1))⁻¹) hv)
  exact term_gauge_of_bonds S T hXl hz (zoneE c (dataL hG _ B₁)) (zoneE c (dataL hG _ B₂)) w hwG hComplex hYW
    (interior_of_far S Q hM hn1 hfar) hp₁ (zoneE_pair_real c X hB₁c hB₁)

end RetainedSmallField
end CoreLean

end
