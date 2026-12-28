module

public import CoreLean.MinSums5
public import CoreLean.PolarisationIso
public import CoreLean.OldFamilyFull
public import CoreLean.NearDerivIIIOrbit

@[expose] public section

/-! # `lem:minimal-sums`(i): the sum of the terms at the minimal configurations of the torus

BALABAN_CORE.tex, `lem:minimal-sums`(i): "For `B` on the positive bonds of `T^{(j)}` with `‖B‖_∞ < ϱ` and `X ∈ 𝐃_j`,
the restriction `𝔭_X(B)` of the pair `(e^{ia₀𝓗_j(B)}, J(e^{ia₀𝓗_j(B)}))` to the bonds of `X` lies in
`𝔘^c_j(X; α₀, α₁)`, and `𝗌(B) ≔ Σ_{z ∈ T^{(j)}} Σ_{X ∈ 𝐃_j, X ∋ z} 𝐄(X, 𝔭_X(B), z)` is a holomorphic function on the
polydisc `‖B‖_∞ < ϱ`. For real `B` in this polydisc, `U_j(e^{iB})` is a minimal configuration of `𝖲_j` for `e^{iB}`,
and every minimal configuration `U` of `𝖲_j` for `e^{iB}` […] satisfies `Σ_z𝐄(U, z) = 𝗌(B)`."

The objects. The sequence `𝖲_j` is read in two ways, as in `def:regular-terms`(iv) and `def:polarisation`: the minimal
configurations are those of `fullSeq S j` (`Ω₁ = ⋯ = Ω_j = 𝕋`; `MinimalField` with the constant `a^v_0`, the constant
of `thm:minimiser`, which by the first step of the proof are the minimal configurations of the lemma), and
`𝓗_j(B)`, `U_j(e^{iB})` are the objects of a chart `c` of `thm:background-field` at the trivial pair for the minimal
sequence of `𝕋` (`ZoneChart S Q univ j`, the configuration `e^{ia₀𝓗_j(B)} = zoneE c B` and `U_j(e^{iB}) =
(e^{ia₀𝓗_j(B)})^{u(B)}`), whose layer bonds are those of `fullSeq S j` (`zoneFullBond`). The function `𝗌` is `polPhi`.

The proof.
* `𝔭_X(B) ∈ 𝔘^c_j(X; α₀, α₁)`: `e^{ia₀𝓗_j(B)}` is the moved trivial pair with a `𝔤^c`-valued field `𝓗_j(B)` whose
  bounds `eq:shift-domain` are at most `C_H‖B‖_∞` (`zoneE_eq`, `zone_field_linear`), and Proposition
  `prop:space-stability`(ii) applies (`gauge_field_pair_mem` with `w = id`).
* Holomorphy: `𝗌` is a finite sum of the terms `𝐄(X, 𝔭_X(·), z)`, which are holomorphic (`polarisation_ward_data`,
  from `prop:near-derivatives`; `polPhi_eq_sum`).
* `U_j(e^{iB})` is minimal for `𝖲_j` and `e^{iB}`: the real clause of the chart (`RetainedSupportMovedMinimiserAt`),
  read on `fullSeq S j` (`minimalField_full_of_zone`).
* A minimal configuration `U` of `fullSeq S j` for `e^{iB}` is a minimal configuration of the supported problem of the
  minimal sequence of `𝕋` on all the fine sites (`zone_of_minimalField_full`), hence critical and in the orbit of
  `U_j(e^{iB})` under the gauge transformations with values in `G` (`thm:minimiser`(ii): `RetainedSupportedMinimalOrbitAt`
  at the data `e^{iB}`, which are regular with the constant `C_{MD}‖B‖`), so that `U = (e^{ia₀𝓗_j(B)})^w` with `w` with
  values in `G` (`zone_minimal_orbit`). By `def:regular-terms`(ii) at the pairs `𝔭_X(B)` of the space,
  `Σ_z𝐄(U, z) = Σ_z𝐄(e^{ia₀𝓗_j(B)}, z) = 𝗌(B)`.

The clause "every minimal configuration `U` … has its pairs `(U|_X, J(U)|_X)` in the spaces `𝔘^c_j(X; α₀, α₁)`" is
`minimal_pairs_mem` (MinSums6). The core's proof reads it off the invariance of the spaces under the gauge
transformations with values in `G` (the remark after `def:pair-space`), which CoreLean does not have; MinSums4–6 put
the pairs of `(e^{ia₀𝓗_j(B)})^w` in the spaces as moved pairs over the pure gauge `id^w` (FINDINGS F606). The sum
identity does not need it: `def:regular-terms`(ii) asks the untransformed pair `𝔭_X(B)` to lie in the space.

The radius: `ϱ = min{κ min{α₀, α₁}, C_dε_*}` in place of the core's `min{α₂/max{B₆, C_K}, C_dε_*}`, with
`κ = min{c₁₅/C_H, 2c₂₀}`: `c₁₅` of `prop:space-stability`(ii) (through `gauge_field_pair_mem`), `C_H = 2(|C_{H0}| + 1)` of
the linear bound `eq:shift-domain` of the field `𝓗_j(B)` (`zone_field_linear`, from `prop:near-derivatives`(vi), the
counterpart of `‖𝓗_j(B)‖_{∞,*} ⩽ B₆‖B‖_∞`, `a_j²‖∇𝓗_j(B)‖^{(j)}_{β_d} ⩽ C_K‖B‖_∞`), and `c₂₀` of the holomorphy of the terms
(`polarisation_ward_data`). The number `a₆` is at most those of the inputs and such that `κa₆` is at most the radius
`r₃` of `zone_minimal_orbit` (the regularity of the data `e^{iB}` with the constant `C_{MD}‖B‖_∞`).
* `zoneLinC`, `zone_field_linear`, `zone_of_minimalField_full`, `zone_minimal_orbit`, `minimal_sums_i`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Full

variable {G : GaugeGroup N} (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The invariance of a term at the pairs of a gauge field with values in `G`** which lie in the classes. -/
theorem OldFamily.gauge_currentPair {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    (T : OldFamily Q j α₀ α₁ E₀ κ) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X)
    {U : Config N (SequenceAverages.N0 S)} (hUG : ∀ μ x, U μ x ∈ G.carrier) (hU : InClasses Q j X α₀ α₁ (currentPair S hG X U))
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) :
    T.E X (currentPair S hG X (U.gauge w)) z = T.E X (currentPair S hG X U) z := by
  rw [← currentPair_gauge S hG X U w fun x => AverageHolo.carrier_le_complexified G hGc hconn (hw x)]
  exact T.gauge_inv X hX z hz _ (hU.2 T.dom hX) (fun _ => hUG _ _) (fun _ => current_mem_lie hG (a0 S) hUG _ _) w hw

/-- The sum of the terms at a point is invariant under the transformations with values in `G`. -/
theorem OldFamily.regularSumAt_gauge {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    (T : OldFamily Q j α₀ α₁ E₀ κ) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {U : Config N (SequenceAverages.N0 S)} (hUG : ∀ μ x, U μ x ∈ G.carrier) (hU : ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X U))
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j) :
    regularSumAt hG j T.E (U.gauge w) z = regularSumAt hG j T.E U z :=
  finsum_congr fun X => finsum_congr fun hX => T.gauge_currentPair hGc hconn hX.1 ⟨hz, hX.2⟩ hUG (hU X) hw

/-- A configuration with a transform with values in `G` has its values in `G`. -/
theorem real_of_gauge {G : GaugeGroup N} {n : ℕ} [NeZero n] {U V : Config N n} {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) (h : V = U.gauge w) (hV : ∀ μ x, V μ x ∈ G.carrier) (μ : Fin 4) (x : Site n) : U μ x ∈ G.carrier := by
  have h1 := hV μ x
  rw [h] at h1
  have h2 := G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hw x)) h1) (hw (x + unit n μ))
  have e : (w x)⁻¹ * U.gauge w μ x * w (x + unit n μ) = U μ x := by
    simp only [Config.gauge]
    group
  rwa [e] at h2

/-- **A minimal configuration of `fullSeq` is a minimal configuration of the supported problem of the minimal sequence
of `𝕋` on all the fine sites** (the converse of `minimalField_full_of_zone`). -/
theorem zone_of_minimalField_full {α : ℝ} (hα : 0 ≤ α) {V : LBond (zoneT S Q univ j hj) → Matˣ}
    {U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (h : MinimalField (fullSeq S j hj) hG α (fun c' => V ((zoneFullBond S Q hj).symm c')) U) :
    SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) α V
      (restrictSupport (zoneT S Q univ j hj) _ U) := by
  obtain ⟨⟨hUG, hUd⟩, ⟨-, hR⟩, hmin⟩ := h
  have e0 := supportedConfigValue_univ (zoneT S Q univ j hj) U
  refine ⟨fun c _ => ?_, ⟨fun b => hUG b.val.1 b.val.2, ?_⟩, fun U' hU' hR' => ?_⟩
  · rw [e0]
    have := congrFun hUd (zoneFullBond S Q hj c)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · rw [e0]; exact (baseBounds_iff_regular S Q hj hα U).2 hR
  · obtain ⟨hU'G, hU'B⟩ := hR'
    set W := supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) U' with hW
    have hWr : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) W = U' := by
      funext b
      show supportedConfigValue (zoneT S Q univ j hj) _ U' b.val.1 b.val.2 = U' b
      unfold supportedConfigValue
      rw [dif_pos b.property]
    have hWG : LatticeKappa.IsGField G W := fun μ x => by
      have := hU'G ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩
      show supportedConfigValue (zoneT S Q univ j hj) _ U' μ x ∈ G.carrier
      unfold supportedConfigValue
      rw [dif_pos (show (μ, x) ∈ supportBondSet (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) from
        ⟨mem_univ _, mem_univ _⟩)]
      exact this
    have hm := hmin W ⟨hWG, funext fun c' => ?_⟩ ⟨hWG, (baseBounds_iff_regular S Q hj hα W).1 hU'B⟩
    · rw [← hWr, supportAction_univ, supportAction_univ]
      exact hm
    · have := hU' ((zoneFullBond S Q hj).symm c') (retainedLayerBonds_univ _ _)
      exact this

end Full

/-- **A minimal configuration of the minimal sequence of `𝕋` for real data `e^{iB}` is a transform of
`e^{ia₀𝓗(B)}` by a gauge transformation with values in `G`** (`thm:minimiser`(ii) at the data of the chart; see the
module documentation). -/
theorem zone_minimal_orbit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r₃ → ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
      SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
        (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) (restrictSupport (zoneT S Q univ j hj) _ U) →
      ∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
        U = (zoneEc c B).gauge w := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (P₀.aV1 / CM) := ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by rw [hr₃d]; exact lt_min hrM (div_pos haV1 hCM)
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact min_le_right _ _
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  refine ⟨r₃, hr₃, ?_⟩
  intro S Q hSL hSame hϱ hM j hj1 hj c B hB hBr hBc U hU
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have hZ := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨-, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ
  have hTL : (zoneT S Q univ j hj).L = R₀.L := hSL
  -- the orbit at the data `e^{iB}`
  obtain ⟨hG', hreg⟩ := hMD (zoneT S Q univ j hj) hTL hRM univ hWide (zoneV0 S Q univ j hj) ‖B‖ (norm_nonneg _)
    (hBr.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
  have horb : RetainedSupportedMinimalOrbitAt hG (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) Q.P.aV0 (Q.P.B₃ * (CM * ‖B‖)) :=
    hOrbC _ _ (by positivity) (by
      rw [e_aV1]; exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1) hG' hreg
  obtain ⟨U₁, -, -, hiff, hcrit⟩ := horb
  -- the minimiser of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBc (fun cb => G.lie_subset_lieC (hB cb))
  obtain ⟨-, hu, -, hm⟩ := hreal hB
  set M₁ := restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
    ((zoneEc c B).gauge (zoneU S Q hj c B)) with hM₁
  have hm' : SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) M₁ := hm
  have hu' : ∀ x, zoneU S Q hj c B x ∈ G.carrier := hu
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff M₁).1 ⟨hm'.1, hm'.2.1, hcrit M₁ hm'⟩
  obtain ⟨v, hvG, -, hv⟩ := (hiff _).1 ⟨hU.1, hU.2.1, hcrit _ hU⟩
  -- `U = M₁^{v v₁⁻¹}` and `M₁ = (e^{ia₀𝓗(B)})^{u(B)}`
  have hU₁ : U₁ = gaugeSupportedConfig (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) v₁⁻¹ M₁ := by
    rw [hv₁, gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]
  refine ⟨v * v₁⁻¹ * zoneU S Q hj c B, fun x => G.carrier.mul_mem (G.carrier.mul_mem (hvG x)
    (G.carrier.inv_mem (hv₁G x))) (hu' x), ?_⟩
  have h1 : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) U =
      restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        ((zoneEc c B).gauge (v * v₁⁻¹ * zoneU S Q hj c B)) := by
    rw [hv, hU₁, hM₁, gaugeSupportedConfig_gaugeSupportedConfig, restrictSupport_gauge,
      restrictSupport_gauge, gaugeSupportedConfig_gaugeSupportedConfig, mul_assoc]
  have h2 := congrArg (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)) h1
  rwa [supportedConfigValue_univ, supportedConfigValue_univ] at h2

/-- The constant `C_H = 2(|C_{H0}| + 1)` of the linear bound of the field of a chart of the torus (`zone_field_linear`). -/
def zoneLinC (R₀ : SeqDom) {G : GaugeGroup N} {hG : G.LieInput} (P₀ : DerivedConstants hG R₀.L) : ℝ :=
  2 * (|nearCH0 R₀.L P₀| + 1)

theorem zoneLinC_pos (R₀ : SeqDom) {G : GaugeGroup N} {hG : G.LieInput} (P₀ : DerivedConstants hG R₀.L) :
    0 < zoneLinC R₀ P₀ := by
  unfold zoneLinC; positivity

/-- **The bounds `eq:shift-domain` of the field of the chart are linear in the data**: for `‖B‖_∞ < C_dε_*` and every
set `X`, the first three quantities of `eq:shift-domain` of `𝓗_j(B)` on `X` are at most `C_H‖B‖_∞`
(`prop:near-derivatives`(vi) with `Z = 𝕋`, where the far bonds are absent; this is the bound
`‖𝓗_j(B)‖_{∞,*} ⩽ B₆‖B‖_∞`, `a_j²‖∇𝓗_j(B)‖^{(j)}_{β_d} ⩽ C_K‖B‖_∞` of the proof of `lem:minimal-sums`(i)). -/
theorem zone_field_linear (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj)
      (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∀ X, FieldBounds S X j (fun _ _ => 1) Q.βd (zoneLinC R₀ P₀ * ‖B‖) (liftForm hG (zoneHK c B)) := by
  obtain ⟨a₆n, c₁₅n, c₂₀n, C₂₀n, -, -, -, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c B hB X
  obtain ⟨-, hvi, -⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) (j := j) hj hj1 le_rfl (Z := univ)
    (isCubeUnion_univ S S.mM (j - 1)) c
  have hx := hvi (X' := X) (fun _ _ w hw => absurd (mem_univ w) hw) B hB
  set Kc : ℝ := |nearCH0 R₀.L P₀| + 1 with hKc
  have hK0 : 0 < Kc := by positivity
  have hr := norm_restrictBonds_le (nearBonds (zoneT S Q univ j hj) X (gridSide S (S.L ^ S.mM) j / 2)) B
  have hexp : Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) ≤ 1 := by
    refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ?_ ?_)
    · have := P₀.δ_pos; linarith only [this]
    · have := gridSide_pos S S.mM j
      have := Lattices.sp_pos (k := S.k) S.Lpos j
      positivity
  have hsum : ‖restrictBonds (nearBonds (zoneT S Q univ j hj) X (gridSide S (S.L ^ S.mM) j / 2)) B‖ +
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) * ‖B‖ ≤ 2 * ‖B‖ := by
    have := mul_le_mul_of_nonneg_right hexp (norm_nonneg B)
    linarith only [this, hr]
  have hs0 : 0 ≤ ‖restrictBonds (nearBonds (zoneT S Q univ j hj) X (gridSide S (S.L ^ S.mM) j / 2)) B‖ +
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) * ‖B‖ := by positivity
  have hle : xNorm hG X j Q.βd (zoneHK c B) ≤ zoneLinC R₀ P₀ * ‖B‖ := by
    refine hx.trans ?_
    have h1 : nearCH0 R₀.L P₀ ≤ Kc := by rw [hKc]; linarith only [le_abs_self (nearCH0 R₀.L P₀)]
    calc nearCH0 R₀.L P₀ * (‖restrictBonds (nearBonds (zoneT S Q univ j hj) X (gridSide S (S.L ^ S.mM) j / 2)) B‖ +
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) * ‖B‖)
        ≤ Kc * (2 * ‖B‖) := mul_le_mul h1 hsum hs0 hK0.le
      _ = zoneLinC R₀ P₀ * ‖B‖ := by rw [hKc]; unfold zoneLinC; ring
  exact fieldBounds_of_xNormF S hle

/-- **`lem:minimal-sums`(i)** (see the module documentation): in the setting of `prop:space-stability`, for every chart
`c` of `thm:background-field` at the trivial pair of the minimal sequence of `𝕋` of the order `j` and every
`α₀, α₁ ⩽ a₆`, there is a radius `ϱ > 0` such that
* `𝔭_X(B) ∈ 𝔘^c_j(X; α₀, α₁)` for `‖B‖ < ϱ`;
* for real `B` with `‖B‖ < ϱ`, `U_j(e^{iB}) = (e^{ia₀𝓗_j(B)})^{u(B)}` is a minimal configuration of `fullSeq S j` for
  `e^{iB}`;
and for every family of regular terms with the constants `(α₀, α₁, E₀, κ)`:
* `𝗌 = polPhi` is holomorphic at every `B` with `‖B‖ < ϱ`;
* for real `B` with `‖B‖ < ϱ`, every minimal configuration `U` of `fullSeq S j` for `e^{iB}` is
  `(e^{ia₀𝓗_j(B)})^w` with `w` with values in `G`, and `Σ_{z ∈ T^{(j)}}𝐄(U, z) = 𝗌(B)`. -/
theorem minimal_sums_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ κ : ℝ, 0 < a₆ ∧ 0 < κ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∃ ϱ : ℝ, ϱ = min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) ∧ 0 < ϱ ∧
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ →
        ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X (zoneE (S := S) c (dataL hG _ B)))) ∧
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
        MinimalField (fullSeq S j hj) hG Q.P.aV0
          (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c')))
          ((zoneEc c (dataL hG _ B)).gauge (zoneU S Q hj c (dataL hG _ B)))) ∧
      ∀ {E₀ κ : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ),
        (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ → AnalyticAt ℂ (polPhi S c F.E) B) ∧
        ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
        ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)),
          MinimalField (fullSeq S j hj) hG Q.P.aV0
            (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
          (∃ w : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
            U = (zoneEc c (dataL hG _ B)).gauge w) ∧
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j F.E U z = polPhi S c F.E B := by
  classical
  obtain ⟨a₆f, c₁₅, ha₆f, hc₁₅, hFPM⟩ := gauge_field_pair_classes G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆w, c₂₀, ha₆w, hc₂₀, hWD⟩ := polarisation_ward_data G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  have hFL := zone_field_linear G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hCH := zoneLinC_pos R₀ P₀
  -- the constants: `κ = min{c₁₅/C_H, 2c₂₀}`, and `a₆` with `κa₆ ⩽ r₃`
  set κ : ℝ := min (c₁₅ / zoneLinC R₀ P₀) (2 * c₂₀) with hκd
  have hκ : 0 < κ := lt_min (div_pos hc₁₅ hCH) (by positivity)
  refine ⟨min (min a₆f a₆w) (r₃ / κ), κ, lt_min (lt_min ha₆f ha₆w) (div_pos hr₃ hκ), hκ, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a
  have hα₀f : α₀ ≤ a₆f := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁f : α₁ ≤ a₆f := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀w : α₀ ≤ a₆w := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁w : α₁ ≤ a₆w := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    have hP₀' := hP₀
    obtain ⟨-, -, -, h, -⟩ := hP₀'
    rw [e]; exact h.le
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  -- the radius `ϱ = min{κ min{α₀, α₁}, C_dε_*}`
  refine ⟨min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q), rfl, ?_⟩
  set ϱ := min (κ * min α₀ α₁) (Q.P.C_d * cubeEps S Q) with hϱd
  have hϱpos : 0 < ϱ := lt_min (mul_pos hκ hm0) hr
  have hϱr : ϱ ≤ Q.P.C_d * cubeEps S Q := min_le_right _ _
  have hϱκ : ϱ ≤ κ * min α₀ α₁ := min_le_left _ _
  have hϱw : ϱ ≤ 2 * c₂₀ * min α₀ α₁ :=
    hϱκ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le)
  have hϱ₃ : ϱ ≤ r₃ := by
    refine hϱκ.trans ?_
    have h1 : min α₀ α₁ ≤ r₃ / κ := (min_le_left _ _).trans (hα₀a.trans (min_le_right _ _))
    have h2 : κ * min α₀ α₁ ≤ κ * (r₃ / κ) := mul_le_mul_of_nonneg_left h1 hκ.le
    rwa [mul_div_cancel₀ _ hκ.ne'] at h2
  have hϱc : zoneLinC R₀ P₀ * ϱ ≤ c₁₅ * min α₀ α₁ := by
    have h1 : zoneLinC R₀ P₀ * ϱ ≤ zoneLinC R₀ P₀ * (c₁₅ / zoneLinC R₀ P₀ * min α₀ α₁) :=
      mul_le_mul_of_nonneg_left (hϱκ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le)) hCH.le
    have e : zoneLinC R₀ P₀ * (c₁₅ / zoneLinC R₀ P₀ * min α₀ α₁) = c₁₅ * min α₀ α₁ := by field_simp
    linarith only [h1, e]
  -- the memberships
  have hmemE : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ϱ →
      ∀ X, InClasses Q j X α₀ α₁ (currentPair S hG X (zoneE (S := S) c (dataL hG _ B))) := fun B hB X => by
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans_le hϱr
    have hFB := hFL S Q hSL hSame hϱb hM hβd hj1 hj c B hBr X
    have hFB' : FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG (zoneHK c B)) := by
      have h1 : zoneLinC R₀ P₀ * ‖B‖ ≤ c₁₅ * min α₀ α₁ :=
        (mul_le_mul_of_nonneg_left hB.le hCH.le).trans hϱc
      exact ⟨hFB.sup.trans h1, hFB.grad.trans h1, hFB.holder.trans h1⟩
    have hg1 : (expMul (aC S) (liftForm hG (zoneHK c B)) (fun _ _ => 1)).gauge (fun _ => 1) =
        expMul (aC S) (liftForm hG (zoneHK c B)) (fun _ _ => 1) := by
      funext μ x; simp only [Config.gauge, mul_one, inv_one, one_mul]
    rw [zoneE_eq c hBr, ← hg1]
    exact hFPM S Q hSL hSame hϱb hM hj hα₀ hα₁ hα₀f hα₁f X (zoneHK c B) hFB' (fun _ => 1)
      (fun _ => G.carrier.one_mem)
  -- the configuration of the chart is minimal
  have hminC : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
      MinimalField (fullSeq S j hj) hG Q.P.aV0
        (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c')))
        ((zoneEc c (dataL hG _ B)).gauge (zoneU S Q hj c (dataL hG _ B))) := fun B hBl hB => by
    have hBr : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB.trans_le hϱr
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll (dataL hG _ B) hBr (fun cb => G.lie_subset_lieC (hBl cb))
    obtain ⟨-, -, -, hm⟩ := hreal hBl
    have hfull := minimalField_full_of_zone S Q hj haV0 hm
    have hdata : (fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B)
        ((zoneFullBond S Q hj).symm c')) =
        fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c')) := funext fun c' => by
      simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
    rw [hdata] at hfull
    exact hfull
  refine ⟨hϱpos, hmemE, hminC, fun {E₀ κ'} F => ⟨fun B hB => ?_, fun B hBl hB U hU => ?_⟩⟩
  · -- holomorphy
    obtain ⟨hAn, -⟩ := hWD S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀w hα₁w F
    rw [polPhi_eq_sum]
    refine Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX => ?_
    exact hAn y X hX B (hB.trans_le hϱw)
  · -- every minimal configuration
    have hBr : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB.trans_le hϱr
    have hdata : (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) =
        fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B)
          ((zoneFullBond S Q hj).symm c') := funext fun c' => by
      simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
    rw [hdata] at hU
    have hUz := zone_of_minimalField_full S Q hj haV0 hU
    obtain ⟨w, hwG, hUw⟩ := hOrb S Q hSL hSame hϱb hM hj1 hj c (dataL hG _ B) hBl
      (by rw [norm_dataL]; exact (hB.trans_le hϱ₃).le) hBr U hUz
    refine ⟨⟨w, hwG, hUw⟩, ?_⟩
    unfold polPhi
    rw [sum_levelPoint S hj]
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    unfold regularSumAt
    refine finsum_congr fun X => finsum_congr fun hX => ?_
    rw [hUw]
    show F.E X (currentPair S hG X ((zoneE (S := S) c (dataL hG _ B)).gauge w)) z = _
    exact F.gauge_currentPair hGc hconn hX.1 ⟨hz, hX.2⟩ (real_of_gauge hwG hUw hU.1.1) (hmemE B hB X) hwG

end RetainedSmallField
end CoreLean
