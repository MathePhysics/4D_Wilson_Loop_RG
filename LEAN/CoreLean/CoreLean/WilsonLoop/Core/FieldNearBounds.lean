module

public import CoreLean.NearDerivatives
public import CoreLean.WilsonLoop.Core.PartialPolarisation

/-!
# The near derivatives of terms which are regular at small fields — Core `prop:near-derivatives`

Core `prop:near-derivatives` (`Continuum Limit Drafts/BALABAN_CORE.tex`) concerns the terms of a
family of regular terms at the minimal configurations `U_j(e^{iB})` of the torus.  Its proof reads
the terms only at the pairs `(e^{i a₀ 𝐀}, J(e^{i a₀ 𝐀}))` of small fields `𝐀`: they are holomorphic
in `𝐀` and bounded there, and invariant under the gauge transformations with values in `G`.  This
file states these three facts as a property of a family of terms (`HasFieldBounds`) and proves from
them the facts of the single terms which the polarisation uses (`HasNearBounds`).

Upstream's `near_derivatives` is stated for upstream's families of regular terms (`RegularTerms`),
which are regular on the spaces of pairs without the charts of the derived configurations.  The
families of the Core as they are read here are regular on the smaller spaces with these charts; the
property `HasFieldBounds` holds for both.

## Main definitions

* `HasFieldBounds Q hj E ρ E₀ κ`: the terms are holomorphic, bounded by `E₀ e^{−κ d_j(X)}` and gauge
  invariant at the pairs of the fields with `‖𝐀‖_X ≤ ρ`.

## Main statements

* `exists_hasNearBounds_of_hasRealFieldBounds`, `exists_hasNearBounds_of_hasFieldBounds`: such a
  family with `ρ = c m` has the facts of `prop:near-derivatives` with the radius `c₀ m` and the
  constant `(C₀ / m)² E₀`, for all small `m`.

## References

* Core `prop:near-derivatives`, `lem:real-points`(i), `lem:cell-energy`.
-/

@[expose] public section

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge PairConcrete
  SequenceOperators RetainedVariational MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The terms of a family are regular at the small fields** (Core `prop:near-derivatives`, the
function `𝐀 ↦ 𝐄(X, (e^{i a₀ 𝐀}, J(e^{i a₀ 𝐀})), y)` of the proof): for every point `y` of `T^{(j)}`,
every domain `X ∋ y` and every field `𝐀` with values in `𝔤^c` whose first three numbers of
`eq:shift-domain` on `X` at the scale `j` are at most `ρ` (`xNorm`), the term is holomorphic at `𝐀`,
at most `E₀ e^{−κ d_j(X)}`, and invariant under the gauge transformations with values in `G`.

The Core reads this function on the fields with `R D^* 𝐀 = 0` only.  Here the facts are asked of all
fields of the size `ρ`; a family of regular terms has them
(`exists_hasFieldBounds_toTermFamily`). -/
structure HasFieldBounds (Q : PairSetting hG S) (hj : j ≤ S.k) (E : TermFamily (N := N) S)
    (ρ E₀ κ : ℝ) : Prop where
  /-- The terms are holomorphic in the field. -/
  analyticAt : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ A, xNorm hG X j Q.βd A ≤ ρ →
    AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) A
  /-- The bound of the terms. -/
  norm_le : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ A, xNorm hG X j Q.βd A ≤ ρ →
    ‖fieldTerm hG E X (levelPoint S j y) A‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)
  /-- The terms are invariant under the gauge transformations with values in `G`. -/
  gauge_eq : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ A, xNorm hG X j Q.βd A ≤ ρ →
    ∀ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) →
      E X (gaugePair S w (fieldPair hG X (liftForm hG A))) (levelPoint S j y) =
        fieldTerm hG E X (levelPoint S j y) A

/-- **A family of terms is regular at the small fields, with the gauge invariance at the real ones**
(Core `prop:near-derivatives`, `lem:cell-energy`): the facts of `HasFieldBounds`, where the gauge
invariance is asked at the real pairs only: the values at a field with values in `𝔤` and at a second
field are equal if their pairs are related by a gauge transformation with values in `G`.  The terms
of both kinds have this invariance (Core `def:regular-terms`(ii), `def:derived-terms`(ii)), and it
is what the proofs of the two results use. -/
structure HasRealFieldBounds (Q : PairSetting hG S) (hj : j ≤ S.k) (E : TermFamily (N := N) S)
    (ρ E₀ κ : ℝ) : Prop where
  /-- The terms are holomorphic in the field. -/
  analyticAt : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ A, xNorm hG X j Q.βd A ≤ ρ →
    AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) A
  /-- The bound of the terms. -/
  norm_le : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ A, xNorm hG X j Q.βd A ≤ ρ →
    ‖fieldTerm hG E X (levelPoint S j y) A‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)
  /-- The terms are equal at a small field with values in `𝔤` and at a small field whose pair is the
  transform of its pair by a gauge transformation with values in `G`. -/
  gauge_eq : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y),
    ∀ A A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG,
      (∀ μ x, (A μ x : Mat) ∈ G.lie) →
      xNorm hG X j Q.βd A ≤ ρ → xNorm hG X j Q.βd A' ≤ ρ →
      ∀ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) →
        fieldPair hG X (liftForm hG A') = gaugePair S w (fieldPair hG X (liftForm hG A)) →
        fieldTerm hG E X (levelPoint S j y) A' = fieldTerm hG E X (levelPoint S j y) A

/-- A family which is regular at the small fields is so with the gauge invariance at the real
ones. -/
theorem HasFieldBounds.hasRealFieldBounds {Q : PairSetting hG S} {hj : j ≤ S.k}
    {E : TermFamily (N := N) S} {ρ E₀ κ : ℝ} (h : HasFieldBounds Q hj E ρ E₀ κ) :
    HasRealFieldBounds Q hj E ρ E₀ κ where
  analyticAt := h.analyticAt
  norm_le := h.norm_le
  gauge_eq y X hX A _ _ hA _ w hw hp :=
    (congrArg (E X · (levelPoint S j y)) hp).trans (h.gauge_eq y X hX A hA w hw)

/-- **The pairs of gauge-related minimal configurations are gauge-related** (Core
`prop:near-derivatives`(iii), the real data): there is a radius `r₃ > 0`, which depends on the
numbers `P₀` only, such that for data `B₁, B₂` with values in `𝔤` of size `r₃`, in the polydisc
of the chart and with `e^{iB₂(c)} = g(c₋) e^{iB₁(c)} g(c₊)⁻¹`, the pair of `U_j(e^{iB₂})` on any
domain is the transform of that of `U_j(e^{iB₁})` by a gauge transformation with values in `G`. -/
theorem exists_restrictPair_zoneE_eq_gaugePair (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj)
      (X : Set (Tor (ellT S.L S.mT)))
      (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) → ‖B₁‖ ≤ r₃ → ‖B₂‖ ≤ r₃ →
      ‖B₁‖ < Q.P.C_d * cubeEps S Q → ‖B₂‖ < Q.P.C_d * cubeEps S Q →
    ∀ g : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
      (∀ cb, g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
        expU (Complex.I • (B₂ cb : Mat))) →
      ∃ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
        restrictPair S X (zoneE c (dataL hG _ B₂)) (current (aC S) hG (zoneE c (dataL hG _ B₂))) =
          gaugePair S w (restrictPair S X (zoneE c (dataL hG _ B₁))
            (current (aC S) hG (zoneE c (dataL hG _ B₁)))) := by
  classical
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_real_orbit G hG hGc hconn R₀ P₀ hP₀
  refine ⟨r₃, hr₃, fun S Q hSL hSame hϱ hM j hj1 hj c X B₁ B₂ hB₁ hB₂ hB₁r hB₂r hB₁c hB₂c g hg
    hrel ↦ ?_⟩
  obtain ⟨w, hwG, hW⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj (isCubeUnion_univ S S.mM (j - 1)) c
    (dataL hG _ B₁) (dataL hG _ B₂) hB₁ hB₂ (by rwa [norm_dataL]) (by rwa [norm_dataL])
    (by rwa [norm_dataL]) (by rwa [norm_dataL]) g hg <| by
      funext cb
      rw [zoneV0_one]
      simp only [gaugeLayerData, retainedBackgroundMovedData, Pi.one_apply, mul_one]
      exact hrel cb
  refine ⟨w, hwG, pair_gauge_of_bonds S hG (Wf := S.ef ⁻¹' univ) _ _ w
    (fun x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hwG x)) (fun b hb ↦ ?_)
    fun μ x _ ↦ by simp [IsInteriorBond, bondsOf, LatticePaths.PlaqIn]⟩
  have hv : supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (zoneE (S := S) c (dataL hG _ B₁) :
          Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))) b.1 b.2 =
      zoneE c (dataL hG _ B₁) b.1 b.2 := by
    unfold supportedConfigValue
    exact dite_eq_left hb
  exact (congrFun hW ⟨b, hb⟩).trans
    (congrArg (fun M ↦ w b.2 * M * (w (b.2 + unit (SequenceAverages.N0 S) b.1))⁻¹) hv)

/-- **The facts of `prop:near-derivatives` for terms which are regular at the small fields** (Core
`prop:near-derivatives`(ii), (iii), for the sequence with `Ω₁ = ⋯ = Ω_j = 𝕋`).  Let `P₀` be good
numbers and `a₀, c > 0`.  There are numbers `a ≤ a₀`, `c₀` and `C₀ > 0`, which depend on `P₀`, `a₀`
and `c` only, such that for every `0 < m ≤ a` a family which is regular at the fields of size `c m`,
with the constants `E₀, κ`, has the facts `HasNearBounds` with the radius `c₀ m`, the constant
`(C₀ / m)² E₀` and the rate `½ δ`, `δ` the rate of `P₀`. -/
theorem exists_hasNearBounds_of_hasRealFieldBounds (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {a₀ c₁ : ℝ} (ha₀ : 0 < a₀) (hc₁ : 0 < c₁) :
    ∃ a c₀ C₀ : ℝ, 0 < a ∧ a ≤ a₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {m E₀ κ : ℝ},
      0 < m → m ≤ a → 0 ≤ E₀ → ∀ E : TermFamily (N := N) S,
      HasRealFieldBounds Q hj E (c₁ * m) E₀ κ →
      HasNearBounds c E (c₀ * m) ((C₀ / m) ^ 2 * E₀) κ (P₀.δ / 2) := by
  classical
  obtain ⟨c₂, C₂, hc₂, hC₂, hCB⟩ := near_comp_bounds R₀ P₀ hP₀ ha₀ hc₁
  obtain ⟨r₃, hr₃, hOrb⟩ := exists_restrictPair_zoneE_eq_gaugePair hG hGc hconn R₀ P₀ hP₀
  obtain ⟨sG, hsG, hsG1, hTR⟩ := TvB_real G hG hGc
  refine ⟨min a₀ (min (r₃ / (2 * c₂)) (16 * sG / c₂)), c₂ / 32, C₂,
    lt_min ha₀ (lt_min (by positivity) (by positivity)), min_le_left _ _, by positivity, hC₂, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c m E₀ κ hm hma hE₀ E hE
  have hm₀ : m ≤ a₀ := hma.trans (min_le_left _ _)
  have hmr : 2 * c₂ * m ≤ r₃ :=
    (le_div_iff₀' (by positivity)).1 (hma.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hms : c₂ * m ≤ 16 * sG :=
    (le_div_iff₀' hc₂).1 (hma.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcm : 0 < c₂ * m := mul_pos hc₂ hm
  have key := fun (y : Site (nn (hS S) S.mT S.k j)) (X : Set (Tor (ellT S.L S.mT)))
      (hX : X ∈ polDomains S hj (levelPoint S j y)) ↦
    hCB S Q hSL hSame hM hβd (n := j) hj hj1 le_rfl (Z := univ) (X := X)
      (fun _ _ w hw ↦ absurd (mem_univ w) hw) c hm hm hm₀ hm₀
      (fieldTerm hG E X (levelPoint S j y)) fun A hA ↦
        have hA := hA.trans_eq (by rw [min_self])
        ⟨hE.analyticAt y X hX A hA, hE.norm_le y X hX A hA⟩
  simp only [min_self] at key
  -- the terms at the minimal configurations are the function of the field
  have hev : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ B, ‖B‖ < 2 * c₂ * m →
      nearTerm c E X (levelPoint S j y) =ᶠ[𝓝 B] fieldTerm hG E X (levelPoint S j y) ∘ zoneHK c :=
    fun y X hX B hB ↦ by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hB.trans (key y X hX).1))]
        with B' hB'
      exact nearTerm_eq c E X _ (mem_ball_zero_iff.1 hB')
  have hAn : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ B, ‖B‖ < 2 * c₂ * m →
      AnalyticAt ℂ (nearTerm c E X (levelPoint S j y)) B := fun y X hX B hB ↦
    ((key y X hX).2.2.1 B hB).1.congr (hev y X hX B hB).symm
  refine ⟨by positivity, by positivity, fun y X hX B hB ↦ hAn y X hX B (by linarith),
    fun y X hX lam B hlam hB W hW ↦ ?_, fun y X hX v i ↦ ?_⟩
  · -- the complex gauge transformations, from the real ones by `lem:real-points`(i)
    obtain ⟨hrad, hxs, -⟩ := key y X hX
    set s := c₂ * m / 16 with hs
    have hs₀ : 0 < s := by positivity
    have hs1536 : 1536 * s ≤ 1 := by linarith
    have hWp : projL hG (TvB _ (liftL hG lam) (dataL hG _ B)) = W := by
      rw [show TvB _ (liftL hG lam) (dataL hG _ B) = liftL hG W from funext fun cb ↦ (hW cb).symm,
        projL_liftL]
    rw [← hWp]
    refine complex_inv_core hG _ hGc (nearTerm c E X (levelPoint S j y)) hs₀ hs1536
      (ρ := 2 * c₂ * m) (by linarith) (hAn y X hX) (fun lam' hl hls B' hB' hBs ↦ ?_)
      lam (by linarith) B (by linarith)
    have hlC : ∀ x, lam' x ∈ G.lieC := fun x ↦ G.lie_subset_lieC (hl x)
    have hBC : ∀ cb, dataL hG _ B' cb ∈ G.lieC := fun cb ↦ G.lie_subset_lieC (hB' cb)
    have hBn : ‖dataL hG _ B'‖ ≤ s := (norm_dataL hG _ B').le.trans hBs.le
    have hT := TvB_mem hG _ hlC hBC hs₀.le hls.le hBn hs1536
    have hTn := norm_projL_TvB hG _ hlC hBC hs₀.le hls.le hBn hs1536
    have hTv : ∀ cb, ((projL hG (TvB _ lam' (dataL hG _ B')) cb : G.lieCSubmodule hG) : Mat) =
        TvB _ lam' (dataL hG _ B') cb := congrFun (liftL_projL hG fun cb ↦ (hT cb).1)
    have hB₁ : ‖B'‖ < 2 * c₂ * m := by linarith
    have hB₂ : ‖projL hG (TvB _ lam' (dataL hG _ B'))‖ < 2 * c₂ * m := by linarith
    obtain ⟨w, hw, hp⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj c X B' _ hB'
      (fun cb ↦ by
        rw [hTv]
        exact hTR _ lam' (dataL hG _ B') hl hB' s hs₀.le (by linarith) hls.le hBn cb)
      (hB₁.le.trans hmr) (hB₂.le.trans hmr) (hB₁.trans hrad) (hB₂.trans hrad)
      (fun x ↦ expU (Complex.I • lam' x)) (fun x ↦ by simpa using (hl x).2 1) fun cb ↦ by
        refine Units.ext ?_
        rw [hTv]
        simp only [Units.val_mul, expU_val, RetainedWard.expU_inv_val]
        rw [(hT cb).2.2]
        rfl
    rw [zoneE_eq c (hB₁.trans hrad), zoneE_eq c (hB₂.trans hrad)] at hp
    rw [nearTerm_eq c E X _ (hB₁.trans hrad), nearTerm_eq c E X _ (hB₂.trans hrad)]
    exact hE.gauge_eq y X hX _ _ (fun μ x ↦ zoneHK_mem_lie c (hB₁.trans hrad) hB' μ x)
      (hxs B' hB₁) (hxs _ hB₂) w hw hp
  · have h₀ : ‖(0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)‖ < 2 * c₂ * m := by
      rw [norm_zero]; positivity
    rw [((hev y X hX 0 h₀).iteratedFDeriv ℂ 2).eq_of_nhds]
    refine ((key y X hX).2.2.2.1 2 (by norm_num) (by norm_num) 0
      (by rw [norm_zero]; exact hcm.le) v i).trans_eq ?_
    rw [mul_assoc (_ ^ 2) E₀]

/-- The case of a family with the gauge invariance at all the small fields (`HasFieldBounds`) of
`exists_hasNearBounds_of_hasRealFieldBounds`. -/
theorem exists_hasNearBounds_of_hasFieldBounds (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {a₀ c₁ : ℝ} (ha₀ : 0 < a₀) (hc₁ : 0 < c₁) :
    ∃ a c₀ C₀ : ℝ, 0 < a ∧ a ≤ a₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {m E₀ κ : ℝ},
      0 < m → m ≤ a → 0 ≤ E₀ → ∀ E : TermFamily (N := N) S,
      HasFieldBounds Q hj E (c₁ * m) E₀ κ →
      HasNearBounds c E (c₀ * m) ((C₀ / m) ^ 2 * E₀) κ (P₀.δ / 2) := by
  obtain ⟨a, c₀, C₀, ha, haa, hc₀, hC₀, H⟩ := exists_hasNearBounds_of_hasRealFieldBounds hG hGc
    hconn R₀ P₀ hP₀ ha₀ hc₁
  exact ⟨a, c₀, C₀, ha, haa, hc₀, hC₀, fun S Q h₁ h₂ h₃ h₄ h₅ j hj₁ hj c m E₀ κ hm hma hE₀ E hE ↦
    H S Q h₁ h₂ h₃ h₄ h₅ hj₁ hj c hm hma hE₀ E hE.hasRealFieldBounds⟩

end WilsonLoop

end CoreLean
