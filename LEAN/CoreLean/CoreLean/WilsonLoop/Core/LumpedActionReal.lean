module

public import CoreLean.WilsonLoop.Core.LabelDataRealExists

/-!
# The action of the lumped configuration near a real pair — `cor:label-data-orders`(i)

`cor:label-data-orders`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the change
of a weighted action between a point of the polydisc `𝒫` of `lem:label-data-complex` and its real
centre, for a weight which vanishes at the plaquettes with a corner outside `𝖷_⋆`.  The estimate
`Label.IsSmallOld.IsMovedStage.norm_plaquetteActionOn_sub_le` has the bound of the plaquettes of the
centre as a hypothesis.  Here this is `lem:label-data-real`(ii), so that the corollary is stated
with the hypotheses of the Core, and with `lem:two-minimisers`(ii), which that lemma has as a
hypothesis.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le`:
  the corollary.

## Implementation notes

* **The numbers.**  `t_X` is `C_X` times `Label.labelDataSize`, and `ρ_⋄ = 2L²B₆b₀` with the bound
  `b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄` of the stage `0`.  The Core takes `r_⋄ = ĝ_n^{1/2}` and `γ` small.
  Here `r_⋄` is any number for which `b₀` is small.

## References

* Core, `cor:label-data-orders`(i), `lem:label-data-real`(ii), `lem:label-data-complex`,
  `lem:weighted-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The field of a regular centre has at a plaquette of `X` the holonomy of the configuration
`c^{(m)}_X[U]` of the stage. -/
theorem Label.IsSmallOld.IsRegularCentre.plaqDev_field_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Kd : BackgroundFieldNumbers} {a : ℝ}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) :
    plaqDev (Z.field m) p = plaqDev ((hX.realLabelConfig hL 𝔫 Z.data Z.coord m).extend 1) p := by
  rw [← hZ.restrict_field m hm]
  exact plaqDev_congr fun _ hb ↦ congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (SupportField.extend_of_mem 1 (SupportField.restrict _ (Z.field m))
      (bondsIn_mono (mem_plaquettesIn.1 hp).2 hb)).symm

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The action of the lumped configuration on the polydisc of the data** (Core,
`cor:label-data-orders`(i)), with the hypotheses of `lem:label-data-real` on the real fields.  There
are `K_⋄, C_X ≥ 1`, `a₀ > 0` and `δ > 0`, and for every `a_⋆ ≤ a₀` numbers
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')`, `c_X > 0` and `c_⋄ > 0`, with the following property.  Let `ε`
satisfy `eq:box-general-smallness` with `c₁₀''`, and let `V`, `F`, `B'_r` and `(g_jB_{j,r})_j` be as
in `lem:label-data-real`, of size at most `c_X`.  Then there is a real centre `Z` with these fields,
whose data are regular with the constant `2a_⋆` at every stage.  Let `0 < r_⋄ ≤ ε`, and let
`b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`.  Then for every weight `0 ≤ w ≤ w₀` on the plaquettes of `X`
which vanishes at those with a corner outside `𝖷_⋆` (`Label.oldFarSites`), and at every point of `𝒫`
(`IsNearRealFields`),
`|A(w, c^{(0)}_X) - A(w, c^{(0)}_{X,r})| ≤ 180 w₀ 𝒩ˢ_X ρ_⋄ (√N L² t_X + 10 ρ_⋄)`, with
`ρ_⋄ = 2L²B₆b₀` and `t_X = C_X` times the size of the fields (`Label.labelDataSize`). -/
theorem HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc CX a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (Ar : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F Br Ar →
      ∃ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
        Z.data.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) Br
              F.toComplex ∧
        Z.coord = Ar ∧ hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z ∧
        ∀ rc : ℝ, 0 < rc → rc ≤ ε → Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ Vn B A, hX.IsNearRealFields hL V Br Ar rc Vn B A →
          ∀ (w : Site C.size × Fin 4 × Fin 4 → ℝ) (w₀ : ℝ), 0 ≤ w₀ →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀) →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
            p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → w p = 0) →
          ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
              (hX.pairLabelConfig hL 𝔫 Z (hX.lastStageData hL 𝔫 Vn
                (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
                  (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn) B
                    F.toComplex) A 0) -
            plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig‖ ≤
            180 * w₀ *
              (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount ((C.pi n ℓ.ord_le).unionSites X) *
              (2 * ((C.L : ℝ) ^ 2 *
                (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))))) *
              (Real.sqrt N * ((C.L : ℝ) ^ 2 * (CX * Label.labelDataSize C P n δ ε)) +
                10 * (2 * ((C.L : ℝ) ^ 2 *
                  (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)))))) := by
  obtain ⟨Kc, Cgm, a₁, δ₁, hKc, -, ha₁, hδ₁, hcomplex⟩ :=
    hS.exists_labelData_complex_of_isRealFields hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨a₂, δ₂, CX, ha₂, hδ₂, hCX, hreal⟩ := hS.exists_realLabelData hK hMc hc hb hQ
  refine ⟨Kc, CX, min a₁ a₂, min δ₁ δ₂, hKc, hCX, lt_min ha₁ ha₂, lt_min hδ₁ hδ₂, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX₁, c, hc₁, hc₁le, hc₁le', hcX₁, hc₀, hcomplex⟩ :=
    hcomplex a ha (haa.trans (min_le_left _ _))
  obtain ⟨c₂, cX₂, hc₂, -, hcX₂, hreal⟩ := hreal a ha (haa.trans (min_le_right _ _))
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  have hB₆ := Kd.B₆_nonneg
  have hCX₀ : 0 < CX := zero_lt_one.trans_le hCX
  refine ⟨min c₁ c₂, min (min cX₁ cX₂) (1 / 512 / (Real.sqrt N * (L : ℝ) ^ 2 * CX)),
    min c (1 / 512 / (2 * (L : ℝ) ^ 2 * (Kd.B₆ + 1))), lt_min hc₁ hc₂,
    (min_le_left _ _).trans hc₁le, (min_le_left _ _).trans hc₁le', by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F Br Ar hF
  simp only [le_min_iff] at hsize
  obtain ⟨⟨hs₁, hs₂⟩, hs₃⟩ := hsize
  have hle₁ := min_le_left c₁ c₂
  have hle₂ := min_le_right c₁ c₂
  have hsize₂ : Label.labelDataSize C P n δ₂ ε ≤ Label.labelDataSize C P n (min δ₁ δ₂) ε :=
    Label.labelDataSize_antitone (min_le_right _ _)
  obtain ⟨Z, hZd, hZc, hZ, hnear⟩ := hcomplex C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith))
    ((Label.labelDataSize_antitone (min_le_left _ _)).trans hs₁) R V F Br Ar hF
  obtain ⟨W, hW, hreal⟩ := hreal C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (hsize₂.trans hs₂) R V F Br Ar hF
  obtain rfl : Z.data = W := Data.toComplex_injective (hZd.trans hW.symm)
  refine ⟨Z, hZd, hZc, hZ, fun rc hrc hrcε hb₀ Vn B A hF' w w₀ hw₀ hw hwX ↦ ?_⟩
  subst hZc
  obtain ⟨hbc, hbρ⟩ := le_min_iff.1 hb₀
  have hm := (hnear rc hrc hrcε hbc Vn B A hF').2 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at hm
  have hLL : (C.L : ℝ) = L := by exact_mod_cast h𝔫.L_eq
  set b₀ := Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)
  have hb₀' : 0 ≤ b₀ := by positivity
  set t := Label.labelDataSize C P n (min δ₁ δ₂) ε
  have ht₀ : 0 ≤ t := by
    have := P.aStar_pos
    exact add_nonneg (add_nonneg (add_nonneg (by positivity) (P.δ'_pos n).le) (by positivity))
      (sum_nonneg fun j _ ↦ (P.δ'_pos j).le)
  refine hm.norm_plaquetteActionOn_sub_le hw₀ hw (by positivity)
    (fun p hp hwp ↦ ?_) ?_ ?_
  · have hfar : p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) :=
      by_contra fun h ↦ hwp (hwX p hp h)
    have h0 : P.oldOrder n + 0 ≤ n := P.oldOrder_le n
    rw [hZ.plaqDev_field_eq h0 hp]
    refine ((hreal 0 h0).2 p hfar).trans ?_
    rw [Label.labelDataSizeFrom_zero]
    gcongr
  · rw [le_div_iff₀ (by positivity)] at hs₃
    rw [hLL]
    linarith
  · rw [le_div_iff₀ (by positivity)] at hbρ
    rw [hLL]
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) hb₀']

end CoreLean.WilsonLoop
