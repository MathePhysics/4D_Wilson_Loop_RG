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

In the namespace `CoreLean.WilsonLoop`:

* `HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le`: the corollary.
* `HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le_of_isRegularCentre`: the
  estimate about any real centre with regular data, with the count of the sites of a set which
  contains the base points of the plaquettes of the weight.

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

/-- The layer sum `𝒩ˢ` of a support is nonnegative. -/
theorem DomainSeq.scaledSiteCount_nonneg {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (W : Finset (Site S.size)) : 0 ≤ D.scaledSiteCount W :=
  sum_nonneg fun _ _ ↦ by positivity

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The field of a regular centre has at a plaquette of `X ∩ W⁺` the holonomy of the configuration
`c^{(m)}_X[U]` of the stage. -/
theorem Label.IsSmallOld.IsRegularCentre.plaqDev_field_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Kd : BackgroundFieldNumbers} {a : ℝ}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.componentSupport X)) :
    plaqDev (Z.field m) p = plaqDev ((hX.realLabelConfig hL 𝔫 Z.data Z.coord m).extend 1) p := by
  rw [← hZ.restrict_field m hm]
  exact plaqDev_congr fun _ hb ↦ congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (SupportField.extend_of_mem 1 (SupportField.restrict _ (Z.field m))
      (bondsIn_mono (mem_plaquettesIn.1 hp).2 hb)).symm

/-- **The far part `𝖷_⋆` of `X` lies in the support `X ∩ W⁺`**: its sites do not lie in
`W_h^{∼2}`. -/
theorem Label.IsSmallOld.oldFarSites_subset_componentSupport {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) : ℓ.oldFarSites P X ⊆ ℓ.componentSupport X := fun x hx ↦ by
  obtain ⟨hxX, hfar⟩ := mem_oldFarSites.1 hx
  refine hX.mem_componentSupport_of_notMem_oldNbhd (k := 2) hxX fun h ↦ ?_
  have := hfar x h
  rw [Blocks.dinf_self, mul_zero] at this
  exact Nat.not_lt_zero _ this

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The action of the lumped configuration on the polydisc about a given centre** (Core,
`cor:label-data-orders`(i)): the estimate of
`HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le` for every real centre `Z` of
the fields `V`, `F`, `B'_r` and `(g_jB_{j,r})_j` whose data are regular with the constant `2a_⋆` at
every stage, with the count of the sites of any set `T` which contains the base points of the
plaquettes of the support of the weight. -/
theorem HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le_of_isRegularCentre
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
      ∀ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
        Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br
              F.toComplex →
        Z.coord = Ar → hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
        ∀ rc : ℝ, 0 < rc → rc ≤ ε → Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ Vn B A, hX.IsNearRealFields hL V Br Ar rc Vn B A →
          ∀ (w : Site C.size × Fin 4 × Fin 4 → ℝ) (w₀ : ℝ), 0 ≤ w₀ →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀) →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
            p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → w p = 0) →
          ∀ T : Finset (Site C.size),
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 → p.1 ∈ T) →
          ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
              (hX.pairLabelConfig hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B
                    F.toComplex) A 0) -
            plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig‖ ≤
            180 * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
              (2 * ((C.L : ℝ) ^ 2 *
                (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))))) *
              (Real.sqrt N * ((C.L : ℝ) ^ 2 * (CX * Label.labelDataSize C P n δ ε)) +
                10 * (2 * ((C.L : ℝ) ^ 2 *
                  (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)))))) := by
  obtain ⟨Kc, Cgm, c₀, hKc, -, hc₀, hcomplex⟩ :=
    hS.exists_labelData_complex hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨a₂, δ₂, CX, ha₂, hδ₂, hCX, hreal⟩ := hS.exists_realLabelData hK hMc hc hb hQ
  have hC₀ : 0 < C₂₄ := zero_lt_one.trans_le hC₂₄
  refine ⟨Kc, CX, min (c₀ / 2) a₂, δ₂, hKc, hCX, by positivity, hδ₂, fun a ha haa ↦ ?_⟩
  obtain ⟨c, hc', hcomplex⟩ := hcomplex a ha (by linarith [haa.trans (min_le_left _ _)])
  obtain ⟨c₂, cX₂, hc₂, hc₂le, hcX₂, hreal⟩ := hreal a ha (haa.trans (min_le_right _ _))
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  have hB₆ := Kd.B₆_nonneg
  have hCX₀ : 0 < CX := zero_lt_one.trans_le hCX
  refine ⟨min c₂ c₁₀', min (min (min c₀ (c₀ / C₂₄)) cX₂)
      (1 / 512 / (Real.sqrt N * (L : ℝ) ^ 2 * CX)),
    min c (1 / 512 / (2 * (L : ℝ) ^ 2 * (Kd.B₆ + 1))), lt_min hc₂ hc₁₀',
    (min_le_left _ _).trans hc₂le, min_le_right _ _, by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F Br Ar hF Z hZd hZc hZ rc hrc hrcε hb₀
    Vn B A hF' w w₀ hw₀ hw hwX T hT
  simp only [le_min_iff] at hsize
  obtain ⟨⟨⟨hs₀, hs₂₄⟩, hs₂⟩, hs₃⟩ := hsize
  obtain ⟨-, hδn, hδj⟩ := Label.le_of_labelDataSize_le hε.le hs₀
  have hM₇ := (Label.le_of_labelDataSize_le hε.le hs₂₄).1
  rw [le_div_iff₀' hC₀, ← mul_assoc] at hM₇
  obtain ⟨W, hW, hreal⟩ := hreal C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_left c₂ c₁₀'])) (h5.trans (by linarith [min_le_left c₂ c₁₀']))
    hs₂ R V F Br Ar hF
  obtain rfl : Z.data = W := Data.toComplex_injective (hZd.trans hW.symm)
  subst hZc
  obtain ⟨hbc, hbρ⟩ := le_min_iff.1 hb₀
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hm := (hcomplex C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX ε rc
    hrc hrcε (h16.trans (by linarith [min_le_right c₂ c₁₀']))
    (h5.trans (by linarith [min_le_right c₂ c₁₀'])) hM₇ V hF.plaqSmallOn R F.toComplex Br
    (fun i hi b hb ↦ ⟨(hF.box i hi b hb).1, (hF.box i hi b hb).2.trans hδn⟩) Z hZd hZ
    (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj _ (Nat.le_add_right _ _) hm)) hbc Vn B A
    hF').2 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at hm
  have hLL : (C.L : ℝ) = L := by exact_mod_cast h𝔫.L_eq
  set b₀ := Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)
  have hb₀' : 0 ≤ b₀ := by positivity
  set s := Label.labelDataSize C P n δ₂ ε
  have hs₀' : 0 ≤ s := by
    have := P.aStar_pos
    exact add_nonneg (add_nonneg (add_nonneg (by positivity) (P.δ'_pos n).le) (by positivity))
      (sum_nonneg fun j _ ↦ (P.δ'_pos j).le)
  refine hm.norm_plaquetteActionOn_sub_le hw₀ hw hT (by positivity)
    (fun p hp hwp ↦ ?_) ?_ ?_
  · have hfar : p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) :=
      by_contra fun h ↦ hwp (hwX p hp h)
    have h0 : P.oldOrder n + 0 ≤ n := P.oldOrder_le n
    rw [hZ.plaqDev_field_eq h0
      (plaquettesIn_mono hX.oldFarSites_subset_componentSupport hfar)]
    refine ((hreal 0 h0).2 p hfar).trans ?_
    rw [Label.labelDataSizeFrom_zero]
  · rw [le_div_iff₀ (by positivity)] at hs₃
    rw [hLL]
    linarith
  · rw [le_div_iff₀ (by positivity)] at hbρ
    rw [hLL]
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) hb₀']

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
        Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br
              F.toComplex ∧
        Z.coord = Ar ∧ hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z ∧
        ∀ rc : ℝ, 0 < rc → rc ≤ ε → Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ Vn B A, hX.IsNearRealFields hL V Br Ar rc Vn B A →
          ∀ (w : Site C.size × Fin 4 × Fin 4 → ℝ) (w₀ : ℝ), 0 ≤ w₀ →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀) →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
            p ∉ plaquettesIn (ℓ.oldFarSites P.toOperationParams X) → w p = 0) →
          ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
              (hX.pairLabelConfig hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B
                    F.toComplex) A 0) -
            plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig‖ ≤
            180 * w₀ *
              (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount ((C.pi n ℓ.ord_le).unionSites X) *
              (2 * ((C.L : ℝ) ^ 2 *
                (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))))) *
              (Real.sqrt N * ((C.L : ℝ) ^ 2 * (CX * Label.labelDataSize C P n δ ε)) +
                10 * (2 * ((C.L : ℝ) ^ 2 *
                  (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)))))) := by
  obtain ⟨Kc, CX, a₁, δ₁, hKc, hCX, ha₁, hδ₁, haction⟩ :=
    hS.exists_norm_plaquetteActionOn_lumped_sub_le_of_isRegularCentre hK hMc hc hb hc₁₀' hc₁₄ hC₂₄
      hbox hQ
  obtain ⟨a₂, δ₂, ha₂, hδ₂, hreal⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  refine ⟨Kc, CX, min a₁ a₂, min δ₁ δ₂, hKc, hCX, lt_min ha₁ ha₂, lt_min hδ₁ hδ₂, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX₁, c, hc₁, hc₁le, hc₁le', hcX₁, hc₀, haction⟩ :=
    haction a ha (haa.trans (min_le_left _ _))
  obtain ⟨c₂, cX₂, hc₂, -, hcX₂, hreal⟩ := hreal a ha (haa.trans (min_le_right _ _))
  refine ⟨min c₁ c₂, min cX₁ cX₂, c, lt_min hc₁ hc₂, (min_le_left _ _).trans hc₁le,
    (min_le_left _ _).trans hc₁le', lt_min hcX₁ hcX₂, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F Br Ar hF
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.1 hsize
  obtain ⟨W, hW, hreg⟩ := hreal C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_right c₁ c₂])) (h5.trans (by linarith [min_le_right c₁ c₂]))
    ((Label.labelDataSize_antitone (min_le_right _ _)).trans hs₂) R V F Br Ar hF
  subst hPa
  obtain ⟨Z, rfl, hZc, hZ⟩ := hX.exists_isRegularCentre hL 𝔫 Kd hreg
  refine ⟨Z, hW, hZc, hZ, fun rc hrc hrcε hb₀ Vn B A hF' w w₀ hw₀ hw hwX ↦ ?_⟩
  refine (haction C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl ε hε (h16.trans (by linarith [min_le_left c₁ c₂]))
    (h5.trans (by linarith [min_le_left c₁ c₂]))
    ((Label.labelDataSize_antitone (min_le_left _ _)).trans hs₁) R V F Br Ar hF Z hW hZc hZ rc hrc
    hrcε hb₀ Vn B A hF' w w₀ hw₀ hw hwX _
    fun p hp _ ↦ (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..)).trans ?_
  have hB₆ := Kd.B₆_nonneg
  have hC₀ : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hSs := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg ((C.pi n ℓ.ord_le).unionSites X)
  gcongr
  exact Label.labelDataSize_antitone (min_le_left _ _)

end CoreLean.WilsonLoop
