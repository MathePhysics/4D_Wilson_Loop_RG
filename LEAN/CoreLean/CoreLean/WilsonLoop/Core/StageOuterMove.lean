module

public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Core.LastStageNear
public import CoreLean.WilsonLoop.Core.MinimiserSupportRows
public import CoreLean.WilsonLoop.Core.OldRegionStepA
public import CoreLean.WilsonLoop.Core.SecondPairEntry
public import CoreLean.WilsonLoop.Core.ThirdOuterMove

/-!
# The last stage of a component against the second configuration outside the old regions

Core, `prop:third-configuration`, `def:label-data`(ii), `lem:third-exists`: the configuration `c^{(N)}_X` of the last stage of a component `X` and the second configuration `c₂` of the chain are both minimisers in the axial gauge, on `X ∩ W'` and on `Y₂ ∩ 𝒴 ∩ W'`.  In `X` and outside `𝒲₂` the sequences
of both contain the outer part of the cut sequence, localised to `X`.  So on `(X ∩ W') ∖ 𝒲₂` both are minimisers for this sequence at their own averages, and the first is a smooth move of a transform of the second, of the size of the difference of the averages.

* `Label.AreSmallOld.outerSeqOn_Ω_subset_stageLocalSeq`: the domains.
* `MinimiserConstants.IsMinimalOrbit.exists_relative_stageConfig`: **the last stage against the second configuration**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label RetainedVariational SequenceIndex

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **In a component `X` the domains of the outer part of the cut sequence localised to a part `X₀` of `X` lie in those of the last stage** (Core, `def:chain-sequences`(iii), `def:successive-sequences`(i)). -/
theorem outerSeqOn_Ω_subset_stageLocalSeq (h𝒳 : ℓ.AreSmallOld P 𝒳) {X X₀ : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hX₀ : X₀ ⊆ X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (i : ℕ) :
    (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω i ⊆ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω i := fun x hx ↦ by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact DomainSeq.Ω_zero _ ▸ mem_univ x
  obtain ⟨hc, hm⟩ : _ ∧ x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X₀) n i := mem_inter.1 hx
  have hin : i ≤ n := by
    by_contra h
    rw [minimalΩ_of_lt (not_le.1 h)] at hm
    exact notMem_empty x hm
  have hm' : x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) i := minimalDomain_mono (CubeGrid.unionSites_mono hX₀) i ((minimalΩ_of_le hin).le hm)
  exact mem_inter.2 ⟨(h𝒳.mem_stageSeq_Ω_iff hX hL (minimalDomain_subset hi hm')).2 (h𝒳.chainOuterSeq_Ω_subset_chainOldΩ hL _ _ i hc), (minimalΩ_of_le hin).ge hm'⟩

end Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The last stage of a component against the second configuration outside `𝒲₂`** (Core, `prop:third-configuration`, `def:label-data`(ii)): there are `δ > 0`, `C ≥ 0`, `A ≥ 1`, `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following
property.  Let `X ∈ 𝒳`, let the union `X₀` of cubes of `π_n` lie in `X` and in the domain `Y₂`, let the data of the last stage at the real centre and those of the second link be regular with a constant `ε ≤ c`, and let `V'` be such data for the outer part of the cut sequence on `(X₀ ∩ W') ∖ 𝒲₂`.  Let the averages of
`c₂^r` be a move of `V'`, and those of `c^{(N)}_{X,r}` a move of `V'^{h̄₀}`, by at most `η'`, for `h₀` with values in `G`, and the data of `c^{(N)}_X` and of `c₂` moves of the regular data by at most `η`, with `A(η + η') ≤ ε`.  Let `g = e^{iλ}`, `‖λ‖ ≤ η`, and let the averages of `c^{(N)}_X` be
`e^{iY}` times those of `c₂` transformed by `h̄ = (gh₀) ∘ c'`, with `‖Y(c)‖ ≤ 1/16` and `‖Y(c)‖ ≤ κ(x)e^{δd'(x,c)}`.  Then `c^{(N)}_X` is there a smooth move of `c₂^{h̄}`, of the size `Cκ(x)` at a site `x`, with the bound of the currents (`IsCurrentMove`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_stageConfig [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C A c ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 1 ≤ A ∧ 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃X X₀ : Finset (C'.pi n ℓ.ord_le).Idx⦄ (hX : X ∈ 𝒳), X₀ ⊆ X → ∀ ⦃Y₂ Y₃ : Finset (Site C'.size)⦄, (C'.pi n ℓ.ord_le).IsUnion Y₂ → (C'.pi n ℓ.ord_le).unionSites X₀ ⊆ Y₂ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃Zc : ℓ.RealCentre P X 𝔫.cubeTest.hG⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd ε Zc →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data
        (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄ ⦃h₀ : Site C'.size → G.carrier⦄, letI D' := h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀); letI W' := (C'.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
      IsRegularData 𝔫.cubeTest.hr D' W' V' ε → ∀ ⦃η η' : ℝ⦄, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') ((V'.gauge (D'.cellGauge h₀)).toComplex i) η' (C'.complexAverages (Zc.field P.depth).toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      ∀ ⦃W : ComplexData N C'.toScales⦄ ⦃B : StageForms N C' n P⦄, (h𝒳 X hX).IsLabelDataDefined hL 𝔫 Zc W B →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩ C'.bondsWithin i hi (ℓ.componentSupport X)) (((h𝒳 X hX).realLabelData hL 𝔫 Zc.data Zc.coord P.depth).toComplex i) η ((h𝒳 X hX).pairLabelData hL 𝔫 Zc W B P.depth i)) →
      ∀ ⦃A' : ℓ.ChainArguments N⦄,
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A'.cutReference A'.config) A'.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A') i)) →
      ∀ ⦃g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) → ∀ ⦃Y : ∀ i, Fin 4 × Site (C'.cellNum i) → Matrix (Fin N) (Fin N) ℂ⦄ ⦃κ : Site C'.size → ℝ⦄, (∀ x ∈ W', 0 ≤ κ x) →
      (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi W', ‖Y i b‖ ≤ 1 / 16 ∧
        C'.complexAverages ((h𝒳 X hX).pairLabelConfig hL 𝔫 Zc W B P.depth) i b.1 b.2 = expU (Complex.I • Y i b) *
          (C'.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A')).gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i b.1 b.2) →
      (∀ x ∈ W', ∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi W', ‖Y i b‖ ≤ κ x * Real.exp (δ * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((C'.cells i hi).centre b.2))) →
      ∃ (𝔡 : Form1 N C'.size) (k : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        D'.IsCurrentMove hG W' ((h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A').gauge (D'.cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))) (fun x ↦ C * κ x) 𝔡 k ((h𝒳 X hX).pairLabelConfig hL 𝔫 Zc W B P.depth) := by
  obtain ⟨δ, C, C₁, C₂, c, A, ϱ, hδ, hC, hC₁, hC₂, hc, hA, hcom⟩ := hK.exists_relative_of_common hS
  refine ⟨δ / 2, C, A, c, ϱ, half_pos hδ, hC, hA, hc, ?_⟩
  intro eMc hMc hϱ₁ C' hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X X₀ hX hX₀ Y₂ Y₃ hY₂ hY Z Zc ε hε hεc hZc hV₂ hZ₂ V' h₀ hV' η η' hη hη' hAη hη₁ hη₂ W B hdef hm₁ A' hm₂ g hg Y κ hκ hrow hY'
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hdepth : P.oldOrder n + P.depth ≤ n := by exact (Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le).le
  -- the three supports
  let W₁ := h𝔫.stageSupport (h𝒳 X hX) hL P.depth
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL (CubeGrid.isUnion_unionSites X₀)
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have hZ₁ : ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₁.sites K.a₀v K.a₁v Kd ε ((h𝒳 X hX).realLabelData hL 𝔫 Zc.data Zc.coord P.depth) ((h𝒳 X hX).stageCentre hL 𝔫 Zc P.depth) := by
    rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact ⟨rfl, (hZc.restrict_field P.depth hdepth).trans (h𝔫.localMinimiser_eq_axialMinimiser h𝔱 (h𝒳 X hX) hL P.depth _), hZc.radius_eq, hZc.bound_eq⟩
  -- the last stage is the minimiser about its centre
  have hwide := W₁.isWide (by have := K.twentyOne_mul_le_R₂; have := K.one_lt_L; omega)
  have hcfg := ((hdef.config P.depth hdepth).centredMinimiser_eq (Z := (h𝒳 X hX).stageCentre hL 𝔫 Zc P.depth) (Kd.B₆_nonneg.trans_eq hZc.bound_eq.symm) hwide (by
    change 2 * C'.L ≤ 27 * C'.L ^ 𝔫.cubeTest.eMc
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by have := 𝔫.one_le_eMc; omega) _))).2
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₂
  rw [← hW₂] at hV₂ hm₂ hZ₂
  rw [← hW'] at hV' hη₁ hη₂ hκ hrow hY' ⊢
  obtain ⟨Z', hZ'⟩ := (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀)).exists_isCentreAt (hr := 𝔫.cubeTest.hr) (hG := 𝔫.cubeTest.hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε)
    (V'.gauge ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀)).cellGauge h₀))
  obtain ⟨H, w, -, hmain⟩ := hcom C'.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₁ W₂ W'
    (by rw [hW']; exact inter_subset_inter (CubeGrid.unionSites_mono hX₀) (inter_subset_right.trans ℓ.linkSupport_subset_supportPlus)) (by rw [hW', hW₂]; exact inter_subset_inter_right hY) (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫)
    (DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun _ ↦ subset_rfl) hY) hε hεc (hZc.isRegularData P.depth hdepth) hZ₁ hV₂ hZ₂ hV' hZ'
  have key := hmain hη hη' hAη hη₁ hη₂ hm₁ hm₂ hg (Y := Y) (fun i hi b hb ↦ ⟨(hrow i hi b hb).1, by rw [hW₂]; exact (congrArg (fun U ↦ C'.complexAverages U i b.1 b.2) hcfg).trans (hrow i hi b hb).2⟩) hκ hY'
  rw [hW₂] at key
  exact ⟨_, _, key.congr (fun _ _ ↦ rfl) fun b _ ↦ congrFun (congrFun hcfg b.1) b.2⟩

end CoreLean.WilsonLoop

end
