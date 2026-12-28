module

public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove
public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre
public import CoreLean.WilsonLoop.Core.WilsonTailNear

/-!
# The Wilson part at a pair with small bounds — `lem:wilson-tail-complex`

The estimates of the tail of the Wilson part at a complex pair ask that the five configurations of
`def:wilson-part` are minimisers near regular data (`Label.AreSmallOld.IsWilsonPartNear`), and that
they move from the centres at the gauge field of the base (`Label.AreSmallOld.HasWilsonPartMoves`).
This file has both from the explicit conditions of a pair with small bounds, with the regularity of
the data at the base.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isWilsonPartNear`: the configurations at a
  pair, for small numbers.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartCentreAt.plaqDev_field₁_le`: the plaquettes of
  the centre of `c₁`.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-configurations`, `lem:component-hypotheses`(ii),
  `prop:box-pair`, `thm:minimiser`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The configurations of the Wilson part at a pair are minimisers near regular data, for small
numbers** (Core, `lem:wilson-tail-complex`, `lem:wilson-configurations`), with the constants of
`exists_hasWilsonPartMoves`: let the numbers be small, let the centres of the body be formed at a
gauge field `U₀` with `ε_⋆ ≤ d`, `2a_⋆ ≤ d`, and let the pair have small bounds and the base
`U`, the restriction of `U₀` to `Y ⊇ 𝖻_X^{∼2}`.  Then the data at `U₀` are regular with `d`.
Where `c₁` is defined, the five configurations are moves of their centres of the size `C_m b₀`, and
minimisers near regular data (`Label.AreSmallOld.IsWilsonPartNear`) with every constant `ε'` that is
at least `d` and `2C₂₄M⁷r_⋄`, the size of the move of the box (`prop:box-pair`). -/
theorem HasSupportMovedMinimiser.exists_isWilsonPartNear [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc Cm Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε εs rc α τ : ℝ},
      IsWilsonPartMoveSmall C n P.toOperationParams c₁₀'' c c₀ Kc C₂₄ Cτ δ Kd.Cd ε εs rc α τ →
      ∀ {d : ℝ}, 2 * a ≤ d → εs ≤ d →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      ∀ {q : PairOn N Y},
      IsLayerPairOver C G (h𝒳.chainNewSeq hL).Ω n (fun _ ↦ α) (fun _ ↦ τ) U q →
      h𝒳.WilsonTailRegular hL 𝔫.toBoundaryParams X d U₀
        (Label.AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f).data
        ((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
        (ℓ.boxBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (Data.averages 𝔫.cubeTest.hr U₀ n)) ∧
      ∀ {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁ H₂ H₃ →
      h𝒳.HasWilsonPartMoves hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f
        (Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc) q.toConfig H₁ H₂ H₃ ∧
      ∀ {ε' : ℝ}, d ≤ ε' → 2 * (C₂₄ * (C.M : ℝ) ^ 7 * rc) ≤ ε' →
        h𝒳.IsWilsonPartNear hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f K Kd hr hG ε' U₀
          q.toConfig H₁ H₂ H₃ := by
  obtain ⟨δ, ϱ, hδ, HM⟩ := hS.exists_hasWilsonPartMoves hK hL28
  obtain ⟨cA, Cτ', hcA, -, HA⟩ :=
    Label.AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  refine ⟨δ, ϱ, hδ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, hCτ, hc₀, HM⟩ := HM hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨c₂, hc₂, -, HZ⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  obtain ⟨c₃, hc₃, HV⟩ := hbox.exists_isMoveOn_boxPairBackgroundAt hC₂₄'
  refine ⟨Kc, Cm, max Cτ Cτ', c₀, hKc, hCm, hCτ.trans (le_max_left _ _), hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁₀, -, h₁₀le, hc', HM⟩ := HM a ha ha₀
  obtain ⟨cR, hcR, HR⟩ := hb.exists_wilsonTailRegular hc.one_le ha
  refine ⟨min c₁₀'' (min c₂ (min cR (2 * a / 5))), min c (min cA (min c₁₄ c₃)), by positivity,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε εs rc α τ hsm d hd hεs Y hY U₀ U hU R f 𝒵 h𝒵 hB hAf q
    hq'
  have ⟨βd, Br, bd, A', F, hq, hbα, hbτ⟩ := hq'
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  set V₀ := Data.averages 𝔫.cubeTest.hr U₀ n
  -- the numbers
  have hrc := hsm.rc_pos
  have hrcε := hsm.rc_le
  have hε : 0 < ε := hrc.trans_le hrcε
  have hα := hsm.plaq_nonneg
  have hτ := hsm.form_nonneg
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α :=
    le_mul_of_one_le_left hα (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hαε := hsm.plaq_le
  have hτrc : τ ≤ rc := (le_mul_of_one_le_left hτ (hCτ.trans (le_max_left _ Cτ'))).trans
    hsm.form_le
  have hCτrc : Cτ' * τ ≤ rc :=
    (mul_le_mul_of_nonneg_right (le_max_right Cτ _) hτ).trans hsm.form_le
  have h16 := hsm.pow_mul_le
  have h5 := hsm.pow_mul_R_le
  have hεM : ε ≤ (C.M : ℝ) ^ 16 * ε := le_mul_of_one_le_left hε.le (one_le_pow₀ hM)
  obtain ⟨h₁, h₂₃₄⟩ := le_min_iff.1 (le_refl (min c₁₀'' (min c₂ (min cR (2 * a / 5)))))
  obtain ⟨h₂, h₃₄⟩ := le_min_iff.1 h₂₃₄
  obtain ⟨h₃, h₄⟩ := le_min_iff.1 h₃₄
  obtain ⟨k₁, k₂, k₃, k₄⟩ := by simpa only [le_min_iff] using hsm.box_le
  have hεa : ε ≤ 2 * a := by linarith
  have hεbox : ε ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε :=
    le_mul_of_one_le_left hε.le (one_le_mul_of_one_le_of_one_le hC₂₄ (one_le_pow₀ hM))
  have hsm' : IsWilsonPartMoveSmall C n P.toOperationParams c₁₀'' c c₀ Kc C₂₄ Cτ δ Kd.Cd ε εs rc α
      τ :=
    { hsm with
      toIsWilsonMoveSmall :=
        { hsm.toIsWilsonMoveSmall.mono (min_le_left _ _) (le_max_left _ _) with
          pow_mul_le := h16.trans (by linarith)
          pow_mul_R_le := h5.trans (by linarith) } }
  -- the averages of the base and of the pair, and the regularity of the data at the base
  obtain ⟨hplaq, hfull, hW, -⟩ := HA rfl (𝔟 := 𝔫.toBoundaryParams) ⟨h𝔫.cubeTest_eq, hMc⟩ hK h𝒳 hL hX
    hY hU hq hα (by linarith) hτ (by linarith) hbα hbτ
  have hV₀ : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V₀ :=
    hplaq.mono (by linarith)
  have hreg := HR h𝔫 hPa h𝒵 hd hεs (hfull.mono (by linarith)) hε hεa (h16.trans (by linarith))
    (h5.trans (by linarith)) hV₀ (R X)
  refine ⟨hreg, fun hdef ↦ ?_⟩
  have hm := (HM h𝔫 h𝔱.usesAxialOrMeanTransports hPa hsm' hY hU h𝒵
    (fun i hi b hb ↦ ⟨(hB i hi b hb).1, (hB i hi b hb).2.trans (min_le_left _ _)⟩)
    (fun m hm ↦ (hAf m hm).trans (min_le_left _ _))).2 ⟨hq', hdef⟩
  refine ⟨hm, fun {ε'} haε' hrε' ↦ ?_⟩
  -- the box: its centre, and the move of its background
  have hz := (HZ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean h𝔱.transport_eq n ℓ P X
    (h𝒳 X hX) ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V₀ hV₀ (R X)).1
  have hbox' := HV C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean h𝔱.transport_eq n ℓ P X
    (h𝒳 X hX) ε rc hrc hrcε (h16.trans (by linarith)) (h5.trans (by linarith)) k₃ k₄ V₀ hV₀ (R X)
    (C.complexAverages q.toConfig n) (hW.mono sdiff_subset hCτrc)
  rw [show ℓ.boxPairBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) _ V₀.toConfig =
    (ℓ.boxBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V₀).toConfig from
      hz.boxPairBackground_eq] at hbox'
  have hε' : 0 ≤ ε' := by linarith
  rw [← h𝒵.label.box_eq] at hz hbox'
  exact hm.isWilsonPartNear h𝔫 h𝔱 hMc h𝒵 (hreg.mono haε') hz
    (hbox'.mono subset_rfl (hrε'.trans (le_mul_of_one_le_left hε' Kd.one_le_Cd))) hε'
    (hεa.trans (hd.trans haε')) (hεs.trans haε') (hPa ▸ hd.trans haε')

/-- **The plaquettes of the centre of `c₁`** (Core, `lem:wilson-tail-complex`, `thm:minimiser`(i)):
where its data are regular with `a`, they are at most `L²B₃a(a₀/a_i)²` at the sites of the
layer `i`. -/
theorem Label.AreSmallOld.IsWilsonPartCentreAt.plaqDev_field₁_le {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : X ∈ 𝒳} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {c₉ B₈ ε εs : ℝ} {U : GField G C.size}
    (h : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U) {eMc : ℕ}
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {a : ℝ} (ha : 0 ≤ a)
    (haK : a ≤ K.a₁v)
    (hreg : IsRegularData 𝔫.cubeTest.hr
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) (bodyCentre 𝒳 𝔫 X 𝒵 f).data a)
    (p) (hp : p ∈ plaquettesIn (ℓ.bodyDomain X 0)) :
    (plaqDev 𝒵.chain.field₁ p : ℝ) ≤ (C.L : ℝ) ^ 2 * K.B₃ * a * (C.spacing 0 /
      C.spacing ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc p.1)) ^ 2 := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have H := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport h𝔫.isMinimalOrbit h𝒳 hL
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)))
  have ha₁ : a ≤ 𝔫.cubeTest.a₁v := h𝔫.a₁v_eq ▸ haK
  refine (H.plaqDev_le_of_isMinimal K.B₃_nonneg (by positivity) ha₁ hreg
    (h.body.restrict_field ▸ H.isMinimal_axialMinimiser _ (hreg.mono ha₁)) p ?_).trans_eq (by ring)
  rwa [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3))]

end CoreLean.WilsonLoop
