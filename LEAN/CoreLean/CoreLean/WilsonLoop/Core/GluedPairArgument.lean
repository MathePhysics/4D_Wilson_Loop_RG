module

public import CoreLean.WilsonLoop.Core.CutSourceForms
public import CoreLean.WilsonLoop.Core.DomainFirstField
public import CoreLean.WilsonLoop.Core.GluedSecondEntry
public import CoreLean.WilsonLoop.Core.InnerRegular
public import CoreLean.WilsonLoop.Core.RegularFieldsLocal
public import CoreLean.WilsonLoop.Core.SurfaceMoveOfFrame
public import CoreLean.WilsonLoop.Core.UnitSizeLayers

/-!
# The pair of the third field is a regular argument

Core, `lem:glued-admissible`(i), (ii), at complex pairs: in the frame of `lem:second-pair-frame` the pair of the third field is `e^{ia₀𝔞'}𝖦'` with the gauge field `𝖦'` which equals `U'` on the bonds of `𝒴` and the field `𝖢₂` of `lem:inner-regular` on the others, and its second entry `θJ' + (1 - θ)𝕁'₂` has a divergence form, all with the units of the old sequence.

## Main statements

* `Label.AreSmallOld.IsSecondPairFrame.restrict_mem_regularFields`: the gauge field `𝖦'` is regular for the old sequence.
* `Label.AreSmallOld.IsSecondPairFrame.isRegularArgument`: **the pair of the third field is a regular argument** in the units of the old sequence, as `lem:argument-admissible` asks for.
* `Label.AreSmallOld.isFormOf_gluedPair`, `Label.AreSmallOld.isOfUnitSizeOn_gluedPair`: the divergence form of the second entry and its five numbers.

## References

* Core `lem:glued-admissible`, `lem:second-pair-frame`, `lem:inner-regular`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports Lattices LatticeKappa SeqDom SequenceIndex SequenceOperators

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {U V : GField G C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A y : Form1 N C.size} {θ' : Site C.size → ℝ} {B : FlowBase N C.toScales} {β K t τ₀ ς s₂ sh α t' : ℝ}
  {F : Data G C.toScales} {T : Finset (Site C.size)}

namespace IsSecondPairFrame

omit [NeZero N] in
/-- **The gauge field near `𝒲₂`** (Core, the proof of `lem:glued-admissible`(i)): at a site within `3a₀` of `𝒲₂` it is the field `𝖢₂` of `lem:inner-regular`, since `U'` is trivial there. -/
theorem surfaceField_eq_chainInnerField (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh) (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)
    (hV : V.toConfig = ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn T) (hbW : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 3) :
    V.toConfig b.1 b.2 = (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig b.1 b.2 := by
  rw [hV, surfaceField, cutPairConfig]
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    obtain ⟨h₃, h₄⟩ := mem_bondsIn.1 h
    have h₅ : 28 * C.L ^ P.oldOrder n ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := twentyEight_mul_pow_le hL 𝔫.one_le_eMc (P.oldOrder n)
    have h₆ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
    have h₇ : b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2) := fun h' ↦ mem_compl.1 h₃ (mem_bondsIn.1 h').1
    rw [H.field_eq_one b (mem_bondsIn.2 ⟨mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 (hT h₁)).1, mem_compl.1 h₃⟩, (mem_inter.1 (hT h₁)).2⟩, mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 (hT h₂)).1, mem_compl.1 h₄⟩, (mem_inter.1 (hT h₂)).2⟩⟩)
      (siteNbhd_mono subset_rfl (by rw [mul_assoc]; omega) hbW)]
    exact (congrArg Subtype.val (h𝒳.chainInnerField_of_notMem hL h₇)).symm
  · rfl

omit [NeZero N] in
/-- **The gauge field `𝖦'` is regular for the old sequence** (Core, `lem:glued-admissible`(i)), on the sites `T` of the domain `Y₂` in `W'`. Next to every site it is `U'`, or the field `𝖢₂` of `lem:inner-regular`. -/
theorem restrict_mem_regularFields (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh) (hin : h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F α) (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)
    (hV : V.toConfig = ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) (ht : 0 ≤ K * (t + ς)) (ht' : K * (t + ς) ≤ t') (hα : α ≤ t') :
    SupportField.restrict T V ∈ regularFields (h𝒳.chainOldSeq hL) T 𝔫.cubeTest.hG t' := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Finset (Site C.size), T₁ = T ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 := ⟨_, rfl⟩
  have hT₁Y : T₁ ⊆ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := fun x hx ↦ by
    rw [hT₁] at hx
    obtain ⟨h₁, h₂⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 (hT h₁)).1, mem_compl.1 h₂⟩, (mem_inter.1 (hT h₁)).2⟩
  have hVU : EqOnBondsIn T₁ V.toConfig (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U.toConfig) := fun b hb ↦ by
    have h₁ : b ∈ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) := bondsIn_mono (by rw [hT₁]; exact inter_subset_right) hb
    rw [hV, surfaceField, cutPairConfig]
    exact ite_eq_left h₁
  have hsp {z : Site C.size} {j : ℕ} (hz : z ∈ (h𝒳.chainOldSeq hL).Ω j) : C.spacing j ≤ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt z :=
    C.toScales.spacing_monotone (((h𝒳.chainOldSeq hL).toDomSeq.mem_iff z j).1 hz)
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have houter : SupportField.restrict T₁ V ∈ regularFields (h𝒳.chainOldSeq hL) T₁ 𝔫.cubeTest.hG t' := by
    refine (restrict_mem_regularFields_iff _).2 ⟨fun j hj p hp ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
    · obtain ⟨x, μ, ν⟩ := p
      have hpS := (mem_plaquettesIn.1 hp).2
      have hx := mem_inter.1 (hpS (mem_plaqCorners_self x μ ν))
      have haj := C.spacing_pos j
      rw [coe_plaqDev, plaq_congr_of_bondsIn hVU (hpS.trans inter_subset_left)]
      refine (H.hs_plaq_sub_one_le x μ ν ((hpS.trans inter_subset_left).trans hT₁Y) x (mem_plaqCorners_self x μ ν)).trans ?_
      refine mul_le_mul ht' (pow_le_pow_left₀ (div_nonneg ha₀.le (haj.le.trans (hsp hx.2))) (div_le_div_of_nonneg_left ha₀.le haj (hsp hx.2)) 2) (sq_nonneg _) (ht.trans ht')
    · have haj := C.spacing_pos j
      have hx := (mem_bondsIn.1 hbj).1
      rw [current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) 𝔫.cubeTest.hG hVU hb]
      refine (H.norm_current_le b (innerBondsIn_mono hT₁Y hb) b.2 (Or.inl rfl)).trans ?_
      exact div_le_div₀ (ht.trans ht') ht' (pow_pos haj 3) (pow_le_pow_left₀ haj.le (hsp hx) 3)
  refine restrict_mem_regularFields_of_local fun x hx ↦ ?_
  by_cases hnear : siteNbhd {x} 1 ∩ T ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳
  · exact ⟨_, _, _, h𝒳.chainOldSeq hL, T₁, V, houter, fun b _ ↦ rfl, fun z hz ↦ ⟨by rw [hT₁]; exact mem_inter.2 ⟨(mem_inter.1 hz).2, hnear hz⟩, fun _ hj ↦ hj⟩⟩
  · obtain ⟨w, hw, hwO⟩ := not_subset.1 hnear
    have hwW : w ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 := not_not.1 fun h ↦ hwO (mem_compl.2 h)
    refine ⟨_, _, _, h𝒳.chainOldSeq hL, ℓ.supportPlus, h𝒳.chainInnerField 𝔫.toBoundaryParams hL F, regularFields_mono hα hin.mem_regularFields, fun b hb ↦ ?_, fun z hz ↦ ⟨ℓ.linkSupport_subset_supportPlus (mem_inter.1 (hT (mem_inter.1 hz).2)).2, fun _ hj ↦ hj⟩⟩
    refine H.surfaceField_eq_chainInnerField hT hV (bondsIn_mono inter_subset_right hb) (mem_siteNbhd.2 ⟨w, hwW, ?_⟩)
    have h₁ : dinf b.2 x ≤ 1 := by simpa [mem_siteNbhd] using (mem_inter.1 (mem_bondsIn.1 hb).1).1
    have h₂ : dinf x w ≤ 1 := by rw [dinf_comm]; simpa [mem_siteNbhd] using (mem_inter.1 hw).1
    have h₃ := dinf_triangle b.2 x w
    omega

end IsSecondPairFrame

section Forms

variable {Y : Finset (C.pi n ℓ.ord_le).Idx} {𝔟 : BoundaryParams C G} {W V₀ : Config N C.size} {𝔞 J₂ : Form1 N C.size} {F₂ : SecondEntryForms N C.size} {θ θ₁ : Site C.size → ℝ} {r γ a₁ : ℝ} {S : Finset (Site C.size)}

omit [CompactSpace G.carrier] in
/-- **The second entry of the glued pair in divergence form** (Core, `lem:glued-admissible`(ii)): the forms of the current of `e^{ia₀𝔞}W` next to `𝒲₂` and the forms `F₂` of `𝕁'₂` off `𝒲₂`, glued by the function `θ`, are forms of `θJ' + (1 - θ)𝕁'₂` on the sites `T` of the domain. -/
theorem isFormOf_gluedPair (he : 1 ≤ 𝔟.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 𝔟.eMc θ θ₁)
    (H : IsSurfaceMove G (ℓ.chainNbhd P.toOperationParams 𝒳 2) (ℓ.surfaceSites P.toOperationParams 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r W 𝔞) (hF : F₂.IsFormOf G (C.spacing 0 : ℂ) W S fun b ↦ J₂ b.1.1 b.1.2) (hL : 28 ≤ C.L)
    (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites Y) (hTS : T ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 ⊆ S) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hGc : G.carrier ≤ G.complexified) :
    ((SecondEntryForms.ofSurfaceMove 𝔟.hG W 𝔞).glue F₂ (C.spacing 0 : ℂ) W θ).IsFormOf G (C.spacing 0 : ℂ) W T fun b ↦ (θ b.1.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) 𝔞 W) b.1.1 b.1.2 + (1 - θ b.1.2 : ℂ) • J₂ b.1.1 b.1.2 := by
  have h₀ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have h28 : 28 * C.L ^ P.oldOrder n ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := twentyEight_mul_pow_le hL he (P.oldOrder n)
  have h₁ := (H.isFormOf_ofSurfaceMove (hG := 𝔟.hG) hGc subset_rfl).cutoff (X := T) (χ := θ) (J := current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) 𝔞 W)) 𝔟.hG (fun b _ ↦ hGc (H.isGField _ _)) fun x hx hθx ↦
    (inter_subset_left.trans (siteNbhd_mono subset_rfl (by omega))).trans (h𝒳.siteNbhd_subset_surfaceSites 𝔟 hL he hY (hT hx) (by simp [Transports.d1_self]) (by_contra fun h ↦ hθx (hθ.eq_zero x h)))
  have h₂ := hF.cutoff (X := T) (χ := fun x ↦ 1 - θ x) 𝔟.hG (fun b _ ↦ hGc (H.isGField _ _)) fun x hx hθx z hz ↦ by
    obtain ⟨hz₁, hz₂⟩ := mem_inter.1 hz
    refine hTS (mem_inter.2 ⟨hz₂, mem_compl.2 fun hzW ↦ hθx ?_⟩)
    have h₃ : dinf z x ≤ 2 := by simpa [mem_siteNbhd] using hz₁
    rw [hθ.eq_one x (mem_siteNbhd.2 ⟨z, hzW, by rw [dinf_comm]; omega⟩), sub_self]
  have h₃ := h₁.add 𝔟.hG h₂
  refine cast (congrArg _ (funext fun b ↦ ?_)) h₃
  rw [Pi.add_apply]
  push_cast
  rfl

omit [CompactSpace G.carrier] in
/-- **The five numbers of the glued second entry** (Core, `lem:glued-admissible`(ii)), in the units of the old sequence: at most `9(1029Nr + L³a + γ)`, where `a` bounds the current of the configuration `V₀` which is `W` on the bonds of `𝒲₂`, `r` bounds the form `𝔞` next to `𝒲₂`, and `γ` bounds the numbers of the forms of `𝕁'₂` off `𝒲₂`. -/
theorem isOfUnitSizeOn_gluedPair (he : 1 ≤ 𝔟.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 𝔟.eMc θ θ₁) (hθ₀ : ∀ x, θ x ∈ Set.Icc 0 1)
    (hθd : ∀ x z, |θ x - θ z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1 / (48 * √N)) (ha : 0 ≤ a₁) (hγ : 0 ≤ γ)
    (H : IsSurfaceMove G (ℓ.chainNbhd P.toOperationParams 𝒳 2) (ℓ.surfaceSites P.toOperationParams 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r W 𝔞) (hV₀ : EqOnBondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2) W V₀)
    (hV₀' : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), V₀ b.1 b.2 = 1) (hcur : ∀ j, ∀ b ∈ bondsIn (ℓ.chainOldΩ P.toOperationParams 𝒳 j), b.2 ∈ T → C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) 𝔟.hG V₀ b.1 b.2‖ ≤ a₁)
    (hF : F₂.IsOfUnitSizeOn (h𝒳.chainOldSeq hL) W S β γ) (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites Y) (hTS : T ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 ⊆ S)
    (hS : ∀ x ∈ ℓ.surfaceSites P.toOperationParams 𝒳 Y 𝔟.eMc, siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ S) (hGc : G.carrier ≤ G.complexified) :
    ((SecondEntryForms.ofSurfaceMove 𝔟.hG W 𝔞).glue F₂ (C.spacing 0 : ℂ) W θ).IsOfUnitSizeOn (h𝒳.chainOldSeq hL) W T β (9 * (1029 * N * r + (C.L : ℝ) ^ 3 * a₁ + γ)) := by
  have h₀ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have h28 : 28 * C.L ^ P.oldOrder n ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := twentyEight_mul_pow_le hL he (P.oldOrder n)
  have hA₀ : 0 ≤ 1029 * N * r + (C.L : ℝ) ^ 3 * a₁ := by positivity
  intro x hx
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = (h𝒳.chainOldSeq hL).toDomSeq.sc x := ⟨_, rfl⟩
  rw [← hj]
  have hself : d1 x x ≤ C.L ^ j := by simp [Transports.d1_self]
  by_cases hzero : ∀ z, d1 x z ≤ C.L ^ j → θ z = 0
  · -- only the forms of `𝕁'₂` are read
    have hxW (w : Site C.size) (hw : w ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2) : 5 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) < dinf x w := by
      by_contra! h
      have h₁ := hθ.eq_one x (mem_siteNbhd.2 ⟨w, hw, h⟩)
      rw [hzero x hself] at h₁
      exact zero_ne_one h₁
    have hxS : x ∈ S := hTS (mem_inter.2 ⟨hx, mem_compl.2 fun h ↦ by
      have h₁ := hxW x h
      rw [dinf_self] at h₁
      omega⟩)
    have hsize := hF x hxS
    rw [← hj] at hsize
    refine ((hsize.of_local (X := T) fun w hw hwx ↦ hTS (mem_inter.2 ⟨hw, mem_compl.2 fun hwW ↦ ?_⟩)).glue_of_zero (F := SecondEntryForms.ofSurfaceMove 𝔟.hG W 𝔞) hzero).mono_const (by linarith only [hA₀, hγ])
    have h₁ : dinf w x ≤ C.L ^ j + 2 := by simpa [mem_siteNbhd] using hwx
    have h₂ := hxW w hwW
    rw [dinf_comm] at h₂
    have h₃ : P.oldOrder n < j := by
      by_contra! h
      have h₄ : C.L ^ j ≤ C.L ^ P.oldOrder n := Nat.pow_le_pow_right C.L_pos h
      omega
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hxΩ : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 j := by rw [hj]; exact (mem_sdiff.1 ((h𝒳.chainOldSeq hL).mem_sdiff_sc x)).1
    have h₄ := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL h₃ w hwW x hxΩ
    rw [hi, Nat.add_sub_cancel] at h₄
    rw [hi, pow_succ] at h₁
    have h₅ : 1 ≤ C.L ^ i := Nat.one_le_pow _ _ C.L_pos
    have h₆ : C.L + 3 ≤ C.M := by
      have h₇ : C.L ^ 2 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)
      have h₈ : 2 * C.L ≤ C.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h₇ : (C.L + 3) * C.L ^ i ≤ C.M * C.L ^ i := Nat.mul_le_mul_right _ h₆
    have h₈ : (C.L + 3) * C.L ^ i = C.L ^ i * C.L + 3 * C.L ^ i := by ring
    omega
  · push Not at hzero
    obtain ⟨z, hz, hθz⟩ := hzero
    have hzW : z ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (6 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) := by_contra fun h ↦ hθz (hθ.eq_zero z h)
    have hjh : j ≤ P.oldOrder n := by
      rw [hj] at hz ⊢
      exact h𝒳.sc_le_oldOrder hL 𝔟.eMc_add_two_le hz (siteNbhd_mono subset_rfl (by omega) hzW)
    have hjL : C.L ^ j ≤ C.L ^ P.oldOrder n := Nat.pow_le_pow_right C.L_pos hjh
    have hnb : siteNbhd {x} (3 * C.L ^ P.oldOrder n) ⊆ ℓ.surfaceSites P.toOperationParams 𝒳 Y 𝔟.eMc := by
      rw [hj] at hz
      exact h𝒳.siteNbhd_subset_surfaceSites 𝔟 hL he hY (hT hx) hz hzW
    have hmove (X : Finset (Site C.size)) : (SecondEntryForms.ofSurfaceMove 𝔟.hG W 𝔞).IsOfSizeOn W X {x} j β (1029 * N * r + (C.L : ℝ) ^ 3 * a₁) := by
      refine H.isOfSizeOn hGc hβ₀ hr hr' (by positivity) hjh ((siteNbhd_mono subset_rfl (by omega)).trans hnb) fun _ μ ↦ ?_
      have h₁ := h𝒳.pow_mul_norm_current_le (hL := hL) (hG := 𝔟.hG) (V := W) (V₀ := V₀) (x := x) ha (fun j b hb hbx ↦ hcur j b hb (hbx ▸ hx)) (fun b hb ↦ ?_) μ
      · rw [← hj] at h₁
        exact h₁
      · by_cases hbW : b ∈ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        · exact hV₀ b hbW
        · rw [hV₀' b hbW, H.eq_one b hbW (hnb (siteNbhd_mono subset_rfl (by omega) (mem_bondsIn.1 hb).1))]
    by_cases hone : ∀ z, d1 x z ≤ C.L ^ j → θ z = 1
    · exact ((hmove T).glue_of_one (F' := F₂) hone).mono_const (by linarith only [hA₀, hγ])
    · push Not at hone
      obtain ⟨z', hz', hθz'⟩ := hone
      have hm : siteNbhd {x} (C.L ^ j + 2) ⊆ S := fun w hw ↦ by
        refine hS x (hnb (subset_siteNbhd _ _ (mem_singleton_self x))) (mem_sdiff.2 ⟨siteNbhd_mono subset_rfl (by omega) hw, fun hwW ↦ hθz' (hθ.eq_one z' (mem_siteNbhd.2 ⟨w, hwW, ?_⟩))⟩)
        have h₁ : dinf w x ≤ C.L ^ j + 2 := by simpa [mem_siteNbhd] using hw
        have h₂ := (dinf_le_d1 x z').trans hz'
        have h₃ := dinf_triangle z' x w
        rw [dinf_comm z' x, dinf_comm x w] at h₃
        omega
      have hxS : x ∈ S := hm (subset_siteNbhd _ _ (mem_singleton_self x))
      have hsize := hF x hxS
      rw [← hj] at hsize
      refine (SecondEntryForms.IsOfSizeOn.glue (X := T) (κ := 1) (h := P.oldOrder n) hβ₀ hβ₁ zero_le_one H.isGField hθ₀ (fun z z' ↦ by rw [one_mul]; exact hθd z z') hjh ((siteNbhd_mono subset_rfl (by omega)).trans hnb) hm (hmove _) hsize).mono_const (le_of_eq (by ring))

end Forms

omit [NeZero N] in
/-- **The current of the field `𝖢₂` of `lem:inner-regular`** in the units of the old sequence, at the bonds which start in `W'`: their plaquettes lie in `W⁺`. -/
theorem IsInnerRegular.spacing_pow_mul_norm_current_le {𝔟 : BoundaryParams C G} (hin : h𝒳.IsInnerRegular 𝔟 hL F α) (j : ℕ) (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn (ℓ.chainOldΩ P.toOperationParams 𝒳 j)) (hbW : b.2 ∈ ℓ.linkSupport) :
    C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) 𝔟.hG (h𝒳.chainInnerField 𝔟 hL F).toConfig b.1 b.2‖ ≤ α := by
  have hjk : j ≤ C.k := (((h𝒳.chainOldSeq hL).toDomSeq.mem_iff b.2 j).1 (mem_bondsIn.1 hb).1).trans ((h𝒳.chainOldSeq hL).toDomSeq.sc_le b.2)
  have hnb : siteNbhd {b.2} 1 ⊆ ℓ.supportPlus := fun z hz ↦ by
    refine ℓ.mem_supportPlus_of_mem_linkSupport_of_dinf_le hbW ?_
    have h₁ : dinf z b.2 ≤ 1 := by simpa [mem_siteNbhd] using hz
    have h₂ : 1 ≤ C.M := Nat.one_le_pow _ _ C.L_pos
    have h₃ : C.M * 28 ≤ C.M * C.L := Nat.mul_le_mul_left _ hL
    omega
  exact (le_div_iff₀' (pow_pos (C.spacing_pos j) 3)).1 (((restrict_mem_regularFields_iff _).1 hin.mem_regularFields).2 j hjk b (innerBondsIn_mono hnb (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1)) hb)

/-- **The pair of the third field is a regular argument** (Core, `lem:glued-admissible`(i), (ii)), in the frame of `lem:second-pair-frame`, on the sites `T` of the domain `Y₂` in `W'`: its configuration is `e^{ia₀𝔞'}𝖦'` with the gauge field `𝖦'` which is regular for the old sequence with the constant `t'`, the form `𝔞'` is at most `n'` in the units, and its second entry `θJ' + (1 - θ)𝕁'₂` has a divergence form over `𝖦'` with five numbers of at most a multiple of `α + r + γ_c`, with the numbers `r` and `γ_c` of `lem:second-pair-frame`(i), (iii). -/
theorem IsSecondPairFrame.isRegularArgument [ConnectedSpace G.carrier] (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh) (hin : h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F α) (hM₁ : 5 ≤ 𝔫.toBoundaryParams.M₁) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) (hV : V.toConfig = ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig)
    {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc θ θ₁) (hθ₀ : ∀ x, θ x ∈ Set.Icc 0 1) (hθd : ∀ x z, |θ x - θ z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {r γ₀ n' : ℝ} (hr : r = 2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))) (hr₀ : 0 ≤ r) (hr' : r ≤ 1 / (48 * √N)) (hα₀ : 0 ≤ α) (ht : 0 ≤ K * (t + ς)) (ht' : K * (t + ς) ≤ t') (hα : α ≤ t') (hn₀ : 0 ≤ n') (hn' : K * (τ₀ + ς + s₂) ≤ n') (hγ : 0 ≤ K * (γ₀ + s₂))
    {F₀ : SecondEntryForms N C.size} (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) U.toConfig (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U.toConfig (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y β γ₀)
    {q : PairOn N T} (hqU : ∀ b : bondsIn T, q.U b = expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) V.toConfig b.1.1 b.1.2) (hqm : ∀ b, q.J b ∈ G.lieC)
    (hqJ : ∀ b (hb : b ∈ innerBondsIn T), q.J ⟨b, innerBondsIn_subset_bondsIn T hb⟩ = (θ b.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) V.toConfig) b.1 b.2 +
      (1 - θ b.2 : ℂ) • AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v) (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config)) b.1 b.2) :
    (h𝒳.chainOldSeq hL).IsRegularArgument 𝔫.cubeTest.hG n β t' n' (9 * (1029 * N * r + (C.L : ℝ) ^ 3 * α + K * (γ₀ + s₂))) univ q (SupportField.restrict T V) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)
      ((SecondEntryForms.ofSurfaceMove 𝔫.toBoundaryParams.hG V.toConfig (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)).glue (ℓ.secondFrameEntry P 𝒳 𝔫.cubeTest.hG (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y Y₂ θ' v A U.toConfig B.config y F₀) (C.spacing 0 : ℂ) V.toConfig θ) := by
  have hGc : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hVG : IsGField G V.toConfig := V.isGField_toConfig
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site C.size), S = (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := ⟨_, rfl⟩
  obtain ⟨hF, hs, -⟩ := H.entry F₀ γ₀ hF₀ hs₀
  have hmemS {x : Site C.size} (h₁ : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂) (h₂ : x ∈ ℓ.linkSupport) (h₃ : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2) : x ∈ S := by rw [hS]; exact mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, h₃⟩, h₂⟩
  have hSO : S ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳 := fun x hx ↦ by rw [hS] at hx; exact mem_compl.2 (mem_sdiff.1 (mem_inter.1 hx).1).2
  have hUV : EqOnBondsIn S (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U.toConfig) V.toConfig := fun b hb ↦ by rw [hV]; exact (eqOnBondsIn_cutPairConfig b (bondsIn_mono hSO hb)).symm
  have hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig b.1 b.2 = 1 := fun b hb ↦ congrArg Subtype.val (h𝒳.chainInnerField_of_notMem hL hb)
  have hmove : IsSurfaceMove G (ℓ.chainNbhd P.toOperationParams 𝒳 2) (ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc) (P.oldOrder n) β r V.toConfig (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) := by
    rw [hr, hV]
    exact H.isSurfaceMove hM₁ hY (hV ▸ hVG) hU₂ hβ₀ (by linarith only [hr₀, hr])
  rw [← hS] at hF hs ⊢
  have hTY : T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := hT.trans inter_subset_left
  have hTS : T ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 ⊆ S := fun x hx ↦ hmemS (mem_inter.1 (hT (mem_inter.1 hx).1)).1 (mem_inter.1 (hT (mem_inter.1 hx).1)).2 (mem_compl.1 (mem_inter.1 hx).2)
  have hSn : ∀ x ∈ ℓ.surfaceSites P.toOperationParams 𝒳 Y₂ 𝔫.toBoundaryParams.eMc, siteNbhd {x} (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ S := fun x hx z hz ↦
    hmemS (h𝒳.siteNbhd_subset_unionSites 𝔫.toBoundaryParams hL hY hx (mem_sdiff.1 hz).1) (h𝒳.mem_linkSupport_of_near_surfaceSites 𝔫.toBoundaryParams hL hx (mem_sdiff.1 hz).1 (mem_sdiff.1 hz).2) (mem_sdiff.1 hz).2
  have hVe : EqOnBondsIn T V.toConfig ((SupportField.restrict T V).extend 1).toConfig := (SupportField.eqOnBondsIn_toConfig_extend_restrict T V 1).symm
  have hform := (isFormOf_gluedPair (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (θ := θ) (S := S) (J₂ := AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v) (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config)))
    𝔫.one_le_eMc hY hθ hmove (hF.congr hUV) hL hTY hTS hGc).congr hVe
  have hsize := (isOfUnitSizeOn_gluedPair (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams) (θ := θ) (S := S) (T := T) (V₀ := (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) (a₁ := α) 𝔫.one_le_eMc hY hθ hθ₀ hθd hβ₀ hβ₁ hr₀ hr' hα₀ hγ hmove
    (fun b hb ↦ by rw [hV]; exact ite_eq_right fun h' ↦ mem_compl.1 (mem_bondsIn.1 h').1 (mem_bondsIn.1 hb).1) hU₂ (fun j b hb hbT ↦ hin.spacing_pow_mul_norm_current_le j b hb (mem_inter.1 (hT hbT)).2) (hs.congr hUV) hTY hTS hSn hGc).congr hVe
  have hval {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn S) : ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A b.1 b.2 = ℓ.secondFrameForm P 𝒳 Y₂ θ' v y B.form A b.1 b.2 := by rw [hS] at hb; exact Form1.ofBondsIn_of_mem _ hb
  have hval₀ {b : Fin 4 × Site C.size} (hb : b ∉ bondsIn S) : ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A b.1 b.2 = 0 := by rw [hS] at hb; exact Form1.ofBondsIn_of_notMem _ hb
  have hzero : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  have hspn {x : Site C.size} : 0 < (h𝒳.chainOldSeq hL).spacingAt x := C.spacing_pos _
  have hunit {x : Site C.size} (hx : x ∈ S) : unitNorm (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U.toConfig) (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y B.form A) ((h𝒳.chainOldSeq hL).spacingAt x) x ≤ n' := by
    rw [hS] at hx
    exact (H.unitNorm_le x hx).trans hn'
  refine
    { regular := H.restrict_mem_regularFields hin hT hV ht ht' hα
      eq := fun b ↦ hqU b
      form_mem := fun b _ ↦ ?_
      form_le := fun x _ μ hb ↦ ?_
      grad_le := fun x _ μ ν hp ↦ ?_
      J_mem := hqm
      forms := ⟨hform.K_mem, hform.K_antisymm, hform.ψ_mem, hform.p_mem, fun b hb ↦ (hqJ b hb).trans (hform.eq b hb)⟩
      size := hsize.isOfSizeOn_layerOf hβ₀ n }
  · by_cases hb : b ∈ bondsIn S
    · rw [hval hb]
      rw [hS] at hb
      exact H.form_mem b hb
    · rw [hval₀ hb]
      exact hzero
  · by_cases hbS : (μ, x) ∈ bondsIn S
    · rw [hval hbS]
      exact (mul_norm_le_unitNorm hspn.le μ).trans (hunit (mem_bondsIn.1 hbS).1)
    · rw [hval₀ hbS, norm_zero, mul_zero]
      exact hn₀
  · by_cases hpS : plaqCorners x μ ν ⊆ S
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqCorners_subset_iff.1 hpS
      obtain ⟨k₁, k₂, k₃, k₄⟩ := plaqCorners_subset_iff.1 hp
      have hbν : (ν, x) ∈ bondsIn S := mem_bondsIn.2 ⟨h₁, h₃⟩
      have hbν' : (ν, x + unit C.size μ) ∈ bondsIn S := mem_bondsIn.2 ⟨h₂, h₄⟩
      have hbμ : (μ, x) ∈ bondsIn S := mem_bondsIn.2 ⟨h₁, h₂⟩
      have h₅ : Dfw (C.spacing 0 : ℂ) ((SupportField.restrict T V).extend 1).toConfig μ (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A ν) x = gradU (C.spacing 0 : ℂ) (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U.toConfig) (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y B.form A) (μ, ν) x := by
        rw [gradU, Dfw, Dfw, ← hVe (μ, x) (mem_bondsIn.2 ⟨k₁, k₂⟩), ← hUV (μ, x) hbμ, hval hbν, hval hbν']
      rw [h₅]
      exact (sq_mul_norm_gradU_le_unitNorm hspn.le (μ, ν)).trans (hunit h₁)
    · obtain ⟨w, hw, hwS⟩ := not_subset.1 hpS
      have hwW : w ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 := by_contra fun h ↦ hwS (hmemS (mem_inter.1 (hT (hp hw))).1 (mem_inter.1 (hT (hp hw))).2 h)
      have hxw : dinf x w ≤ 2 := by
        have h₀ : plaqCorners x μ ν ⊆ siteNbhd {x} 2 := plaqCorners_subset_of_plaqCell fun z hz ↦ by
          have := ofs_mem_siteNbhd_of_mem_boxHull (x := x) (x' := x) (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) (subset_boxHull _ (Or.inl hz))
          simpa [d1_self] using this
        have h₁ := h₀ hw
        rw [dinf_comm]
        simpa [mem_siteNbhd] using h₁
      have h₁ : ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A ν x = 0 := hmove.form_eq_zero x (mem_siteNbhd.2 ⟨w, hwW, by omega⟩) ν
      have h₂ : ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A ν (x + unit C.size μ) = 0 := hmove.form_eq_zero _ (mem_siteNbhd.2 ⟨w, hwW, (dinf_triangle _ x w).trans (by have := dinf_add_unit x μ; omega)⟩) ν
      rw [Dfw, h₁, h₂, Ad, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero, mul_zero]
      exact hn₀

end Label.AreSmallOld

end CoreLean.WilsonLoop
