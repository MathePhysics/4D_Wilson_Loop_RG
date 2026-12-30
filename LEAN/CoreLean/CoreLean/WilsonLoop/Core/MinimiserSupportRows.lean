module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.CubeFieldOnSupport
public import CoreLean.WilsonLoop.Core.ExpansionFixedPointGrid

/-!
# A minimiser at complex data reads the data on its support only

Core, `def:chain-pair`(ii), `def:label-data`(ii), the convention after `def:successive-sequences`: the minimiser on a support `W` about a centre is a function of the data on the bonds of the layers with both ends in `W`.  At real rows the Landau critical field reads the rows
through their constraint on these bonds, which on a wide support reads the rows there only, and it is unique; at complex rows the two holomorphic families, of the given rows and of the rows cut off to `W`, agree by the identity theorem.  So the minimiser at data `V` is the minimiser about the centre
(`DomainSeq.centredMinimiser`), which replaces `V` off `W` by the data of the centre.

* `DomainSeq.IsSupportBackgroundBase.supportBackgroundField_congr`: the background field reads the rows on the support only.
* `DomainSeq.IsComplexAxialMinimiserDefined.centredMinimiser_eq`: **the minimiser about the centre is defined, and it is the minimiser at the data as they are**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational SequenceIndex BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ}

/-- **The background field on a support reads the rows on the support only** (Core, `thm:background-field`(ii), `thm:critical`(ii)). -/
theorem IsSupportBackgroundBase.supportBackgroundField_congr {V₀ : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ} (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hB₆ : 0 ≤ B₆) (hW : D.toSeqDom.IsWide (S.toTorus W)) (hRM : 2 * D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM) {B B' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) (hB' : B' ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) (hBB : ∀ c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W), B c = B' c) :
    D.supportBackgroundField hG W V₀ U₀ ρ B₆ B = D.supportBackgroundField hG W V₀ U₀ ρ B₆ B' := by
  classical
  -- the rows cut off to the support
  obtain ⟨p, hp⟩ : ∃ p : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ), ∀ B c, p B c = if c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W) then B c else 0 :=
    ⟨LinearMap.pi fun c ↦ if c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W) then LinearMap.proj c else 0, fun B c ↦ by rw [LinearMap.pi_apply]; split_ifs <;> rfl⟩
  have hn (B) : ‖p B‖ ≤ ‖B‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦ by
    rw [hp]
    split_ifs
    exacts [norm_le_pi_norm B c, by rw [norm_zero]; exact norm_nonneg _]
  have hpC {B} (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) : p B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ := ⟨fun c ↦ by
    rw [hp]
    split_ifs
    exacts [hB.1 c, (G.lieCSubmodule hG).zero_mem], (hn B).trans hB.2⟩
  have hpR {B} (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) : p B ∈ rowPolydisc G (LBond D.toSeqDom) ρ := ⟨fun c ↦ by
    rw [hp]
    split_ifs
    exacts [hB.1 c, G.zero_mem_lie], (hn B).trans hB.2⟩
  have hφ := h.isLandauFamilyOn_supportBackgroundField
  have hφp : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D) (U₀.toConfig.cast D.size_eq_N0) ρ B₆ fun B ↦ D.supportBackgroundField hG W V₀ U₀ ρ B₆ (p B) :=
    { analyticOnNhd := fun B hB ↦ (hφ.analyticOnNhd _ (hpC hB)).comp (p.toContinuousLinearMap.analyticAt B)
      complex := fun B hB ↦ by
        have h := hφ.complex _ (hpC hB)
        exact ⟨h.piF1_eq, h.inLandauGauge, h.backgroundFieldNorm_le.trans (mul_le_mul_of_nonneg_left (hn B) hB₆)⟩
      real := fun B hB ↦ (hφ.real _ (hpR hB)).of_constraint_eq (funext fun c ↦
        retained_principal_constraint_local _ _ _ _ c.1 (fun b hb ↦ by
          have e : p B b = B b := (hp B b).trans (ite_eq_left (retained_support_constraint_reads_inside _ hW hRM c.1 b c.2 hb))
          simp only [retainedBackgroundMovedData, e]) fun _ _ ↦ rfl) }
  have key {B} (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) : D.supportBackgroundField hG W V₀ U₀ ρ B₆ B = D.supportBackgroundField hG W V₀ U₀ ρ B₆ (p B) := hφp.backgroundFieldOn_eqOn h.isLandauUniqueOn hB
  have e : p B = p B' := funext fun c ↦ by
    rw [hp, hp]
    split_ifs with hc
    exacts [hBB c hc, rfl]
  rw [key hB, key hB', e]

variable {Z : MinimiserCentre G S} {V : ComplexData N S}

/-- **The minimiser at complex data is the one about its centre** (Core, `def:chain-pair`(ii), `def:label-data`(ii)): where the minimiser about the centre `Z` is defined at the data `V` as they are, it is defined at the data which off the support `W` are those of the
centre, and the two are equal. -/
theorem IsComplexAxialMinimiserDefined.centredMinimiser_eq (h : D.IsComplexAxialMinimiserDefined hG W a₀v Z.data Z.field Z.radius Z.bound (V.toLayer D)) (hB₆ : 0 ≤ Z.bound) (hW : D.toSeqDom.IsWide (S.toTorus W))
    (hRM : 2 * D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM) :
    D.IsCentredMinimiserDefined hG W a₀v Z V ∧ D.centredMinimiser hG W Z V = D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound (V.toLayer D) := by
  have hc (c : LBond D.toSeqDom) : c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W) ∧ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D c = V.toLayer D c ∨
      c ∉ retainedLayerBonds D.toSeqDom (S.toTorus W) ∧ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D c = Z.data.toLayer D c := by
    by_cases hc : (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W
    · exact .inl ⟨mem_retainedLayerBonds_toTorus_iff.2 hc, ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hc⟩
    · exact .inr ⟨fun h ↦ hc (mem_retainedLayerBonds_toTorus_iff.1 h), ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hc⟩
  have h0 : 0 ≤ Z.radius := (norm_nonneg _).trans h.layerRows_mem.2
  have hmem : WilsonLoop.layerRows ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D) (Z.data.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) Z.radius := by
    refine ⟨fun c ↦ ?_, (pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_⟩
    all_goals rcases hc c with ⟨-, e⟩ | ⟨-, e⟩
    · simpa only [WilsonLoop.layerRows, e] using h.layerRows_mem.1 c
    · have e₀ : WilsonLoop.layerRows ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D) (Z.data.toLayer D) c = 0 := by
        simp only [WilsonLoop.layerRows, e, mul_inv_cancel, Average.logU_one, smul_zero]
      exact e₀ ▸ (G.lieCSubmodule hG).zero_mem
    · simpa only [WilsonLoop.layerRows, e] using (norm_le_pi_norm _ c).trans h.layerRows_mem.2
    · simpa only [WilsonLoop.layerRows, e, mul_inv_cancel, Average.logU_one, smul_zero, norm_zero] using h0
  have heq := h.isSupportBackgroundBase.supportBackgroundField_congr hB₆ hW hRM hmem h.layerRows_mem fun c hcW ↦ by
    rcases hc c with ⟨-, e⟩ | ⟨hn, -⟩
    · simp only [WilsonLoop.layerRows, e]
    · exact absurd hcW hn
  refine ⟨⟨h.isSupportBackgroundBase, fun c ↦ ?_, hmem, fun p hp ↦ ?_⟩, ?_⟩
  · rcases hc c with ⟨-, e⟩ | ⟨-, e⟩
    · simpa only [e] using h.norm_mul_inv_sub_one_lt c
    · simp only [e, mul_inv_cancel, Units.val_one, sub_self, norm_zero, zero_lt_one]
  · rw [heq]
    exact h.chart p hp
  · simp only [centredMinimiser, complexAxialMinimiser, complexAxialForm, heq]

end CoreLean.WilsonLoop.DomainSeq

end
