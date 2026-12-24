module

public import CoreLean.RetainedLinearisingPairNorms
public import CoreLean.RetainedPairOperators
public import CoreLean.RetainedLandauOperatorsCurrent
public import CoreLean.RetainedLandauOperatorsComplexAverage

@[expose] public section

/-! Weighted, Lie and analytic properties of the actual first Landau lift. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds SFAnalytic PairConcrete CompressedInverse SmallFieldBlocks BlockHolonomies SequenceSymmetry
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))

/-- The lift from retained layer data to fine forms for the actual first Landau precision. -/
def retainedLinearisingHpi (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms) :
    Rows[ΩD] →ₗ[ℂ] Forms := dirichletHpi hG ΩD V J ∘ₗ retainedLayerExtendL ΩD

theorem retainedLayerExtendL_eq (ΩD : Set Torus) (ν : Rows[ΩD]) :
    retainedLayerExtendL ΩD ν = extendLayerData S ν := by
  funext c
  by_cases hc : c ∈ Layer[ΩD]
  · simp [retainedLayerExtendL, extendLayerData, hc]
  · simp [retainedLayerExtendL, extendLayerData, hc]

/-- The physical lift always lands in the supported fine Lie space. -/
theorem retainedLinearisingHpi_mem (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (ν : Rows[ΩD]) : ∀ i x, retainedLinearisingHpi hG ΩD V J ν i x ∈ G.lieC := by
  let H := retainedLinearisingHpi hG ΩD V J
  have hf : piF1 hG (S.ef ⁻¹' ΩD) (H ν) = H ν := by
    unfold H retainedLinearisingHpi dirichletHpi
    simp only [LinearMap.comp_apply]
    exact P_cinv (piF1_idem hG _ ) _
  intro i x
  rw [← hf]
  exact QLieC.piF1_mem hG _ _ i x

/-- The arbitrary-weight estimate of the retained pair is the input to
the linearising contraction for Hπ. -/
theorem retainedLinearisingHpi_weighted (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    {δ θ B : ℝ} (hδ : 0 ≤ δ) (hδθ : δ ≤ θ / 2) (hB : B ≤ max 1 B)
    (hH : RetainedPairMinimiserBound ΩD V (dirichletHpi hG ΩD V J) θ B) :
    RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) (max 1 B) δ := by
  intro w hw ν
  have hν := retainedLinearisingLayerNorm_nonneg ΩD w (fun p => (hw.1 p).le) ν
  have hRow := (retainedLinearisingLayerNorm_le ΩD w ν hν).1 le_rfl
  have h := hH w δ hδ hδθ hw ν _ hν hRow
  change landauFieldNorm V w (dirichletHpi hG ΩD V J (retainedLayerExtendL ΩD ν)) ≤ _
  rw [retainedLayerExtendL_eq ΩD ν]
  exact h.trans (mul_le_mul_of_nonneg_right hB hν)

/-- The existing layer right inverse applies to the Lie-valued retained
data produced by the bounded linearising fixed point. -/
theorem retainedLinearisingHpi_rightInverse (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hQ : ∀ (A : Forms), (∀ i x, A i x ∈ G.lieC) → ∀ c : Layer[ΩD],
      Qseq S (fun _ => True) logUnit V A c.val ∈ G.lieC)
    (hπ : let F := dirichletGpi S hG (⟨fun _ => True, logUnit, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
      IsUnit (kerLin (ι := Layer[ΩD]) (V := lieCE hG) (retainedLayerGreenKernel hG V F)))
    (ν : Rows[ΩD]) (hν : ∀ c, ν c ∈ G.lieC) :
    retainedLinearisingAverage ΩD V (retainedLinearisingHpi hG ΩD V J ν) = ν := by
  let F := dirichletGpi S hG (⟨fun _ => True, logUnit, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
  have hSupp (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) : ∀ i x, A i x ∈ G.lieC := by
    rw [← hA]
    exact QLieC.piF1_mem hG _ A
  funext c
  change Qseq S (fun _ => True) logUnit V (dirichletHpi hG ΩD V J (retainedLayerExtendL ΩD ν)) c.val = ν c
  rw [retainedLayerExtendL_eq ΩD ν]
  exact retained_landau_layer_rightInverse hG ΩD V F hπ (P_cinv (piF1_idem hG _))
    (fun A hA => hQ A (hSupp A hA)) ν hν c

/-- Pointwise holomorphy of a retained lift gives holomorphy in the
continuous linear operator space used for joint linearisation. -/
theorem retainedLinearisingHpi_analytic_of_values (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X J : Forms)
    (h : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun p : Forms × Forms =>
      dirichletHpi hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2 (extendLayerData S ν)) (X,J)) :
    AnalyticAt ℂ (fun p : Forms × Forms =>
      (retainedLinearisingHpi hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2).toContinuousLinearMap)
        (X,J) := by
  let H (p : Forms × Forms) := retainedLinearisingHpi hG ΩD
    (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2
  let E := Rows[ΩD] × Forms
  let M (p : Forms × Forms) : Module.End ℂ E :=
    (0 : E →ₗ[ℂ] Rows[ΩD]).prod ((H p).comp (LinearMap.fst ℂ Rows[ΩD] Forms))
  have hM (z : E) : AnalyticAt ℂ (fun p => M p z) (X,J) := by
    have hp : AnalyticAt ℂ (fun p => H p z.1) (X,J) := by
      change AnalyticAt ℂ (fun p : Forms × Forms =>
        dirichletHpi hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2
          (retainedLayerExtendL ΩD z.1)) (X,J)
      rw [retainedLayerExtendL_eq ΩD z.1]
      exact h z.1
    exact analyticAt_const.prod hp
  have hMc := eclm_analyticAt hM
  let I : Rows[ΩD] →L[ℂ] E := ContinuousLinearMap.inl ℂ Rows[ΩD] Forms
  let P : E →L[ℂ] Forms := ContinuousLinearMap.snd ℂ Rows[ΩD] Forms
  let T : (E →L[ℂ] E) →L[ℂ] (Rows[ΩD] →L[ℂ] Forms) :=
    (ContinuousLinearMap.compL ℂ Rows[ΩD] E Forms P).comp
      ((ContinuousLinearMap.compL ℂ Rows[ΩD] E E).flip I)
  have hRep (p : Forms × Forms) : T (eclm (M p)) = (H p).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro ν
    rfl
  have hTa : AnalyticAt ℂ (fun L : E →L[ℂ] E => T L) (eclm (M (X,J))) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := E →L[ℂ] E) (F := Rows[ΩD] →L[ℂ] Forms)
      T (eclm (M (X,J)))
  have ht : AnalyticAt ℂ (fun p => T (eclm (M p))) (X,J) :=
    hTa.comp (f := fun p : Forms × Forms => eclm (M p)) hMc
  simpa only [hRep] using ht

/-- The plaquette constant for the physical global wide class. -/
theorem retainedLinearising_plaquettes (U : Cfg) (α₀ : ℝ) (hα₀ : 0 ≤ α₀)
    (hR : 21 * S.L ≤ S.R) (h320 : 320 * (S.L : ℝ) * (S.L : ℝ)^S.mM * α₀ ≤ 1)
    (hReg : S.toDomSeq.RegWide G S.mM U α₀ Set.univ) :
    ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
      ((30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀) * (a0 S / sp S.L S.k j)^2) := by
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR
  intro j _ i k x hx
  have hp := S.toDomSeq.wide_plaquettes_torus hRM hα₀ h320 hReg i k hx
  change _ ≤ 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀ / ((S.L : ℝ)^j)^2 at hp
  have hSpacing : a0 S / sp S.L S.k j = ((S.L : ℝ)^j)⁻¹ := by
    change eta S.L S.k / ((S.L : ℝ)^j * eta S.L S.k) = _
    field_simp [(eta_pos (k := S.k) S.Lpos).ne']
  rw [hSpacing, inv_pow, ← div_eq_mul_inv]
  exact hp

end

end CoreLean.WalkLocal
