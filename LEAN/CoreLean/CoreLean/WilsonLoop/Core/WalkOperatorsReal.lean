module

public import CoreLean.BlockInverseProj
public import CoreLean.LAPermReal
public import CoreLean.PairDirichletSecondOperators
public import CoreLean.PropagatorsCorPhysicalAssembly
public import CoreLean.RetainedSecondOperators
public import CoreLean.UnitWalksStatement
public import CoreLean.WalkBlockInvConcrete
public import CoreLean.WilsonLoop.Core.LandauOperatorsReal

/-!
# The operators of the walks are real at a regular gauge field

Core, `prop:parameter-field`(i) and `thm:landau-operators`(iv), "A gauge field": at a gauge field `V` which is regular on the wide domain of the walks, and at a hermitian current, the operators which the three families of walks expand, `H`, `H₀`, and `G̃`, map the objects with values in `𝔤` to forms with values in `𝔤`.

* `WalkFamilies.IsWalkGaugeField`: the gauge fields of `thm:walks` which are regular themselves, without a complex move.
* `WalkLocal.dirichletHpi_mem_realForms`, `WalkLocal.dirichletH0_mem_realForms`, `WalkLocal.secondProjectedGreen_mem_realForms`: the three operators at a gauge field with real averages.
* `WalkFamilies.exists_operatorsReal`: **the three operators are real at every regular gauge field**, with one constant for all block sizes above a cutoff.

The compressed inverses are `0` where an operator is not invertible, so that no invertibility of the corrected operators is asked for.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceOperators SequenceIndex PairConcrete ConcretePairing SFBounds CompressedInverse SequenceSymmetry SmallFieldBlocks WalkLocal WalkBridge

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace WalkLocal

omit [NeZero N] in
/-- The compression of a form with values in `𝔤` is a real supported form. -/
theorem piF1_mem_realForms (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) {A : Forms} (hA : ∀ i x, A i x ∈ G.lie) :
    piF1 hG (S.ef ⁻¹' ΩD) A ∈ retainedRealForms hG ΩD := by
  refine ⟨piF1_idem hG _ _, fun i x ↦ ?_⟩
  change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun y ↦ piProj hG (A i y)) x ∈ G.lie
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
  · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hA i x))]
    exact hA i x
  · rw [Set.indicator_of_notMem hx]
    exact G.zero_mem_lie

/-- The compressed inverse of an operator whose compression is real is real, also where the compression is not invertible, since then it is `0`. -/
theorem cinv_mem_realForms (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (Δ : Module.End ℂ Forms)
    (hΔ : ∀ A ∈ retainedRealForms hG ΩD, piF1 hG (S.ef ⁻¹' ΩD) (Δ (piF1 hG (S.ef ⁻¹' ΩD) A)) ∈ retainedRealForms hG ΩD) :
    ∀ A ∈ retainedRealForms hG ΩD, cinv (piF1 hG (S.ef ⁻¹' ΩD)) Δ A ∈ retainedRealForms hG ΩD := by
  intro A hA
  by_cases h : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) Δ)
  · exact retainedFluctuation_cinv_mem_real hG ΩD V Δ h hΔ A hA
  · have h₀ : cinv (piF1 hG (S.ef ⁻¹' ΩD)) Δ = 0 := by
      rw [cinv, Ring.inverse_non_unit _ h, mul_zero]
    rw [h₀]
    exact (retainedRealForms hG ΩD).zero_mem

omit [NeZero N] in
/-- A complex linear map which maps the forms with values in `𝔤` to data with values in `𝔤` maps those with values in `𝔤^c` to data with values in `𝔤^c`. -/
theorem mem_lieC_of_mem_lie (hG : G.LieInput) (T : Forms →ₗ[ℂ] (LBond S → Mat)) (hT : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, T A c ∈ G.lie) {A : Forms} (hA : ∀ i x, A i x ∈ G.lieC) (c : LBond S) :
    T A c ∈ G.lieC := by
  have h₁ := hT (fun i x ↦ (1 / 2 : ℂ) • (A i x + (A i x)ᴴ)) (fun i x ↦ (GaugeGroup.lieC_parts hG (hA i x)).1) c
  have h₂ := hT (fun i x ↦ (-Complex.I / 2) • (A i x - (A i x)ᴴ)) (fun i x ↦ (GaugeGroup.lieC_parts hG (hA i x)).2.1) c
  have h : A = (fun i x ↦ (1 / 2 : ℂ) • (A i x + (A i x)ᴴ)) + Complex.I • (fun i x ↦ (-Complex.I / 2) • (A i x - (A i x)ᴴ) : Forms) :=
    funext fun i ↦ funext fun x ↦ (GaugeGroup.lieC_parts hG (hA i x)).2.2
  rw [h, map_add, map_smul]
  exact (G.lieCSubmodule hG).add_mem (GaugeGroup.lie_subset_lieC h₁) ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC h₂))

section Operators

variable (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))

/-- The lift `F Q^* (QFQ^*)⁻¹` of data with values in `𝔤` is a real supported form, for an operator `F` which maps the real supported forms to such forms and reads the supported part only. -/
theorem layerLift_mem_realForms (F : Module.End ℂ Forms) (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, Qseq S (fun _ ↦ True) logM V A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, F A ∈ retainedRealForms hG ΩD) (hFP : ∀ A, F (piF1 hG (S.ef ⁻¹' ΩD) A) = F A) {ν : LBond S → Mat} (hν : ∀ c, ν c ∈ G.lie) :
    F (QseqStar S (fun _ ↦ True) logM V (retainedLayerInverseL hG ΩD V F ν)) ∈ retainedRealForms hG ΩD := by
  rw [← hFP]
  exact hF _ (piF1_QseqStar_mem_retainedRealForms hG ΩD V hQ _ (retainedLayerInverseL_mem_lie hG ΩD V F hQ hF hFP ν hν))

omit [NeZero N] in
/-- The layer inverse reads the projection of the data onto `𝔤^c` only. -/
theorem retainedLayerInverseL_projD (F : Module.End ℂ Forms) (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD V F (WalkFamilies.projD hG S ν) = retainedLayerInverseL hG ΩD V F ν := by
  have h : retainedLayerScale hG (retainedLayerRestrictL ΩD (WalkFamilies.projD hG S ν)) = retainedLayerScale hG (retainedLayerRestrictL ΩD ν) := by
    refine congrArg (WithLp.toLp 2) (funext fun c ↦ Subtype.ext ?_)
    change flat (piProj hG ((c.val.ac : ℂ) • piProj hG (ν c.val))) = flat (piProj hG ((c.val.ac : ℂ) • ν c.val))
    rw [proj_smul, piProj_idem, proj_smul]
  have h' : retainedLayerScaleL hG (retainedLayerRestrictL ΩD (WalkFamilies.projD hG S ν)) = retainedLayerScaleL hG (retainedLayerRestrictL ΩD ν) := h
  simp only [retainedLayerInverseL, retainedLayerGreenSolve, LinearMap.comp_apply, h']

/-- The lift `G Q^*` reads the projection of the data onto `𝔤^c` only, where `Q` maps the forms with values in `𝔤` to such data, since `X - πX` is orthogonal to `𝔤^c`. -/
theorem green_QseqStar_projD (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ ↦ True) logM V A c ∈ G.lie) (μ : LBond S → Mat) :
    GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM V (WalkFamilies.projD hG S μ)) =
      GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM V μ) := by
  obtain ⟨η, hη⟩ : ∃ η : LBond S → Mat, η = μ - WalkFamilies.projD hG S μ := ⟨_, rfl⟩
  have h₀ : piF1 hG (S.ef ⁻¹' ΩD) (QseqStar S (fun _ ↦ True) logM V η) = 0 := by
    refine (pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S) (a0_pos S)).1 _ fun E ↦ ?_
    have hE : ∀ i x, piF1 hG (S.ef ⁻¹' ΩD) E i x ∈ G.lieC := QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) E
    have h₁ : pairForm1 (aC S) (piF1 hG (S.ef ⁻¹' ΩD) (QseqStar S (fun _ ↦ True) logM V η)) E = pairLB S N η (Qseq S (fun _ ↦ True) logM V (piF1 hG (S.ef ⁻¹' ΩD) E)) := by
      rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' ΩD)]
      exact QseqStar_spec (S := S) (fun _ ↦ True) logM V η (piF1 hG (S.ef ⁻¹' ΩD) E)
    refine h₁.trans ?_
    simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hZ := mem_lieC_of_mem_lie hG (Qseq S (fun _ ↦ True) logM V) hQ hE c
    have h₂ := proj_orth hG (μ c) (GaugeGroup.conjTranspose_mem_lieC hZ)
    rw [Matrix.conjTranspose_conjTranspose] at h₂
    have h₃ : ntr (η c * Qseq S (fun _ ↦ True) logM V (piF1 hG (S.ef ⁻¹' ΩD) E) c) = 0 := by
      rw [ntr, Matrix.trace_mul_comm, hη]
      exact h₂
    rw [h₃, mul_zero]
  have h₁ : GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM V η) = 0 := by
    have h := cinv_P (T := DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)) (piF1_idem hG (S.ef ⁻¹' ΩD)) (QseqStar S (fun _ ↦ True) logM V η)
    rw [h₀, map_zero] at h
    exact h.symm
  rw [hη, map_sub, map_sub] at h₁
  exact (sub_eq_zero.1 h₁).symm

variable (hV : LatticeKappa.IsGField G V) (hVc : ∀ i x, V i x ∈ G.complexified)
  (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, (Wf S V y x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
  (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V A c ∈ G.lie) (hUnits : RetainedPropagatorInvertible hG ΩD V)

include hV hW hQ hUnits

/-- The Green operator `G` of `Δ_𝖺` is real at a gauge field. -/
theorem green_mem_realForms : ∀ A ∈ retainedRealForms hG ΩD, GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A ∈ retainedRealForms hG ΩD :=
  cinv_mem_realForms hG ΩD V _ (retainedFluctuation_uncorrected_precision_real hG ΩD V hV hW hUnits hQ)

/-- **`H₀` maps the data with values in `𝔤` to forms with values in `𝔤`** at a gauge field with real averages. -/
theorem dirichletH0_mem_realForms {ν : LBond S → Mat} (hν : ∀ c, ν c ∈ G.lie) : dirichletH0 hG ΩD V ν ∈ retainedRealForms hG ΩD :=
  layerLift_mem_realForms hG ΩD V _ (fun A hA ↦ hQ A hA.2) (green_mem_realForms hG ΩD V hV hW hQ hUnits) (cinv_P (piF1_idem hG (S.ef ⁻¹' ΩD))) hν

variable (hJ : ∀ i x, (J i x).conjTranspose = J i x)

include hJ

/-- **`H` maps the data with values in `𝔤` to forms with values in `𝔤`** at a gauge field with real averages and a hermitian current. -/
theorem dirichletHpi_mem_realForms {ν : LBond S → Mat} (hν : ∀ c, ν c ∈ G.lie) : dirichletHpi hG ΩD V J ν ∈ retainedRealForms hG ΩD :=
  layerLift_mem_realForms hG ΩD V (dirichletGpi S hG (retainedFunctionalData ΩD V J)) (fun A hA ↦ hQ A hA.2)
    (cinv_mem_realForms hG ΩD V _ (retainedFluctuation_first_precision_real hG ΩD V J hV hW hUnits hQ hJ)) (cinv_P (piF1_idem hG (S.ef ⁻¹' ΩD))) hν

variable (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c) 0)
  (hC₂ : ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) → ∀ c, C2 S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V A B c ∈ G.lie)

include h₂ hC₂

/-- The second variation `Δ^{(2)}` of the constraints maps the real supported forms to such forms. -/
theorem dirichletDelta2_mem_realForms {A : Forms} (hA : A ∈ retainedRealForms hG ΩD) : piF1 hG (S.ef ⁻¹' ΩD) (dirichletDelta2 hG ΩD V J A) ∈ retainedRealForms hG ΩD := by
  refine ⟨piF1_idem hG _ _, lie_of_pair_real S hG (QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) (dirichletDelta2 hG ΩD V J A)) fun E hE ↦ ?_⟩
  have hE' := (piF1_mem_realForms hG ΩD hE).2
  have hd := (dirichletHpi_mem_realForms hG ΩD V J hV hW hQ hUnits hJ (hC₂ (piF1 hG (S.ef ⁻¹' ΩD) E) A hE' hA.2)).2
  have hRe := retained_pair_hermitian_im (dirichletHpi hG ΩD V J (C2 S (fun _ ↦ True) logM V (piF1 hG (S.ef ⁻¹' ΩD) E) A)) J (fun i x ↦ (hd i x).1) hJ
  rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' ΩD), pairForm1_symm (aC S) (dirichletDelta2 hG ΩD V J A) (piF1 hG (S.ef ⁻¹' ΩD) E), dirichletDelta2_minimiser_pair hG ΩD V J h₂, Complex.mul_im, hRe]
  norm_num

/-- The Green operator of `Δ_𝖺 - Δ^{(2)}` is real. -/
theorem dirichletGc_mem_realForms : ∀ A ∈ retainedRealForms hG ΩD, dirichletGc hG ΩD V J A ∈ retainedRealForms hG ΩD := by
  refine cinv_mem_realForms hG ΩD V _ fun A hA ↦ ?_
  have h₁ := retainedFluctuation_uncorrected_precision_real hG ΩD V hV hW hUnits hQ A hA
  have h₃ := dirichletDelta2_mem_realForms hG ΩD V J hV hW hQ hUnits hJ h₂ hC₂ (A := piF1 hG (S.ef ⁻¹' ΩD) A) (by rw [hA.1]; exact hA)
  rw [dirichletGcOperator, LinearMap.sub_apply, map_sub]
  exact (retainedRealForms hG ΩD).sub_mem h₁ h₃

/-- **`G̃` maps the forms with values in `𝔤` to such forms** at a gauge field with real averages and a hermitian current. -/
theorem secondProjectedGreen_mem_realForms {A : Forms} (hA : ∀ i x, A i x ∈ G.lie) : retainedSecondProjectedGreen hG ΩD V J A ∈ retainedRealForms hG ΩD := by
  have hF := dirichletGc_mem_realForms hG ΩD V J hV hW hQ hUnits hJ h₂ hC₂
  have hFP : ∀ A, dirichletGc hG ΩD V J (piF1 hG (S.ef ⁻¹' ΩD) A) = dirichletGc hG ΩD V J A := cinv_P (piF1_idem hG (S.ef ⁻¹' ΩD))
  have h₁ : dirichletGc hG ΩD V J A ∈ retainedRealForms hG ΩD := hFP A ▸ hF _ (piF1_mem_realForms hG ΩD hA)
  exact (retainedRealForms hG ΩD).sub_mem h₁ (layerLift_mem_realForms hG ΩD V (dirichletGc hG ΩD V J) (fun A hA ↦ hQ A hA.2) hF hFP (hQ _ h₁.2))

end Operators

end WalkLocal

namespace WalkFamilies

/-- **The regular gauge fields of the walks** (Core, `thm:walks` with `𝐀 = 0`): a gauge field which is regular on the wide class near the Dirichlet domain, with a constant `α₀` with `L^{m_M} α₀ ≤ a`. -/
def IsWalkGaugeField (G : GaugeGroup N) (T : SeqDom) (ΩD : Set (Tor (ellT T.L T.mT))) (a : ℝ) (U : Config N (SequenceAverages.N0 T)) : Prop :=
  LatticeKappa.IsGField G U ∧ ∃ α₀ : ℝ, 0 ≤ α₀ ∧ T.toDomSeq.RegWide G T.mM U α₀ (dirichletRegularSites T ΩD) ∧ (T.L : ℝ) ^ T.mM * α₀ ≤ a

variable {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {a a' : ℝ}

omit [NeZero N] in
theorem IsWalkGaugeField.mono (hU : IsWalkGaugeField G S ΩD a U) (h : a ≤ a') : IsWalkGaugeField G S ΩD a' U :=
  ⟨hU.1, hU.2.imp fun _ h' ↦ ⟨h'.1, h'.2.1, h'.2.2.trans h⟩⟩

omit [NeZero N] in
/-- A regular gauge field of the walks is a configuration of `thm:walks`. -/
theorem IsWalkGaugeField.walkConfig [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hU : IsWalkGaugeField G S ΩD a U) : WalkConfig G S ΩD a U := by
  obtain ⟨hUG, α₀, hα, hreg, ha⟩ := hU
  refine ⟨U, α₀, 0, 0, hα, hUG, hreg, fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem, le_rfl, regCovFieldOn_zero (S := S) _ U, fun μ x _ ↦ ?_, ?_, fun μ x ↦ G.carrier_le_complexified (hUG μ x)⟩
  · simp [expU]
  · rw [add_zero]
    exact ha

/-- **The operators of the three families are real at a pair** (Core, `prop:parameter-field`(i), `thm:landau-operators`(iv)): `H`, `H₀`, and `G Q^*` map the data with values in `𝔤`, and `G̃` the forms with values in `𝔤`, to forms with values in `𝔤`; and `G Q^*` reads the projection of the data onto `𝔤^c` only. -/
structure AreOperatorsReal (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) : Prop where
  Hpi : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) → ∀ i x, dirichletHpi hG ΩD V J ν i x ∈ G.lie
  H0 : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) → ∀ i x, dirichletH0 hG ΩD V ν i x ∈ G.lie
  lift : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) → ∀ i x, GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM V ν) i x ∈ G.lie
  lift_projD : ∀ ν : LBond S → Mat, GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM V (projD hG S ν)) =
    GsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM V ν)
  second : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ i x, retainedSecondProjectedGreen hG ΩD V J A i x ∈ G.lie

/-- **The operators of the walks are real at the regular gauge fields** (Core, `prop:parameter-field`(i), `thm:landau-operators`(iv)): there are a cutoff for the block size and a number `a`, depending on `L` and `G` only, such that at every gauge field of the walks with the constant `a` and every hermitian current the operators of the three families are real. -/
theorem exists_operatorsReal [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) :
    ∃ (m₀ : ℕ) (a : ℝ), 0 < a ∧ ∀ S : SeqDom, S.L = R₀.L → m₀ ≤ S.mM → 2 ≤ S.mT → 21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {ΩD : Set (Tor (ellT S.L S.mT))}, GridDirichlet S hM hR ΩD → S.IsWide ΩD →
      ∀ U : Config N (SequenceAverages.N0 S), IsWalkGaugeField G S ΩD a U → ∀ J : Form1 N (SequenceAverages.N0 S), (∀ i x, (J i x).conjTranspose = J i x) →
        AreOperatorsReal hG ΩD U J := by
  have hL : 3 ≤ R₀.L := R₀.three_le_L
  obtain ⟨aG, haG, hGeo⟩ := retained_landau_moved_real_geometry G G.isClosed_mats hG R₀.L hL
  obtain ⟨aQ, haQ, hGood⟩ := BlockFormDirichlet.LayerBump.Qseq_analyticAt_and_good_of_wide_regular G G.isClosed_mats R₀.L hL
  obtain ⟨mW, aW, r, B₀, haW, -, -, -, -, -, hP⟩ := physical_propagator_bounds_of_wide_regular R₀ G G.isClosed_mats hG G.isConnected_carrier (B_base := 0) le_rfl one_pos one_pos
  obtain ⟨Bβ, -, hP⟩ := hP 0 le_rfl one_pos
  obtain ⟨B₁, B₂, -, -, hP⟩ := hP 1 one_pos le_rfl
  refine ⟨mW, min aG (min aQ aW), lt_min haG (lt_min haQ haW), fun S hSL hm hmT hR21 h10 hM hR ΩD hD hWD U hU J hJ ↦ ?_⟩
  obtain ⟨hUG, α₀, hα, hreg, ha⟩ := hU
  have hWide : WideDom S (S.ef ⁻¹' ΩD) := retainedFluctuation_wideDom_of_isWide hWD
  have hn := nn_ge_of S S.three_le_L hmT
  have h₀ := regCovFieldOn_zero (S := S) (nearD S (S.ef ⁻¹' ΩD)) U
  have hV : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S))) = U := by
    funext μ x
    simp [AverageHolo.moveC, truncD, expU]
  have haG' : (S.L : ℝ) ^ S.mM * α₀ + 0 ≤ aG := by rw [add_zero]; exact ha.trans (min_le_left _ _)
  have haQ' : (S.L : ℝ) ^ S.mM * α₀ + 0 ≤ aQ := by rw [add_zero]; exact ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haW' : (S.L : ℝ) ^ S.mM * α₀ + 0 ≤ aW := by rw [add_zero]; exact ha.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgeo := hGeo S hSL hR21 hn hWide U α₀ hα hUG hreg 0 0 le_rfl h₀ haG'
  have hgood := (hGood S hSL hR21 hn hWide U α₀ hα hUG hreg 0 0 le_rfl h₀ haQ').1
  have hUnits := (hP S hSL hm hR21 h10 hM hR hD hWide U α₀ hα hUG hreg 0 (fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem) 0 le_rfl h₀ haW').1
  beta_reduce at hgood
  rw [hV] at hgeo hgood hUnits
  obtain ⟨hWR, hQR, hC⟩ := hgeo hUG
  have hW := fun y (hy : y ∈ detB S.toDomSeq) x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) ↦ G.unitary _ (hWR y hy x)
  have hF := green_mem_realForms hG ΩD U hUG hW hQR hUnits
  exact {
    Hpi := fun ν hν ↦ (dirichletHpi_mem_realForms hG ΩD U J hUG hW hQR hUnits hJ hν).2
    H0 := fun ν hν ↦ (dirichletH0_mem_realForms hG ΩD U hUG hW hQR hUnits hν).2
    lift := fun ν hν ↦ by
      have h := hF _ (piF1_QseqStar_mem_retainedRealForms hG ΩD U (fun A hA ↦ hQR A hA.2) ν hν)
      rw [show GsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (piF1 hG (S.ef ⁻¹' ΩD) (QseqStar S (fun _ ↦ True) logM U ν)) =
        GsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM U ν) from cinv_P (piF1_idem hG (S.ef ⁻¹' ΩD)) _] at h
      exact h.2
    lift_projD := green_QseqStar_projD hG ΩD U hQR
    second := fun A hA ↦ (secondProjectedGreen_mem_realForms hG ΩD U J hUG hW hQR hUnits hJ (fun c ↦ (hC c (hgood c)).1) (fun A B hA hB c ↦ (hC c (hgood c)).2 A B hA hB) hA).2 }

end WalkFamilies

end CoreLean

end
