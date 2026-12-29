module

public import CoreLean.RetainedLandauOperatorsPolarised
public import CoreLean.WilsonLoop.Core.DirichletTorus
public import CoreLean.WilsonLoop.Core.FullSeqOperators
public import CoreLean.WilsonLoop.Core.PairConcreteCongr
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.RestrictScalars

/-!
# The correction `Δ'_π` at the current of the configuration, on the `𝔤`-valued forms

Core `def:landau-operators`(i) defines `Δ'_π(U, J)` by the form `⟨X(A), J⟩` of the gauge defect
`X(A)` (`eq:gauge-defect`) with the parameter `λ_A = G'RD^*A`, and `𝒫A = A - Dλ_A`.  At the current
`J = J(U)` of the configuration, Core `thm:landau-operators`(iv) gives
`Δ(U) - Δ'_π = 𝒫^T Δ(U) 𝒫`.  Upstream proves it for the averages with the holomorphic logarithm
(`WalkLocal.retained_landau_Pcal_hessian_current`).  Here it is transferred to a pair whose averages
agree with those on the cones of the layers, and to the real compressions to the `𝔤`-valued forms:

`(Δ'_π)_ℝ = a₀⁻² (𝐇 - 𝒫_ℝᵀ 𝐇 𝒫_ℝ)`, `𝒫_ℝ = 1 - a₀⁻² D G'_ℝ R_ℝ Dᵀ`,

with `𝐇`, `D` at the spacing `1`.  So `Δ'_π` at the varying current is formed from the Hessian and
the operators of Core `def:operators`, and the current does not occur in the formula.

## Main statements

* `PairConcrete.Data.AgreesWithHolomorphic.pairForm1_deltaPi`: `Δ'_π = Δ(U) - 𝒫^T Δ(U) 𝒫` at
  `J = J(U)`, as forms on the `𝔤^c`-valued `1`-forms.
* `SequenceOperators.compressL2_Rs_comp_Ds1L`, `SequenceOperators.compressL2_Gp_comp_Rs_comp_Ds1L`:
  the real compressions of `RD^*` and of the gauge parameter `G'RD^*`.
* `PairConcrete.compressForm1L2_Pcal`: the real compression of `𝒫`.
* `PairConcrete.Data.AgreesWithHolomorphic.compressForm1L2_deltaPi`: **the real compression of
  `Δ'_π`** at `J = J(U)`.

## References

* Core `def:operators`(ii), (iii), `def:landau-operators`(i), `eq:gauge-defect`,
  `thm:landau-operators`(iv).
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceOperators ConcretePairing PairConcrete GaugeGroup
  GaugeGroup.LieSpace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-! ### The complex identity -/

/-- **`Δ'_π = Δ(U) - 𝒫^T Δ(U) 𝒫` at the current of the configuration** (Core
`thm:landau-operators`(iv)), as forms on the `𝔤^c`-valued `1`-forms, for a pair on the torus with
`𝖺 = 1` whose averages agree with the holomorphic ones on the cones of the layers; from upstream's
`WalkLocal.retained_landau_Pcal_hessian_current`. -/
theorem PairConcrete.Data.AgreesWithHolomorphic.pairForm1_deltaPi {d : Data S N}
    (ha : d.AgreesWithHolomorphic) (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hJ : d.J = current (aC S) hG d.U) (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    {A E : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hE : ∀ μ x, E μ x ∈ G.lieC) :
    pairForm1 (aC S) A (DeltaPi S hG d E) =
      pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) d.U E) -
        pairForm1 (aC S) (Pcal S hG d A)
          (hessLin (aC S) hG (aC_ne S) d.U (Pcal S hG d E)) := by
  have hd : d.withAverages (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) =
      ⟨fun _ ↦ True, fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ), d.U, current (aC S) hG d.U, 1,
        S.ef ⁻¹' Set.univ⟩ := by
    rw [Data.withAverages, hJ, haa, hΩ, Set.preimage_univ]
  have hΩ' : (d.withAverages (fun _ ↦ True)
      (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))).ΩD = Set.univ := hΩ
  have h := WalkLocal.retained_landau_Pcal_hessian_current hG Set.univ d.U hU A E hA hE
  dsimp only at h
  rw [← hd, dirichletDeltaPi_torus S hG _ hΩ', WalkLocal.dirichletPcal_torus hG _ hΩ',
    DeltaPi_withAverages hG ha, Pcal_withAverages hG ha, LinearMap.sub_apply, map_sub] at h
  linear_combination -h

/-! ### The gauge parameter on the `𝔤`-valued forms -/

namespace SequenceOperators

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  {U : Config N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- **`R(U)D^*_U = a₀⁻¹ R(U)Dᵀ`** of the real compressions (Core `def:operators`(iii),
`def:differences`), the `1`-forms read through the currying: `D^*_U` preserves `𝔤`
(`preservesLie_Ds1L`), and at the spacing `a₀` it is `a₀⁻¹ Dᵀ`
(`covariantDivergence_ofReal_eq_inv_smul`). -/
theorem compressL2_Rs_comp_Ds1L (hV : LatticeKappa.IsGField G U) (aa : ℝ) :
    compressL2 hG ((Rs S hG inN log U aa Set.univ ∘ₗ Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) =
      (a0 S)⁻¹ • (compressL2 hG ((Rs S hG inN log U aa Set.univ).restrictScalars ℝ) ∘ₗ
        (covariantDerivative hG 1 U).adjoint) := by
  have hDs : compressL2 hG ((Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ
      (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) =
      covariantDivergence hG U ((a0 S : ℝ) : ℂ) := rfl
  rw [compressL2_restrictScalars_comp hG _ (preservesLie_Ds1L hG hV (a0 S)), hDs,
    covariantDivergence_ofReal_eq_inv_smul, LinearMap.comp_smul]

/-- **The gauge parameter `G'RD^*` of the Landau gauge is `a₀⁻¹ G' R Dᵀ`** of the real compressions
(Core `def:operators`(ii), (iii), `def:landau-operators`(i)), the `1`-forms read through the
currying.  On a full sequence `G'` and `R` are the abstract operators
(`Lattices.SeqDom.IsFull.compressL2_Gp_eq`, `Lattices.SeqDom.IsFull.compressL2_Rs_eq`). -/
theorem compressL2_Gp_comp_Rs_comp_Ds1L (hV : LatticeKappa.IsGField G U)
    (hU : HasTransportsIn G S inN log U) (aa : ℝ) :
    compressL2 hG ((Gp S hG inN log U aa Set.univ ∘ₗ Rs S hG inN log U aa Set.univ ∘ₗ
        Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ
          (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) =
      (a0 S)⁻¹ • (compressL2 hG ((Gp S hG inN log U aa Set.univ).restrictScalars ℝ) ∘ₗ
        compressL2 hG ((Rs S hG inN log U aa Set.univ).restrictScalars ℝ) ∘ₗ
          (covariantDerivative hG 1 U).adjoint) := by
  have hR : PreservesLie G (Rs S hG inN log U aa Set.univ ∘ₗ
      Ds1L ((a0 S : ℝ) : ℂ) U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap) :=
    (preservesLie_Rs hG hV hU aa).comp (preservesLie_Ds1L hG hV (a0 S))
  rw [compressL2_restrictScalars_comp hG _ hR, compressL2_Rs_comp_Ds1L hG hV, LinearMap.comp_smul]

end SequenceOperators

/-! ### The map `𝒫` and the correction `Δ'_π` on the `𝔤`-valued forms -/

section Real

variable {d : Data S N} (hΩ : d.ΩD = Set.univ) (hV : LatticeKappa.IsGField G d.U)
  (hT : HasTransportsIn G S d.inN d.log d.U)

include hΩ hV hT

/-- The gauge parameter `λ_A` of a `𝔤`-valued `A` is `𝔤`-valued (Core `def:landau-operators`). -/
theorem PairConcrete.lamL_valForm1L2_mem (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))
    (x : Site (SequenceAverages.N0 S)) : lamL S hG d (valForm1L2 hG _ f) x ∈ G.lie := by
  rw [lamL, hΩ]
  exact preservesLie_iff.1 ((preservesLie_Gp hG hV hT d.aa).comp
    ((preservesLie_Rs hG hV hT d.aa).comp (preservesLie_Ds1L hG hV (a0 S)))) _
      (valL2_apply_mem f) x

/-- **`𝒫A = A - Dλ_A` is `𝔤`-valued** for a `𝔤`-valued `A` (Core `def:landau-operators`). -/
theorem PairConcrete.Pcal_valForm1L2_mem
    (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : Pcal S hG d (valForm1L2 hG _ f) μ x ∈ G.lie :=
  hG.sub_mem (valForm1L2_apply_mem f μ x)
    (MultiscaleAverages.D0L_mem_lie hG hV (a0 S) (lamL_valForm1L2_mem hG hΩ hV hT f) μ x)

/-- **The real compression of `𝒫 = 1 - DG'RD^*` is `1 - a₀⁻² D G' R Dᵀ`** (Core
`def:landau-operators`), with the real compressions of `G'` and `R` and `D` at the spacing `1`. -/
theorem PairConcrete.compressForm1L2_Pcal :
    compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ) =
      LinearMap.id - (a0 S ^ 2)⁻¹ • (covariantDerivative hG 1 d.U ∘ₗ
        compressL2 hG ((Gp S hG d.inN d.log d.U d.aa Set.univ).restrictScalars ℝ) ∘ₗ
        compressL2 hG ((Rs S hG d.inN d.log d.U d.aa Set.univ).restrictScalars ℝ) ∘ₗ
          (covariantDerivative hG 1 d.U).adjoint) := by
  have hl := compressL2_Gp_comp_Rs_comp_Ds1L hG hV hT d.aa
  have hlam : lamL S hG d = Gp S hG d.inN d.log d.U d.aa Set.univ ∘ₗ
      Rs S hG d.inN d.log d.U d.aa Set.univ ∘ₗ Ds1L (aC S) d.U := by rw [lamL, hΩ]
  have hD : compressForm1L2 hG ((D0L (aC S) d.U ∘ₗ lamL S hG d).restrictScalars ℝ) =
      covariantDerivative hG ((a0 S : ℝ) : ℂ) d.U ∘ₗ compressL2 hG ((lamL S hG d ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) :=
    LinearMap.ext fun f ↦ by
      have hv : valL2 hG _ (projL2 hG _ (lamL S hG d (valForm1L2 hG _ f))) =
          lamL S hG d (valForm1L2 hG _ f) :=
        valL2_projL2_of_mem (lamL_valForm1L2_mem hG hΩ hV hT f)
      exact congrArg (fun l ↦ projForm1L2 hG _ (D0L (aC S) d.U l)) hv.symm
  rw [Pcal, LinearMap.restrictScalars_sub, compressForm1L2_sub, hD, hlam]
  refine (congrArg₂ (fun T T' ↦ T - _ ∘ₗ T') compressForm1L2_id hl).trans ?_
  rw [covariantDerivative_ofReal_eq_inv_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← mul_inv, ← sq]

/-- **The real compression of `Δ'_π` at the current of the configuration is
`a₀⁻² (𝐇 - 𝒫ᵀ 𝐇 𝒫)`** (Core `def:landau-operators`(i), `thm:landau-operators`(iv)), with the real
compression of `𝒫` (`PairConcrete.compressForm1L2_Pcal`) and `𝐇` at the spacing `1`. -/
theorem PairConcrete.Data.AgreesWithHolomorphic.compressForm1L2_deltaPi
    (ha : d.AgreesWithHolomorphic) (haa : d.aa = 1) (hJ : d.J = current (aC S) hG d.U)
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) :
    compressForm1L2 hG ((DeltaPi S hG d).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • (levelHessian hG d.U -
        (compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ)).adjoint ∘ₗ levelHessian hG d.U ∘ₗ
          compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ)) := by
  set P := compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ)
  have hP f : Pcal S hG d (valForm1L2 hG _ f) = valForm1L2 hG _ (P f) :=
    (valForm1L2_compressForm1L2_of_mapsTo (T := (Pcal S hG d).restrictScalars ℝ)
      (Pcal_valForm1L2_mem hG hΩ hV hT) f).symm
  have hv (f : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) μ x :
      valForm1L2 hG _ f μ x ∈ G.lieC := G.lie_subset_lieC (valForm1L2_apply_mem f μ x)
  have hH (f g : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
      pairForm1 (aC S) (valForm1L2 hG _ f) (hessLin (aC S) hG (aC_ne S) d.U (valForm1L2 hG _ g)) =
        (aC S) ^ 2 * (⟪f, levelHessian hG d.U g⟫ : ℂ) :=
    (pairForm1_apply _ _ _).trans (pair1_valForm1L2_hessLin hG hV (a0 S) (aC_ne S) f g)
  refine LinearMap.ext fun f ↦ ?_
  have hπ : piF1 hG Set.univ (DeltaPi S hG d (valForm1L2 hG _ f)) =
      (((a0 S ^ 2)⁻¹ : ℝ) : ℂ) • valForm1L2 hG _
        ((levelHessian hG d.U - P.adjoint ∘ₗ levelHessian hG d.U ∘ₗ P) f) :=
    piF1_univ_eq_smul_valForm1L2 hG (a0_pos S) fun B ↦ by
      rw [ha.pairForm1_deltaPi hG haa hΩ hJ hU (hv B) (hv f), hP, hP, hH, hH, LinearMap.sub_apply,
        inner_sub_right, LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.comp_apply]
      have := aC_ne S
      push_cast
      field_simp
  have hc : compressForm1L2 hG ((DeltaPi S hG d).restrictScalars ℝ) f =
      projForm1L2 hG _ (piF1 hG Set.univ (DeltaPi S hG d (valForm1L2 hG _ f))) :=
    (projForm1L2_piF1_univ hG _).symm
  rw [hc, hπ, Complex.coe_smul, map_smul, projForm1L2_valForm1L2, LinearMap.smul_apply]

end Real

end CoreLean
