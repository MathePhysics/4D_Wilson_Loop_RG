module

public import CoreLean.WilsonLoop.Core.CurrentOperatorsBridge
public import CoreLean.WilsonLoop.Core.FullSeqBlockOperatorOf
public import CoreLean.WilsonLoop.Core.FullSeqOperators

/-!
# The operator to invert in a step, at any configuration, on the `𝔤`-valued forms

For the current `J = J(U)` of the pair and any gauge parameter `φ` with values in `𝔤^c`, on the
`𝔤^c`-valued forms

`G₁(U, j)⁻¹ = Δ_𝖺(U) + K_φ(U, j - J) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)`

(Supplement `S-eq:g-one-inverse`, `S-eq:hessian-difference`): the part `h_φ` of the Hessian differs
from the whole one by `K_φ(U, J)`.  With the real forms of the four operators this gives that of
`G₁(U, j)⁻¹` at any configuration with values in `G`; at `U = 1` the current `J` vanishes.

## Main statements

* `PairConcrete.Data.piF1_stepG1InvWith`: the formula.
* `Lattices.SeqDom.IsFull.piF1_dA_valForm1L2`: `Δ_𝖺(U)` on the `𝔤`-valued forms of a full sequence.
* `PairConcrete.Data.piF1_stepG1InvWith_valForm1L2`,
  `PairConcrete.Data.piF1_stepG1InvWith_valForm1L2_of_gaugeParameter`: `G₁(U, j)⁻¹` on the
  `𝔤`-valued forms, the latter as the operator `WilsonLoop.stepOperatorOf`.
* `PairConcrete.Data.stepG1With_valForm1L2`: `G₁(U, j)` there.

## References

* Supplement `S-prop:current-terms`(b), `S-eq:g-one-inverse`, `S-eq:hessian-difference`; Core
  `def:operators`(iv), `def:landau-operators`(iv).
-/

@[expose] public section

open scoped Ring RealInnerProductSpace

noncomputable section

namespace CoreLean

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages
  PairConcrete SequenceIndex SequenceAverages SequenceOperators WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **`G₁(U, j)⁻¹ = Δ_𝖺 + K_φ(U, j - J) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)` on the compressed forms**
(Supplement `S-eq:g-one-inverse`), for the current `J = J(U)` of the pair, a configuration in `G^c`
and a gauge parameter `φ` with values in `𝔤^c`. -/
theorem PairConcrete.Data.piF1_stepG1InvWith {hG : G.LieInput} {S : SeqDom} {d : Data S N}
    {φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) (hφ : ∀ A x, φ A x ∈ G.lieC)
    (hJ : d.J = current (aC S) hG d.U) (j : Form1 N (SequenceAverages.N0 S))
    {A : Form1 N (SequenceAverages.N0 S)} (hA : piF1 hG d.ΩD A = A) :
    piF1 hG d.ΩD (d.stepG1InvWith hG φ j A) = piF1 hG d.ΩD (DA S hG d A) +
      piF1 hG d.ΩD (d.hessianDifferenceWith φ (j - d.J) A) -
      piF1 hG d.ΩD (d.deltaPiAt hG j A) - piF1 hG d.ΩD (d.delta2piAt hG j A) := by
  have h := LinearMap.congr_fun (Data.ckern_stepG1InvWith_current (φ := φ) hU hφ hJ) A
  rw [ckern_apply, ckern_apply, hA, ← Data.deltaPiAt_current, ← Data.delta2piAt_current] at h
  have h' := add_right_cancel h
  simp only [Data.stepG1InvWith, Data.stepDefectWith, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub] at h' ⊢
  linear_combination (norm := module) h'

/-- **`Δ_𝖺(U)` on the `𝔤`-valued `1`-forms** (Core `def:operators`(iv)) of a full sequence, at a
configuration with values in `G` whose averages preserve `𝔤`: its projection to `𝔤^c` is its real
compression. -/
theorem Lattices.SeqDom.IsFull.piF1_dA_valForm1L2 (hG : G.LieInput) {S : SeqDom} {p : ℕ}
    (h : S.IsFull p) {d : Data S N} (hΩ : d.ΩD = Set.univ) (hV : LatticeKappa.IsGField G d.U)
    (hT : HasTransportsIn G S d.inN d.log d.U)
    (hQ : PreservesLie G (Qseq S d.inN d.log d.U ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap))
    (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piF1 hG d.ΩD (DA S hG d (valForm1L2 hG _ A)) =
      valForm1L2 hG _ (compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
        (DeltaA S hG d.inN d.log d.U d.aa Set.univ (aC_ne S))).restrictScalars ℝ) A) := by
  -- it is enough that the projection is the value of some real form
  suffices H : ∃ X, piF1 hG Set.univ (DA S hG d (valForm1L2 hG _ A)) = valForm1L2 hG _ X by
    obtain ⟨X, hX⟩ := H
    have hX' : X = projForm1L2 hG _ (DA S hG d (valForm1L2 hG _ A)) := by
      rw [← projForm1L2_piF1_univ, hX, projForm1L2_valForm1L2]
    rw [hΩ, hX, hX', DA, hΩ]
    rfl
  have h₁ : piF1 hG Set.univ (hessLin (aC S) hG (aC_ne S) d.U (valForm1L2 hG _ A)) =
      valForm1L2 hG _ ((a0 S ^ 2)⁻¹ • levelHessian hG d.U A) := by
    refine (piF1_univ_eq_smul_valForm1L2 hG (a0_pos S) (c := (((a0 S ^ 2)⁻¹ : ℝ) : ℂ))
      (f := levelHessian hG d.U A) fun B ↦ ?_).trans ?_
    · refine (pairForm1_apply _ _ _).trans
        ((pair1_valForm1L2_hessLin hG hV (a0 S) (aC_ne S) B A).trans ?_)
      have := aC_ne S
      push_cast
      field_simp
    · rw [Complex.coe_smul, map_smul]
  obtain ⟨X₂, h₂⟩ : ∃ X₂, D0L (aC S) d.U (Rs S hG d.inN d.log d.U d.aa Set.univ
      (Ds1L (aC S) d.U (valForm1L2 hG _ A))) = valForm1L2 hG _ X₂ :=
    ⟨_, (valForm1L2_projForm1L2_of_mem fun μ x ↦ MultiscaleAverages.D0L_mem_lie hG hV (a0 S)
      (preservesLie_iff.1 ((preservesLie_Rs hG hV hT d.aa).comp (preservesLie_Ds1L hG hV (a0 S))) _
        (valL2_apply_mem A)) μ x).symm⟩
  have hw : (fun c : LBond S ↦ (d.aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      fun _ ↦ ((d.aa / sp S.L S.k p ^ 2 : ℝ) : ℂ) := by
    funext c
    rw [h.ac_eq c]
    push_cast
    rfl
  have h₃ : constraintOp S d.inN d.log d.U (d.aa : ℂ) (valForm1L2 hG _ A) =
      QseqStar S d.inN d.log d.U (valL2 hG _
        ((d.aa / sp S.L S.k p ^ 2) • layerAverageL2 S hG d.inN d.log d.U A)) := by
    rw [constraintOp, hw, LinearMap.comp_apply, LinearMap.comp_apply, Data.qseq_valForm1L2 hG hQ,
      map_smul, ← Complex.coe_smul]
    rfl
  refine ⟨(a0 S ^ 2)⁻¹ • levelHessian hG d.U A + X₂ + ((S.L : ℝ) ^ p) ^ 4 •
    (layerAverageL2 S hG d.inN d.log d.U).adjoint
      ((d.aa / sp S.L S.k p ^ 2) • layerAverageL2 S hG d.inN d.log d.U A), ?_⟩
  rw [DA, DeltaA, hΩ, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, h₁,
    LinearMap.comp_apply, LinearMap.comp_apply, h₂, piF1_univ_valForm1L2, h₃,
    h.piF1_qseqStar_valL2 hG hQ, ← map_add, ← map_add]

/-- **The operator `T_𝖺 + a (K_Φ(V, j - J) - K_Λ(V, j)) - T₃`** on the `𝔤`-valued `1`-forms: the
operator `G₁(V, j)⁻¹` of a step (Supplement `S-eq:g-one-inverse`, `S-eq:hessian-difference`) in a
free current `j`, with the operators `K` of the Hessian difference at the gauge parameters `Φ` and
`Λ`, the operator `T_𝖺` for `Δ_𝖺(V)`, `T₃` for `Δ^{(2)}_π(V, j)`, the current `J` of `V` and the
spacing `a`. -/
def WilsonLoop.stepOperatorOf (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℝ) (V : Config N n)
    (Φ Λ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n))
    (J : LieSpace.L2 hG (Fin 4 × Site n))
    (Ta T₃ : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)))
    (j : LieSpace.L2 hG (Fin 4 × Site n)) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  Ta + a • (hessianDifferenceOperator (covariantDerivative hG 1 V) Φ (hessianDefect hG V (j - J)) -
    hessianDifferenceOperator (covariantDerivative hG 1 V) Λ (hessianDefect hG V j)) - T₃

namespace PairConcrete.Data

variable {S : SeqDom} {d : Data S N} (hG : G.LieInput)
  {φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  {Φ Λ : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
    LieSpace.L2 hG (Site (SequenceAverages.N0 S))}
  {J : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))}

/-- **`G₁(U, j)⁻¹` of a step on the `𝔤`-valued forms** (Supplement `S-eq:g-one-inverse`), from the
real forms `T_𝖺` of `Δ_𝖺(U)`, `a₀ T₁` of `K_φ(U, j - J)`, `a₀ T₂` of `Δ'_π(U, j)` and `T₃` of
`Δ^{(2)}_π(U, j)`: it has the real form `T_𝖺 + a₀ (T₁ - T₂) - T₃`. -/
theorem piF1_stepG1InvWith_valForm1L2 (hΩ : d.ΩD = Set.univ)
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) (hφ : ∀ A x, φ A x ∈ G.lieC)
    (hJ : d.J = current (aC S) hG d.U) {j : Form1 N (SequenceAverages.N0 S)}
    {Ta T₁ T₂ T₃ : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
    {A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))}
    (h₀ : piF1 hG d.ΩD (DA S hG d (valForm1L2 hG _ A)) = valForm1L2 hG _ (Ta A))
    (h₁ : piF1 hG d.ΩD (d.hessianDifferenceWith φ (j - d.J) (valForm1L2 hG _ A)) =
      aC S • valForm1L2 hG _ (T₁ A))
    (h₂ : piF1 hG d.ΩD (d.deltaPiAt hG j (valForm1L2 hG _ A)) = aC S • valForm1L2 hG _ (T₂ A))
    (h₃ : piF1 hG d.ΩD (d.delta2piAt hG j (valForm1L2 hG _ A)) = valForm1L2 hG _ (T₃ A)) :
    piF1 hG d.ΩD (d.stepG1InvWith hG φ j (valForm1L2 hG _ A)) =
      valForm1L2 hG _ ((Ta + a0 S • (T₁ - T₂) - T₃) A) := by
  have hA : piF1 hG d.ΩD (valForm1L2 hG _ A) = valForm1L2 hG _ A := by
    rw [hΩ]
    exact piF1_univ_valForm1L2 hG A
  rw [show aC S = (a0 S : ℂ) from rfl, Complex.coe_smul] at h₁ h₂
  rw [piF1_stepG1InvWith hU hφ hJ _ hA, h₀, h₁, h₂, h₃]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub,
    map_smul, smul_sub]
  abel

/-- `PairConcrete.Data.piF1_stepG1InvWith_valForm1L2` at a configuration `V` with values in `G`,
from the real forms `a₀ Φ` of the gauge parameter `φ` and `a₀ Λ` of `λ = G' R D^*`:
`G₁(V, j)⁻¹` has the real form `T_𝖺 + a₀ (K_Φ(V, j - J) - K_Λ(V, j)) - T₃`
(`WilsonLoop.stepOperatorOf`). -/
theorem piF1_stepG1InvWith_valForm1L2_of_gaugeParameter {V : Config N (SequenceAverages.N0 S)}
    (hV : d.U = V) (hGc : G.carrier ≤ G.complexified)
    (hΩ : d.ΩD = Set.univ) (hU : LatticeKappa.IsGField G V) (hφ : ∀ A x, φ A x ∈ G.lieC)
    (hΦ : ∀ A, φ (valForm1L2 hG _ A) = aC S • valL2 hG _ (Φ A))
    (hΛ : ∀ A, lamL S hG d (valForm1L2 hG _ A) = aC S • valL2 hG _ (Λ A))
    (hJ : d.J = current (aC S) hG d.U) (hJr : d.J = valForm1L2 hG _ J)
    {Ta T₃ : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
    (j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))
    (hTa : ∀ A, piF1 hG d.ΩD (DA S hG d (valForm1L2 hG _ A)) = valForm1L2 hG _ (Ta A))
    (hT₃ : ∀ A, piF1 hG d.ΩD (d.delta2piAt hG (valForm1L2 hG _ j) (valForm1L2 hG _ A)) =
      valForm1L2 hG _ (T₃ A))
    (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piF1 hG d.ΩD (d.stepG1InvWith hG φ (valForm1L2 hG _ j) (valForm1L2 hG _ A)) =
      valForm1L2 hG _ (stepOperatorOf hG (a0 S) V Φ Λ J Ta T₃ j A) := by
  subst hV
  exact piF1_stepG1InvWith_valForm1L2 hG hΩ (fun μ x ↦ hGc (hU μ x)) hφ hJ (hTa A)
    (by rw [hJr, ← map_sub]; exact piF1_hessianDifferenceWith_valForm1L2 hG hΩ hU hΦ _ _)
    (piF1_deltaPiAt_valForm1L2 hG hΩ hU hΛ _ _) (hT₃ A)

/-- **`G₁(U, j)` on the `𝔤`-valued forms** (Supplement `S-prop:current-terms`(b)) is the inverse of
the real form `T` of `G₁(U, j)⁻¹`, where `T` is invertible. -/
theorem stepG1With_valForm1L2 (hΩ : d.ΩD = Set.univ) {j : Form1 N (SequenceAverages.N0 S)}
    {T : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
    (h : ∀ A, piF1 hG d.ΩD (d.stepG1InvWith hG φ j (valForm1L2 hG _ A)) = valForm1L2 hG _ (T A))
    (hT : IsUnit T) (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    d.stepG1With hG φ j (valForm1L2 hG _ A) = valForm1L2 hG _ (T⁻¹ʳ A) := by
  rw [stepG1With, hΩ]
  rw [hΩ] at h
  rw [cdrazin_piF1_valForm1L2 hG h A, Module.End.drazinInverse_of_isUnit _ hT]

end PairConcrete.Data

end CoreLean
