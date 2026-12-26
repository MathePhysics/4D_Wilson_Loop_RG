module

public import CoreLean.PairDirichletG1
public import CoreLean.RetainedUnitLatticeLandau
public import CoreLean.SupportUniv
public import CoreLean.WilsonLoop.Core.RegularFieldLandauOperators
public import CoreLean.WilsonLoop.Core.RetainedSupportTrivial
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# `thm:landau-operators` at `U = 1`

The configuration `1` lies in every class `𝔘(α)`, `α ≥ 0`, and its current is `0`. So
`thm:landau-operators` holds at `(1, 0)` on every sequence with a large block size, with constants
depending on `L` and `G` only.

Upstream states the theorem as one conjunction, `WalkLocal.RetainedLandauOperatorsAt`. This file
names those of its parts which are used at the background itself, that is with `X = 0`, on any
domain, for any configuration `U` and current `J`. `LandauOperatorsConstants.HoldsAt` is the case
`J = J(U)` on the torus, and `LandauOperatorsConstants.holdsAt_one_iff` gives them at `U = 1` with
the current written `0`.

## Main statements

* `RetainedGauge.regularField_one`: `1` is a regular field of every sequence.
* `exists_holdsAt_one`: `thm:landau-operators` at `U = 1` on every sequence of the scale `L` with
  the block size `L^{m_M} ≥ M_c`.
* `ZeroCouplingSetting.exists_eventually_holdsAt_one`: the same in the regime, on every sequence
  with the scale and the block size of the setting: the torus sequences of the chain and their
  old sequences.
* `WalkLocal.RetainedLandauOperatorsAt.pairForm1_dirichletG1_symm`, `greenBounds_dirichletG1`,
  `layerKernelBounds_dirichletG1`: `G_1` is symmetric, with the bounds of a Green operator, and the
  kernel of `(Q G_1 Q^*)⁻¹` is bounded.
* `WalkLocal.RetainedLandauOperatorsAt.minimiserKernelBounds_dirichletHpi`,
  `dirichletHpi_isMinimiser`: the bounds of the kernel of `H`, and `H ν` is the only minimiser of
  the energy among the forms with the average `ν` in the Landau gauge.

## References

* Core (`BALABAN_CORE.tex`) `thm:landau-operators`, `def:landau-operators`,
  `eq:block-form-inverse`, `eq:minimiser-kernel`, `def:regular-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  BlockFormDirichlet CompressedInverse WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The parts of the theorem at the background -/

namespace WalkLocal.RetainedLandauOperatorsAt

variable {hG : G.LieInput} {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {γ δ B : ℝ}
  {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ} (h : RetainedLandauOperatorsAt hG ΩD U 0 J γ δ B Bβ Bmix)

include h

/-- **`G_1` is symmetric** for the pairing of the `1`-forms (Core `thm:landau-operators`(iv)). -/
theorem pairForm1_dirichletG1_symm (A C : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (dirichletG1 hG ΩD U J A) C = pairForm1 (aC S) A (dirichletG1 hG ΩD U J C) :=
  have h := RetainedUnit.landau_at_zero hG S ΩD U J h
  dirichletG1_symm hG h.1 J A C h.2.1

/-- **The Green bounds of `G_1`** (Core `thm:landau-operators`(iii), the bounds of
`thm:propagators`(iv) and (v)). -/
theorem greenBounds_dirichletG1 {β₀ ε : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : β₀ < 1) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) :
    RetainedLandauGreenBounds U U (dirichletG1 hG ΩD U J) δ β₀ ε B (Bβ β₀) (Bmix ε 0)
      (Bmix ε β₀) :=
  (RetainedUnit.landau_at_zero hG S ΩD U J h).2.2.2.2.1 β₀ ε hβ₀ hβ₁ hε₀ hε₁

/-- **The bounds of the kernel of `(Q G_1 Q^*)⁻¹`** (Core `thm:landau-operators`(iii),
`eq:block-form-inverse`). -/
theorem layerKernelBounds_dirichletG1 :
    RetainedLandauLayerKernelBounds hG ΩD U (dirichletG1 hG ΩD U J) δ B := by
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero] at h
  exact h.2.2.1.2.2.1

/-- **The bounds of the kernel of `H`** (Core `thm:landau-operators`(iii),
`eq:minimiser-kernel`). -/
theorem minimiserKernelBounds_dirichletHpi :
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U U (dirichletHpi hG ΩD U J) δ B Bβ := by
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero] at h
  exact h.2.2.1.2.2.2.1

/-- **`H ν` is the only minimiser of the energy `½⟨A, Δ(U)A⟩`** among the forms `A` with values in
`𝔤` on the domain, in the Landau gauge, with the average `Q A = ν` (Core
`thm:landau-operators`(iv)), at a gauge field `U` and its current: `H ν` is such a form, and every
other one has a larger energy. -/
theorem dirichletHpi_isMinimiser (hJ : J = current (aC S) hG U) (hU : LatticeKappa.IsGField G U)
    {ν : retainedLayerBonds S ΩD → Mat} (hν : ∀ c, ν c ∈ G.lie) :
    let Hν := dirichletHpi hG ΩD U J (extendLayerData S ν)
    let energy (A : Form1 N (SequenceAverages.N0 S)) :=
      (1 / 2 : ℝ) * (pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) U A)).re
    let IsAdmissible (A : Form1 N (SequenceAverages.N0 S)) :=
      piF1 hG (S.ef ⁻¹' ΩD) A = A ∧ (∀ i x, A i x ∈ G.lie) ∧
        RetainedGauge.InLandauGauge S hG ΩD U A ∧
        ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ ↦ True) logM U A c.val = ν c
    IsAdmissible Hν ∧ ∀ A, IsAdmissible A → A ≠ Hν → energy Hν < energy A := by
  have h := ((RetainedUnit.landau_at_zero hG S ΩD U J h).2.2.2.2.2.2.2 hJ).2.2.2.2 hU
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.2.2.2.2 ν hν
  exact ⟨⟨h₁, h₂, h₃, h₄⟩, fun A hA ↦ h₅ A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2⟩

end WalkLocal.RetainedLandauOperatorsAt

/-! ### The theorem at `U = 1` -/

omit [NeZero N] in
/-- **`1` is a regular field of every sequence**, for every `α ≥ 0` (Core `def:regular-fields`). -/
theorem RetainedGauge.regularField_one (S : SeqDom) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) :
    RegularField S hG (1 : Config N (SequenceAverages.N0 S)) α :=
  (RetainedSmallField.supportedRegular_univ_iff S hG hα 1).1
    (RetainedVariational.supportedRegularField_one hG _ hα)

namespace WilsonLoop

/-- The conclusion of `thm:landau-operators` at `U = 1`, with the current `J(1) = 0`. -/
theorem LandauOperatorsConstants.holdsAt_one_iff (K : LandauOperatorsConstants) (hG : G.LieInput)
    (S : SeqDom) (γ : ℝ) :
    K.HoldsAt hG S 1 γ ↔ RetainedLandauOperatorsAt (S := S) (N := N) hG Set.univ 1 0 0 γ K.δ K.B
      K.Bβ K.Bmix := by
  rw [HoldsAt, current_one]

/-- **`thm:landau-operators` at `U = 1`**: there are the constants `K` of `thm:landau-operators` and
a block size `M_c ≥ L`, depending on `L` and `G` only, such that the conclusion of the theorem holds
at `U = 1`, with the current constant `0`, on every sequence with the scale factor `L` and the block
size `L^{m_M} ≥ M_c`. -/
theorem exists_holdsAt_one [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM →
      K.HoldsAt hG S 1 0 := by
  obtain ⟨K, a, ha, Mc, hMc, h⟩ := exists_holdsAt_and_retainedLandauRealAt_of_regularField hG L
  refine ⟨K, Mc, hMc, fun S hS hM ↦ ?_⟩
  simpa using (h S hS hM 1 le_rfl ha.le (RetainedGauge.regularField_one S hG le_rfl)).1

/-- **`thm:landau-operators` at `U = 1` in the regime**, with constants depending on `L` and `G`
only, on every sequence with the scale factor `L` and the block size `L^e` of the setting: the torus
sequences of the chain (`ZeroCouplingSetting.chainTorus`) and their old sequences. -/
theorem ZeroCouplingSetting.exists_eventually_holdsAt_one [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∀ᶠ P in regime G L, ∀ S : SeqDom, S.L = L → S.mM = P.e →
      K.HoldsAt hG S 1 0 := by
  obtain ⟨K, Mc, -, h⟩ := exists_holdsAt_one hG L
  refine ⟨K, ?_⟩
  filter_upwards [eventually_le_pow_e G L Mc] with P hP S hS he
  exact h S hS (by rwa [hS, he])

end WilsonLoop

end CoreLean
