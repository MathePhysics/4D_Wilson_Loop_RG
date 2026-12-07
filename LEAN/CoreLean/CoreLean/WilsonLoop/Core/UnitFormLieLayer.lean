import CoreLean.RetainedFluctuationPropagatorRealLayer
import CoreLean.WilsonLoop.Core.CoordSettingStepAt

/-!
# The retained layer inverse and `H₁` preserve `𝔤` at the regular fields of a step

The first two operators of upstream's form of the unit lattice (`RetainedUnit.unitForm`, Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`) are the retained layer
inverse of `QG₁Q^*` and `H₁ = G₁ Q^* (QG₁Q^*)^{-1}`, at the pair `(U, J(U))` of the old sequence of
the step on the Dirichlet domain the torus.  They preserve `𝔤` where `Q(U)` and `G₁` are real,
whether the layer kernel is invertible or not (upstream's `WalkLocal.retainedLayerInverseL_mem_lie`,
`WalkLocal.dirichletH1_mem_retainedRealForms`).  This file states the realness of `Q(U)` and of
`G₁` of the old sequence at the regular fields of a step as two named theorems left with `sorry`,
and derives from them that the two operators preserve `𝔤` there.  It imports upstream's library
and `Core/CoordSettingStepAt.lean` only.

## Main statements

* `CoreLean.RetainedUnit.exists_Qseq_oldSeq_mem_lie_of_regularField`: `Q(U)` of the old sequence
  maps the real forms to `𝔤` at a regular field with a small constant (`sorry`).
* `CoreLean.RetainedUnit.exists_dirichletG1_oldSeq_mem_real_of_regularField`: `G₁` at the pair
  `(U, J(U))` of the old sequence maps the real forms to real forms there (`sorry`).
* `CoreLean.RetainedUnit.exists_layerInverse_H1_mem_lie_of_regularField`: so the retained layer
  inverse of `QG₁Q^*` and `H₁` preserve `𝔤` there.

## References

* Core, `def:unit-form`, `eq:unit-form`, `thm:landau-operators`(iv) and its proof ("A gauge
  field"), `lem:plaquette-fields`, `def:group`(i), `lem:lie-algebra`.
-/

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Q(U)` of the old sequence of a step is real at a regular field** (Core,
`thm:landau-operators` and `lem:plaquette-fields` applied to the old sequence, with `def:group`(i)
and `lem:lie-algebra`: the averages of gauge fields and the logarithms of their elements near `id`
preserve `𝔤`): for a closed connected `G` there are numbers `a > 0` and `M_c ≥ L`, depending on
`L` and `G` only, such that for every sequence `S` of a step of the order `n` with the scale factor
`L` and the block size `M ≥ M_c`, and every regular field `U ∈ 𝔘(α)` of the torus with
`0 ≤ α ≤ a`, `Q(U)` of the old sequence maps the real forms to `𝔤` on the bonds of the layers.

Upstream proves this at a field which is regular on the wide class of the Dirichlet domain
(`WalkLocal.retained_landau_moved_real_geometry`, with `X = 0`); at the fields of `𝔘(α)` the
regularity on the wide class comes from `lem:plaquette-fields` on the sequence reblocked to the
block size `L^{m₁}`, as in `WilsonLoop.exists_holdsOnRegularFieldsReblock`, and has to be carried
back along the reblock. -/
theorem exists_Qseq_oldSeq_mem_lie_of_regularField (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      α ≤ a → RegularField S hG U α →
      ∀ A ∈ retainedRealForms (S := oldSeq S n) hG Set.univ, ∀ c,
        Qseq (oldSeq S n) (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) U A c ∈ G.lie := by
  sorry

/-- **`G₁` of the old sequence of a step is real at a regular field** (Core,
`thm:landau-operators`(iv), its proof "A gauge field"): in the setting of
`exists_Qseq_oldSeq_mem_lie_of_regularField`, `G₁` at the pair `(U, J(U))` of the old sequence on
the Dirichlet domain the torus maps the real forms to real forms.  In the source,
`Δ_a - Δ'_π - Δ^{(2)}_π` maps the forms with values in `𝔤` to such forms (`λ_A`, the commutators
`i[·, ·]` of elements of `𝔤`, the averages of gauge fields and the logarithms of their elements
near `id` preserve `𝔤`) and is invertible by `thm:landau-operators`(i), so its inverse `G₁` maps
these forms to such forms.

Upstream proves the realness of `G₁` at the reference field of `retained_critical_configurations`
(the hypothesis `hF₁` of `retained_critical_reference_real_operators`), not at the fields of
`𝔘(α)` on the old sequence. -/
theorem exists_dirichletG1_oldSeq_mem_real_of_regularField (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      α ≤ a → RegularField S hG U α →
      ∀ A ∈ retainedRealForms (S := oldSeq S n) hG Set.univ,
        dirichletG1 (S := oldSeq S n) hG Set.univ U (current (PairConcrete.aC S) hG U) A ∈
          retainedRealForms (S := oldSeq S n) hG Set.univ := by
  sorry

/-- **The retained layer inverse of `QG₁Q^*` and `H₁` of the old sequence of a step preserve `𝔤`
at a regular field** (Core, `def:unit-form`, `eq:unit-form`; used without statement in the proof of
`thm:unit-lattice`(i)): for a closed connected `G` there are numbers `a > 0` and `M_c ≥ L`,
depending on `L` and `G` only, such that for every sequence `S` of a step of the order `n` with the
scale factor `L` and the block size `M ≥ M_c`, and every regular field `U ∈ 𝔘(α)` of the torus
with `0 ≤ α ≤ a`, at the pair `(U, J(U))` of the old sequence on the Dirichlet domain the torus,
the retained layer inverse of `QG₁Q^*` and `H₁` map the functions with values in `𝔤` on the bonds
of the layers to functions with values in `𝔤`
(`exists_Qseq_oldSeq_mem_lie_of_regularField`, `exists_dirichletG1_oldSeq_mem_real_of_regularField`,
`WalkLocal.retainedLayerInverseL_mem_lie`, `WalkLocal.dirichletH1_mem_retainedRealForms`). -/
theorem exists_layerInverse_H1_mem_lie_of_regularField (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      α ≤ a → RegularField S hG U α →
      ∀ ν : LBond (oldSeq S n) → Mat, (∀ c, ν c ∈ G.lie) →
        (∀ c, retainedLayerInverseL (S := oldSeq S n) hG Set.univ U
          (dirichletG1 (S := oldSeq S n) hG Set.univ U (current (PairConcrete.aC S) hG U)) ν c ∈
            G.lie) ∧
        ∀ i x, dirichletH1 (S := oldSeq S n) hG Set.univ U (current (PairConcrete.aC S) hG U) ν
          i x ∈ G.lie := by
  obtain ⟨a₁, ha₁, M₁, hM₁, HQ⟩ := exists_Qseq_oldSeq_mem_lie_of_regularField hGc hconn hG L
  obtain ⟨a₂, ha₂, M₂, hM₂, HF⟩ := exists_dirichletG1_oldSeq_mem_real_of_regularField hGc hconn hG L
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max M₁ M₂, hM₁.trans (le_max_left _ _),
    fun S hSL n hstep U α hα hαa hU ν hν ↦ ?_⟩
  have hQ := HQ S hSL (hstep.mono (le_max_left _ _)) U hα (hαa.trans (min_le_left _ _)) hU
  have hF := HF S hSL (hstep.mono (le_max_right _ _)) U hα (hαa.trans (min_le_right _ _)) hU
  exact ⟨retainedLayerInverseL_mem_lie (S := oldSeq S n) hG _ U _ hQ hF
      (cinv_P (T := dirichletG1Operator (S := oldSeq S n) hG _ U _) (piF1_idem hG _)) ν hν,
    (dirichletH1_mem_retainedRealForms (S := oldSeq S n) hG _ U _ hQ hF ν hν).2⟩

end RetainedUnit

end CoreLean
