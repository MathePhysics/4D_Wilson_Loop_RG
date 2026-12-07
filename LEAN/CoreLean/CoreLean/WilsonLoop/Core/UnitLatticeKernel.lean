import CoreLean.RetainedFluctuationPropagatorRealCurrent
import CoreLean.WilsonLoop.Core.UnitFormLie
import CoreLean.WilsonLoop.Core.UnitFormLieLayer

/-!
# The form of the unit lattice of a step on the kernel of `Q̃`, in upstream's terms

The positivity of the unit lattice of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:unit-lattice`(i)) is proved in the Core for the functions `B` on `𝖻(𝒪)` with values in `𝔤`
and `Q̃ B = 0`: `⟨B, Δ^{(n)} B⟩ ≥ (γ'/32) ‖B‖²`.  At a field of `𝔘(α)` our form and our `Q̃` are
upstream's `RetainedUnit.unitForm` and `σ.Qt` at the setting `σ` of the step at the field
(`RetainedUnit.CoordSetting.IsStepAt`, `Core/CoordSettingStepAt.lean`;
`Core/StepUnitFormSetting.lean`), and the steps of the Core's proof are proved upstream in
upstream's terms (`RetainedUnit.first_bound_at`, `RetainedUnit.landau_first_identity`,
`RetainedUnit.Pcirc_wnorm`, `RetainedUnit.pairs_sum`, `RetainedUnit.unit_current_le`,
`UnitLatticeArith.unit_positivity_conclusion`), not assembled.

This file states the two parts of the Core's positivity in upstream's terms, on upstream's
sequences of domains `SeqDom` and its regular fields `RegularField`; neither uses the other, and
neither uses our objects.  The file imports upstream's library and files of ours which import
upstream only (`Core/CoordSettingStepAt.lean`, `Core/UnitFormLie.lean`,
`Core/UnitFormLieLayer.lean`, and through them `Core/UnitFormLieLocal.lean`,
`Core/RegularFieldLandauOperators.lean`, `Core/LandauOperatorsReal.lean`,
`Core/ReblockInvariance.lean`, `Core/BlocksPatches.lean`, `Lattice/ConfigCast.lean`,
`Lattice/CurrentLie.lean`).

* The real part of the form is bounded below on the kernel of `σ.Qt` (the estimate), a named
  theorem left with `sorry`.
* The form is real at the functions with values in `𝔤` (an algebraic fact which the Core uses
  without stating it).  It is proved here from the statement that the operators of the form map
  the functions with values in `𝔤` to such functions (`UnitFormPreservesLie`).  That statement at
  the pair of a regular field is proved from its four parts (`Core/UnitFormLie.lean`,
  `Core/UnitFormLieLayer.lean`), one of which rests on the realness of `Q(U)` and `G₁` of the old
  sequence (`exists_Qseq_oldSeq_mem_lie_of_regularField`,
  `exists_dirichletG1_oldSeq_mem_real_of_regularField`, from `thm:landau-operators`(iv)).

Together they give the positivity in the order of `ℂ`, our
`DomainSeq.exists_le_unitForm_stepData_of_mem_regularFields` (`Core/UnitLattice.lean`).

## Main definitions

* `CoreLean.RetainedUnit.UnitFormPreservesLie`: the operators of upstream's form of the unit
  lattice at a pair and a setting (the retained layer inverse of `QG₁Q^*`, `H₁`, `h C̃^{(2)}` and
  `B̃(y, x)`) map the functions with values in `𝔤` to such functions.

## Main statements

* `CoreLean.RetainedUnit.UnitFormPreservesLie.im_unitForm_eq_zero`: where the operators preserve
  `𝔤`, the form is real at the functions with values in `𝔤`, at every Hermitian current.
* `CoreLean.RetainedUnit.exists_le_re_unitForm_of_isStepAt`: the real part of upstream's form of
  the unit lattice of a step, at a regular field with a small constant and the setting of the
  step at the field, is at least `γ₀ Σ_b |B(b)|²` on the functions `B` on `𝖻(𝒪)` with values in
  `𝔤` and `σ.Qt B = 0` (`thm:unit-lattice`(i), the proof up to its last sentence; `sorry`).
* `CoreLean.RetainedUnit.exists_unitFormPreservesLie_of_isStepAt`: there the operators of the
  form preserve `𝔤` (from `exists_Qseq_oldSeq_mem_lie_of_regularField` and
  `exists_dirichletG1_oldSeq_mem_real_of_regularField`).
* `CoreLean.RetainedUnit.exists_im_unitForm_eq_zero_of_isStepAt`: there the form is real on the
  functions with values in `𝔤` (proved from the statement above).

## Implementation notes

* **Upstream's terms.**  The statements are about upstream's objects only: a sequence
  `S : SeqDom` with `RetainedUnit.IsStepSequence S n M_c`, a field `U` with
  `RetainedGauge.RegularField S hG U α` (the plaquettes and the current, `def:regular-fields`),
  `M α ≤ a₉`, `M = L^{m_M}`, the pair `(U, J(U))` with upstream's current at the spacing `a₀`, the
  Dirichlet domain `Ω_D` the whole torus, and a coordinate setting `σ` of any radius which is the
  setting of the step at `U`.  The group is closed (`IsClosed G.mats`) and connected, the
  hypotheses of upstream's pieces (`retained_landau_operators`, `retained_plaquette_fields`,
  `Btil_mem_lie`, `inv_mem_lie`).  Our sequences of domains are cases
  (`DomainSeq.isStepSequence_toSeqDom`, `restrict_univ_mem_regularFields_iff`).
* **Any radius.**  The form and `σ.Qt` read the setting only through `σ.cset` and `σ.Vref`
  (`RetainedUnit.unitForm_congr`, `CoordSetting.Qt_congr`), so they are the same at all the
  settings of the step at `U`, whatever their radii (`CoordSetting.IsStepAt.unitForm_eq`,
  `IsStepAt.Qt_eq`): the statements quantify over all of them, and a setting of the step exists
  at every radius (`exists_isStepAt_of_regularField`).
* **The numbers.**  The numbers `γ₀`, `a₉` and `M_c ≥ L` depend on `L` and `G` only, as in the
  Core; the block size `M_c` is the one under which the Core applies `lem:plaquette-fields` and
  `thm:landau-operators` to the old sequence regarded with a block size `M₁` depending on `L` and
  `G` only.
* **The real part.**  Upstream's estimates are about real parts (`unit_positivity_conclusion`
  concludes `γ'/32 · b ≤ T₁ + cur + Gs` for real numbers); upstream proves that the form is real
  only at the trivial field (`RetainedUnit.DeltaAD_oneC_pair_im`, `RetainedUnitForm.lean`).  The
  realness at a nontrivial field needs that the operators of the pair preserve `𝔤`
  (`UnitFormPreservesLie`).  The estimate shares hypotheses of this kind: upstream's
  `first_bound_at` takes `hQH` (`Q H₁ μ` Hermitian) and `hRH` (`R D^* H₁ μ` Hermitian), and
  `unit_current_le` takes `h C̃^{(2)}(B) ∈ 𝔤^ℂ` on the layers; a proof of the real part may share
  them with a proof of `exists_unitFormPreservesLie_of_isStepAt`.  The operators need not be
  symmetric: the weights of the pairings are real, and `tr HK` is real for Hermitian `H`, `K`.

## References

* Core, `def:step-setting`, `def:coordinate-setting`, `def:regular-fields`, `def:unit-form`,
  `eq:unit-form`, `eq:unit-gauge-fixing`, `thm:unit-lattice`(i) and its proof
  (`eq:unit-poincare`, `eq:unit-circulations`, `eq:unit-pairs`), `lem:plaquette-fields`,
  `thm:landau-operators`(iv), `def:group`(i)(ii), `lem:lie-algebra`.
-/

open scoped Matrix

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages SequenceIndex RetainedGauge BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The form is real where its operators preserve `𝔤` -/

section Real

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The operators of the form of the unit lattice preserve `𝔤`** (Core, `def:unit-form`,
`eq:unit-form`, `eq:unit-gauge-fixing`; `def:group`(i)): at the pair `(U, 𝐉)` of the old sequence
on the Dirichlet domain `Ω_D` and the setting `σ`, the operators which `RetainedUnit.unitForm`
applies to a function `B` map the functions with values in `𝔤` to such functions: the retained
layer inverse of `QG₁Q^*` and `H₁` on the functions on the bonds of the layers, the map
`B ↦ h C̃^{(2)}(B)` on the forms of `T^{(n)}` (upstream's `hmap_mem_lie` gives it from
`C̃^{(2)}(B)(c) ∈ 𝔤` at a real setting), and `B ↦ B̃(y, x)B` at the points `y ∈ Γ_{n+1}` and the
points `x ≠ y` of their blocks (upstream's `Btil_mem_lie` gives it at a `G`-valued `V^{ref}` with
small quotients).

Then the form is real at the functions with values in `𝔤` and every Hermitian current
(`UnitFormPreservesLie.im_unitForm_eq_zero`). -/
structure UnitFormPreservesLie (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Prop where
  /-- The retained layer inverse of `QG₁Q^*` preserves `𝔤`. -/
  layerInverse_mem : ∀ ν : LBond (oldSeq S n) → Mat, (∀ c, ν c ∈ G.lie) → ∀ c,
    WalkLocal.retainedLayerInverseL (S := oldSeq S n) hG ΩD U
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) ν c ∈ G.lie
  /-- `H₁` preserves `𝔤`. -/
  H1_mem : ∀ ν : LBond (oldSeq S n) → Mat, (∀ c, ν c ∈ G.lie) → ∀ i x,
    WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J ν i x ∈ G.lie
  /-- `h C̃^{(2)}` preserves `𝔤`. -/
  hmap_Ct2_mem : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, X μ x ∈ G.lie) → ∀ μ x,
    σ.hmap (fun c ↦ σ.Ct2 X c) μ x ∈ G.lie
  /-- `B̃(y, x)` preserves `𝔤` at the points of `Γ_{n+1}`. -/
  Btil_mem : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, X μ x ∈ G.lie) →
    ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
    ∀ x : Pts (hS S), offP (hS S) x ≠ 0 →
      Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x X ∈ G.lie

variable {hG}

omit [NeZero N] in
/-- The weighted pairing `Σ_μ Σ_x a⁴ tr(A_μ(x) A'_μ(x))` of two forms with Hermitian values is
real, for a real spacing `a`. -/
theorem pairForm1_ofReal_im_eq_zero {m : ℕ} [NeZero m] (a : ℝ) {A A' : Form1 N m}
    (hA : ∀ μ x, (A μ x)ᴴ = A μ x) (hA' : ∀ μ x, (A' μ x)ᴴ = A' μ x) :
    (ConcretePairing.pairForm1 (a : ℂ) A A').im = 0 := by
  rw [ConcretePairing.pairForm1_apply', Complex.im_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have e : (fun _ : Site m ↦ (a : ℂ) ^ 4) = fun _ ↦ ((a ^ 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact wpair_herm_im _ _ _ (hA μ) (hA' μ)

/-- **The form of the unit lattice is real where its operators preserve `𝔤`** (Core,
`def:unit-form`, `eq:unit-form`; the proof of `thm:unit-lattice`(i) treats `⟨B, Δ^{(n)} B⟩` as a
real number): if the operators of upstream's form at `(U, 𝐉)` and `σ` preserve `𝔤`
(`UnitFormPreservesLie`) and the current `𝐉` is Hermitian, then `⟨X, Δ^{(n)} X⟩` is real at
every form `X` of `T^{(n)}` with values in `𝔤`.

Each of the three terms of `eq:unit-form` is a sum of `w tr(HK)` with real weights `w` and
Hermitian `H`, `K` (`SFBounds.ntr_herm_im`): in the first, `a_n^{-1}X` and
`((QG₁Q^*)^{-1} - 𝖺)a_n^{-1}X`; in the term of the current, `H₁ h C̃^{(2)}(X)` and `𝐉`; in
`𝐆^{(2)}`, `B̃(y, x)X` twice. -/
theorem UnitFormPreservesLie.im_unitForm_eq_zero {S : SeqDom} {n : ℕ}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
    {J : Form1 N (SequenceAverages.N0 (oldSeq S n))} {rM : ℝ}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    (h : UnitFormPreservesLie hG S n ΩD U J σ) (hJ : ∀ i x, (J i x)ᴴ = J i x)
    {X : Form1 N (nn (hS S) S.mT S.k n)} (hX : ∀ μ x, X μ x ∈ G.lie) :
    (unitForm hG S n ΩD U J σ X).im = 0 := by
  have hν := embB_mem_lie (G := G) S n hX
  -- the first term
  have h1 : (pairLB (oldSeq S n) N (embB S n X) (firstOp hG S n ΩD U J (embB S n X))).im = 0 := by
    refine wpair_herm_im (fun c : LBond (oldSeq S n) ↦ c.ac ^ 4) _ _ (fun c ↦ (hν c).1)
      fun c ↦ ?_
    simp only [firstOp, LinearMap.sub_apply, Pi.sub_apply, ConcretePairing.mulW, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      (h.layerInverse_mem _ hν c).1, (hν c).1]
    congr 2
    simp [Complex.conj_ofReal]
  -- the term of the current
  have h2 : (ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J
        (embB S n (σ.hmap fun c ↦ σ.Ct2 X c))) J).im = 0 :=
    pairForm1_ofReal_im_eq_zero _
      (fun i x ↦ (h.H1_mem _ (embB_mem_lie S n (h.hmap_Ct2_mem X hX)) i x).1) hJ
  -- `𝐆^{(2)}`
  have h3 : (G2 S n σ.Vref X).im = 0 := by
    simp only [G2, Complex.im_sum]
    refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    classical
    have hB := (h.Btil_mem X hX y (Finset.mem_filter.1 hy).2 x (Finset.mem_filter.1 hx).2).1
    exact SFBounds.ntr_herm_im hB hB
  simp only [unitForm, Complex.add_im, Complex.sub_im, Complex.mul_im, h1, h2, h3]
  norm_num

end Real

/-! ### The form of the unit lattice of a step on the kernel of `σ.Qt` -/

variable [NeZero N] {G : GaugeGroup N}

/-- **`thm:unit-lattice`(i) on the kernel of `Q̃`, the real part, in upstream's terms** (Core, the
proof of `thm:unit-lattice`(i) up to its last sentence): for a closed connected `G` there are
numbers `γ₀ > 0`, `a₉ > 0` and `M_c ≥ L`, depending on `L` and `G` only, such that for every
sequence of domains `S` of a step of the order `n` with the scale factor `L` and the block size
`M = L^{m_M} ≥ M_c` (`IsStepSequence S n M_c`: `n < k`, `Ω_j = ∅` for `j > n + 1`, `R ≥ 27`), every
regular field `U ∈ 𝔘(α)` of the torus with `M α ≤ a₉` (`RegularField`), every setting `σ` of the
coordinates of the step at `U` (`CoordSetting.IsStepAt`, of any radius: the form and `σ.Qt` do
not depend on it, `unitForm_congr`, `CoordSetting.Qt_congr`), and every form `X` of `T^{(n)}`
with values in `𝔤`, vanishing off `𝖻(𝒪)`, with `σ.Qt X = 0` on `𝖼(𝒪)`, the real part of
upstream's form of the unit lattice at the pair `(U, J(U))` (the Dirichlet domain the torus) is
`re ⟨X, Δ^{(n)} X⟩ ≥ γ₀ Σ_b |X(b)|²`.

The Core proves `⟨B, Δ^{(n)} B⟩ ≥ (γ'/32) ‖B‖²` at the background, which lies in `𝔘(B₃ ε₁)`, and
uses of it only that (`lem:plaquette-fields` with `α₀ = B₃ ε₁` gives the hypotheses of
`thm:propagators` and `thm:landau-operators` for the old sequence regarded with a block size
`M₁`), so the statement at every regular field is its proof.  Upstream's pieces: the first term as
a minimum and `eq:unit-poincare` (`first_bound_at`, `landau_first_identity`, `poincare_of_green`,
`vertex_l2_le`, `hessP_l2_le`, `unit_poincare_numbers`), `eq:unit-circulations` (`Pcirc_wnorm`,
`plaq_gauge_hyps`), `eq:unit-pairs` (`pairs_sum`, `enlarged_axial_gauge`, `Btil_mem_lie`), the
term of the current (`unit_current_le`, with `current_term_le` as its core), the conclusion
(`unit_positivity_conclusion`), the operators (`WalkLocal.retained_landau_operators`,
`RetainedVariational.retained_plaquette_fields`).  Some of their hypotheses are realness
statements of the kind of `UnitFormPreservesLie` (`hQH`, `hRH` of `first_bound_at`,
`h C̃^{(2)}(B) ∈ 𝔤^ℂ` of `unit_current_le`).  The sum is over all the bonds; `X` vanishes off
`𝖻(𝒪)`. -/
theorem exists_le_re_unitForm_of_isStepAt (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a₉ → RegularField S hG U α →
      ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.IsStepAt S U →
      ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, X μ x ∈ G.lie) →
        (∀ b ∉ bO S n, X b.1 b.2 = 0) → (∀ c ∈ cO S n, σ.Qt X c = 0) →
        γ₀ * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (X b.1 b.2) ≤
          (unitForm hG S n Set.univ U (current (PairConcrete.aC S) hG U) σ X).re := by
  sorry

/-- **The operators of the form of the unit lattice of a step preserve `𝔤`, in upstream's terms**
(Core, `def:unit-form`, `eq:unit-form`; `def:group`(i); used without statement in the proof of
`thm:unit-lattice`(i), which treats `⟨B, Δ^{(n)} B⟩` as a real quadratic form of `B`): for a closed
connected `G` there are numbers `a₉ > 0` and `M_c ≥ L`, depending on `L` and `G` only, such that
in the setting of `exists_le_re_unitForm_of_isStepAt` (a sequence of a step with the block size
`M ≥ M_c`, a regular field `U ∈ 𝔘(α)` with `M α ≤ a₉`, a setting `σ` of the step at `U` of any
radius, `unitForm_congr`), the operators of upstream's form of the unit lattice at `(U, J(U))`
(the Dirichlet domain the torus) and `σ` map the functions with values in `𝔤` to such functions
(`UnitFormPreservesLie`).

The four operators: the retained layer inverse of `QG₁Q^*` and `H₁` preserve `𝔤` where `Q(U)` and
`G₁` of the old sequence are real (`exists_layerInverse_H1_mem_lie_of_regularField`, from
`exists_Qseq_oldSeq_mem_lie_of_regularField` and
`exists_dirichletG1_oldSeq_mem_real_of_regularField`); `h C̃^{(2)}` preserves `𝔤` at the setting of
the step (`exists_hmap_Ct2_mem_of_isStepAt`); `B̃(y, x)` at `V^{(n)}` preserves `𝔤` at the points
of `Γ_{n+1} ⊆ Ω_{n+1}` (`exists_Btil_mem_of_regularField`).  The last two read `V^{(n)}` only near
`𝒪`, where it is `G`-valued with small plaquettes (upstream's `step_box_regular`). -/
theorem exists_unitFormPreservesLie_of_isStepAt (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a₉ → RegularField S hG U α →
      ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.IsStepAt S U →
        UnitFormPreservesLie hG S n Set.univ U (current (PairConcrete.aC S) hG U) σ := by
  obtain ⟨a₁, ha₁, Mc, hMc, HL⟩ := exists_layerInverse_H1_mem_lie_of_regularField hGc hconn hG L
  obtain ⟨a₂, ha₂, Hh⟩ := exists_hmap_Ct2_mem_of_isStepAt hGc hG L
  obtain ⟨a₃, ha₃, HB⟩ := exists_Btil_mem_of_regularField hGc hG L
  refine ⟨min a₁ (min a₂ a₃), lt_min ha₁ (lt_min ha₂ ha₃), Mc, hMc,
    fun S hSL n hstep U α hα hMα hU rM σ hσ ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by have := S.three_le_L; omega))
  have hαa : α ≤ min a₁ (min a₂ a₃) := (le_mul_of_one_le_left hα hM1).trans hMα
  have hstepL : IsStepSequence S n L := hstep.mono hMc
  have HL' := HL S hSL hstep U hα (hαa.trans (min_le_left _ _)) hU
  refine ⟨fun ν hν ↦ (HL' ν hν).1, fun ν hν ↦ (HL' ν hν).2,
    Hh S hSL hstepL U hα (hαa.trans ((min_le_right _ _).trans (min_le_left _ _))) hU σ hσ,
    fun X hX y hy x _ ↦ ?_⟩
  rw [hσ.Vref_eq]
  exact HB S hSL hstepL U hα (hαa.trans ((min_le_right _ _).trans (min_le_right _ _))) hU y
    hy.1.1 x X hX

/-- **The form of the unit lattice of a step is real on `𝔤`, in upstream's terms** (Core,
`def:unit-form`, `eq:unit-form`; used without statement in the proof of `thm:unit-lattice`(i)):
for a closed connected `G` there are numbers `a₉ > 0` and `M_c ≥ L`, depending on `L` and `G`
only, such that in the setting of `exists_le_re_unitForm_of_isStepAt` (a sequence of a step with
the block size `M ≥ M_c`, a regular field `U ∈ 𝔘(α)` with `M α ≤ a₉`, a setting `σ` of the step at
`U` of any radius), upstream's form of the unit lattice at `(U, J(U))` is real at every form `X`
of `T^{(n)}` with values in `𝔤`.

The operators of the form preserve `𝔤` there (`exists_unitFormPreservesLie_of_isStepAt`) and the
current `J(U)` of a gauge field is Hermitian (`WalkLocal.retainedFluctuation_current_hermitian`),
so `UnitFormPreservesLie.im_unitForm_eq_zero` applies. -/
theorem exists_im_unitForm_eq_zero_of_isStepAt (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ S : SeqDom, S.L = L → ∀ {n : ℕ},
      IsStepSequence S n Mc → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α →
      ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ a₉ → RegularField S hG U α →
      ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.IsStepAt S U →
      ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, X μ x ∈ G.lie) →
        (unitForm hG S n Set.univ U (current (PairConcrete.aC S) hG U) σ X).im = 0 := by
  obtain ⟨a₉, ha₉, Mc, hLMc, H⟩ := exists_unitFormPreservesLie_of_isStepAt hGc hconn hG L
  refine ⟨a₉, ha₉, Mc, hLMc, fun S hSL n hstep U α hα hMα hU rM σ hσ X hX ↦ ?_⟩
  exact (H S hSL hstep U hα hMα hU σ hσ).im_unitForm_eq_zero
    (WalkLocal.retainedFluctuation_current_hermitian hG U hU.1.gauge) hX

end RetainedUnit

end CoreLean
