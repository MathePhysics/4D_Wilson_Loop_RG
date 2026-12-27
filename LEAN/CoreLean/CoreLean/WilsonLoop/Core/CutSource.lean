module

public import CoreLean.LocalUnitsStar
public import CoreLean.WilsonLoop.Core.AverageChainRule

/-!
# The source at the cut

Let `G̃` be the operator (Core `eq:second-operators`) of a sequence of domains with a Dirichlet
domain `Ω`, at a configuration `U`.  Let `Q_c` be the averages at `U` of a second sequence, and `J`
a `1`-form which is `Q_c^*μ` on a part of `Ω`.  Core `lem:cut-source` replaces the source `J` of
`G̃` by the source `θJ + (1 - θ)Q_c^*θ₁μ` (`eq:cut-source`), with cutoff functions `θ`, `θ₁` which
are `1` near the complement of that part: `G̃` does not see the difference.  This is the general
statement; the Core applies it to the sequence of the label and the outer part of the cut sequence.

## Main definitions

* `SequenceOperators.cutSource`: the source `θJ + (1 - θ)Q^*θ₁μ`.

## Main statements

* `SequenceOperators.Qseq_congr_Bc`, `SequenceOperators.Qseq_congr_config_Bc`,
  `SequenceOperators.QseqStar_apply_eq_zero`: the average at a bond `c` of a layer reads the
  `1`-form and the configuration on the bonds `𝖡_c` in or between the blocks of `c`, and `Q^*μ` is
  supported there for `μ` supported on `c`.
* `SequenceOperators.cutSource_congr_config`, `SequenceOperators.cutSource_congr_data`: so the
  source at the cut reads the configuration in and between the blocks which meet the bonds with
  `θ ≠ 1`, and the data `μ` on their bonds.
* `WalkLocal.piF1_dirichletH0`, `WalkLocal.dirichletH0_averages`: the lift `H₀` is supported in the
  domain, and `QH₀ = I`.
* `WalkLocal.piF1_eq_piF1_QseqStar_transpose`: a `1`-form `J` which annihilates the forms with zero
  averages is `Q^*μ`, `μ = H₀^*J`.
* `WilsonLoop.DomainSeq.retainedSecondProjectedGreen_cutSource_of_eq`: `G̃J = G̃(cutSource)` when
  `J` is `Q_c^*μ` where `θ ≠ 1`.
* `WilsonLoop.DomainSeq.retainedSecondProjectedGreen_cutSource`: the same for `μ = H_c^*J₁`,
  `eq:cut-source-identity`.

## Implementation notes

* **The old sequence.**  The Core compares the outer part of the cut sequence with the old sequence,
  whose layers agree with those of the outer part at the bonds with `θ₁ ≠ 1`, and applies
  `lem:average-chain-rule` to the old sequence.  The chain rule asks only that such a bond, of the
  layer `j`, has no end in the domain `Ω_{j+1}` of the first sequence
  (`DomainSeq.retainedSecondProjectedGreen_QseqStar`).  So it applies to the outer part itself, and
  the old sequence does not occur here; in the chain it serves to verify the condition.
* **The configurations.**  The Core forms `G̃` at `U_{1,2}`, and `Q_c` and `H_c` at `(U₁, J₁)`; here
  all are formed at one configuration `U`.  For the lift `H_c` this is immaterial: it enters only as
  a left inverse, `H_c^*Q_c^* = I`, and any would do.  For `Q_c` it is not: the identity at `U` is
  the Core's because `(1 - θ)Q_c^*θ₁μ` reads the configuration only on the bonds in and between the
  blocks which meet the bonds with `θ ≠ 1`, and there `U₁` and `U_{1,2}` agree.  The first is
  `SequenceOperators.cutSource_congr_config`, for given data `μ`; the second is a property of the
  chain, and is proved with the instance for the chain.
* **The current `J₁`** is any `1`-form which annihilates the forms supported in the domain of the
  second sequence with `Q_cA = 0`, and agrees with `J` where `θ ≠ 1`.

## References

* Core `lem:cut-source`, `eq:cut-source`, `eq:cut-source-identity`, `def:chain-fields`,
  `lem:average-chain-rule`, `eq:second-operators`, `def:operators`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing PairConcrete BlockFormDirichlet
  BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

namespace SequenceOperators

variable {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}

/-- The bonds of upstream's box of a bond `c` of a layer lie in or between the blocks of `c`. -/
theorem mem_Bc_of_mem_Bq (c : LBond S) {b : Site (SequenceAverages.N0 S) × Fin 4}
    (hb : b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2) :
    (S.ef b.1, b.2) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 := by
  have hb := (Finset.mem_filter.1 hb).2
  refine ⟨?_, ?_⟩
  · have := (SFBounds.mem_Xc_iff S c.2.1 (initialFine_inLat S c) _ _).1 hb.1
    rwa [ef_initialFine] at this
  · have := (SFBounds.mem_Xc_iff S c.2.1 (initialFine_inLat S c) _ _).1 hb.2
    rwa [ef_initialFine, SFBounds.ef_add_unit] at this

/-- **The average at a bond of a layer reads the form in or between the blocks of the bond**: `QA`
at `c` depends on `A` only through its values on the bonds `𝖡_c` of `T^{(0)}` with both ends in the
blocks of the ends of `c`. -/
theorem Qseq_congr_Bc {A B : Form1 N (SequenceAverages.N0 S)} (c : LBond S)
    (h : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → A i x = B i x) :
    Qseq S (fun _ ↦ True) logM U A c = Qseq S (fun _ ↦ True) logM U B c := by
  rw [qseq_rowIndex, qseq_rowIndex]
  exact SFBounds.Qat_congrB_active S
    (fun _ hl ↦ RetainedInteriorAveragesStep.level_size S hl) U A B (rowIndex_mem S c)
    fun _ hb ↦ h _ _ (mem_Bc_of_mem_Bq c hb)

omit [NeZero N] in
/-- **The average at a bond of a layer reads the configuration in or between the blocks of the
bond** (Core, the proof of `lem:cut-source`: "it is formed with the configuration on them"). -/
theorem Qseq_congr_config_Bc {U U' : Config N (SequenceAverages.N0 S)}
    (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S)
    (h : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → U i x = U' i x) :
    Qseq S (fun _ ↦ True) logM U A c = Qseq S (fun _ ↦ True) logM U' A c := by
  rw [qseq_rowIndex, qseq_rowIndex]
  exact Qat_congr_config_active S
    (fun _ hl ↦ RetainedInteriorAveragesStep.level_size S hl) A (rowIndex_mem S c)
    fun _ hb ↦ h _ _ (mem_Bc_of_mem_Bq c hb)

-- TODO(move): upstream's `WalkFamilies.qseqStar_zero_of` (`LocalUnitsStar`) is the case
-- `2 ≤ S.mT`, which its condition on the sizes of the levels asks for; it should be derived from
-- this one there.
/-- **`Q^*μ` is supported in and between the blocks of the bonds on which `μ` does not vanish.** -/
theorem QseqStar_apply_eq_zero {μ : LBond S → Mat} {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ c, μ c ≠ 0 → (S.ef x, i) ∉ S.Bc c.1.1 c.1.2.1 c.1.2.2) :
    QseqStar S (fun _ ↦ True) logM U μ i x = 0 := by
  ext a b
  rw [WalkFamilies.QseqStar_entry, WalkFamilies.pairLB_apply', Finset.sum_eq_zero, mul_zero,
    mul_zero]
  · rfl
  intro c _
  by_cases hc : μ c = 0
  · simp [hc, ntr]
  rw [Qseq_congr_Bc (B := 0) c fun j z hz ↦ ?_, map_zero]
  · simp [ntr]
  · have : ¬ (j = i ∧ z = x) := by
      rintro ⟨rfl, rfl⟩
      exact h c hc hz
    simp [SFBounds.sgl, this]

/-- **`Q^*μ` at a bond `b` reads the configuration in and between the blocks of the bonds `c`** with
`b ∈ 𝖡_c` on which `μ` does not vanish. -/
theorem QseqStar_apply_congr_config {U U' : Config N (SequenceAverages.N0 S)} {μ : LBond S → Mat}
    {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ c, μ c ≠ 0 → (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 →
      ∀ j z, (S.ef z, j) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → U j z = U' j z) :
    QseqStar S (fun _ ↦ True) logM U μ i x = QseqStar S (fun _ ↦ True) logM U' μ i x := by
  classical
  -- the part of `μ` on the bonds `c` with `b ∈ 𝖡_c`; the rest does not contribute at `b`
  set μ' : LBond S → Mat := fun c ↦ if (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 then μ c else 0
  have key (V : Config N (SequenceAverages.N0 S)) :
      QseqStar S (fun _ ↦ True) logM V μ i x = QseqStar S (fun _ ↦ True) logM V μ' i x := by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← Pi.sub_apply, ← map_sub]
    refine QseqStar_apply_eq_zero fun c hc hx ↦ hc ?_
    simp [μ', hx]
  rw [key, key, WalkFamilies.QseqStar_congr_of (U' := U') μ' fun c hc A ↦
    Qseq_congr_config_Bc A c ?_]
  by_cases hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2
  · exact h c (by simpa [μ', hx] using hc) hx
  · exact absurd (by simp [μ', hx]) hc

variable (S) in
/-- **The source at the cut** `θJ + (1 - θ)Q^*θ₁μ` (Core `eq:cut-source`), for functions `θ` on the
bonds of `T^{(0)}` and `θ₁`, `μ` on the bonds of the layers of the sequence, with the averages `Q`
at the configuration `U`.  The Core forms these averages at `U₁` and the operator `G̃`, to which the
source is given, at `U_{1,2}`.  Here `U` is any configuration; two which agree near the bonds with
`θ ≠ 1` give the same source (`cutSource_congr_config`). -/
def cutSource (U : Config N (SequenceAverages.N0 S))
    (θ : Fin 4 → Site (SequenceAverages.N0 S) → ℝ) (θ₁ : LBond S → ℝ)
    (J : Form1 N (SequenceAverages.N0 S)) (μ : LBond S → Mat) : Form1 N (SequenceAverages.N0 S) :=
  fun i x ↦ (θ i x : ℂ) • J i x +
    (1 - θ i x : ℂ) • QseqStar S (fun _ ↦ True) logM U (fun c ↦ (θ₁ c : ℂ) • μ c) i x

/-- **The source at the cut reads the configuration near the bonds with `θ ≠ 1`**, for given `J` and
`μ` (Core, the proof of `lem:cut-source`: the averages `Q_c` at `U₁` and at `U_{1,2}` agree where
they matter): in and between the blocks of the bonds with `θ₁ ≠ 0` which contain such a bond. -/
theorem cutSource_congr_config {U U' : Config N (SequenceAverages.N0 S)}
    {θ : Fin 4 → Site (SequenceAverages.N0 S) → ℝ} {θ₁ : LBond S → ℝ}
    (h : ∀ i x, θ i x ≠ 1 → ∀ c, θ₁ c ≠ 0 → (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 →
      ∀ j z, (S.ef z, j) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → U j z = U' j z)
    (J : Form1 N (SequenceAverages.N0 S)) (μ : LBond S → Mat) :
    cutSource S U θ θ₁ J μ = cutSource S U' θ θ₁ J μ := by
  funext i x
  by_cases hx : θ i x = 1
  · simp [cutSource, hx]
  · exact congrArg (_ + _ • ·) (QseqStar_apply_congr_config fun c hc ↦
      h i x hx c fun h₁ ↦ hc (by simp [h₁]))

/-- **The source at the cut reads the data `μ` near the bonds with `θ ≠ 1`**: at the bonds with
`θ₁ ≠ 0` which contain such a bond in or between their blocks. -/
theorem cutSource_congr_data {U : Config N (SequenceAverages.N0 S)}
    {θ : Fin 4 → Site (SequenceAverages.N0 S) → ℝ} {θ₁ : LBond S → ℝ}
    {μ μ' : LBond S → Mat}
    (h : ∀ i x, θ i x ≠ 1 → ∀ c, θ₁ c ≠ 0 → (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → μ c = μ' c)
    (J : Form1 N (SequenceAverages.N0 S)) : cutSource S U θ θ₁ J μ = cutSource S U θ θ₁ J μ' := by
  funext i x
  by_cases hx : θ i x = 1
  · simp [cutSource, hx]
  · refine congrArg (fun Y ↦ (θ i x : ℂ) • J i x + (1 - (θ i x : ℂ)) • Y) (sub_eq_zero.1 ?_)
    rw [← Pi.sub_apply, ← Pi.sub_apply, ← map_sub]
    refine QseqStar_apply_eq_zero fun c hc hxc ↦ hc ?_
    rw [Pi.sub_apply, ← smul_sub]
    by_cases h₁ : θ₁ c = 0
    · simp [h₁]
    · rw [h i x hx c h₁ hxc, sub_self, smul_zero]

/-- **The part of `μ` cut off by `θ₁`**: if `θ` vanishes in and between the blocks of the bonds with
`θ₁ ≠ 1`, then `θJ + (1 - θ)Q^*θ₁μ = θJ + (1 - θ)Q^*μ - Q^*(1 - θ₁)μ`. -/
theorem cutSource_eq_sub {θ : Fin 4 → Site (SequenceAverages.N0 S) → ℝ} {θ₁ : LBond S → ℝ}
    (hθ₁ : ∀ c, θ₁ c ≠ 1 → ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → θ i x = 0)
    (J : Form1 N (SequenceAverages.N0 S)) (μ : LBond S → Mat) :
    cutSource S U θ θ₁ J μ = cutSource S U θ 1 J μ -
      QseqStar S (fun _ ↦ True) logM U fun c ↦ (1 - θ₁ c : ℂ) • μ c := by
  funext i x
  have hsum : QseqStar S (fun _ ↦ True) logM U (fun c ↦ (θ₁ c : ℂ) • μ c) =
      QseqStar S (fun _ ↦ True) logM U μ -
        QseqStar S (fun _ ↦ True) logM U fun c ↦ (1 - θ₁ c : ℂ) • μ c := by
    rw [← map_sub]
    congr 1
    funext c
    simp [sub_smul]
  simp only [cutSource, hsum, Pi.sub_apply, Pi.one_apply, Complex.ofReal_one, one_smul, smul_sub]
  by_cases h : θ i x = 0
  · simp [h]
  · rw [QseqStar_apply_eq_zero (μ := fun c ↦ (1 - θ₁ c : ℂ) • μ c) fun c hc hx ↦ ?_]
    · simp
    · exact h (hθ₁ c (fun h₁ ↦ hc (by simp [h₁])) i x hx)

end SequenceOperators

namespace WalkLocal

open SequenceOperators CompressedInverse RetainedVariational SFBounds

variable {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)}

/-- `H₀ν` is the constrained response to the data `ν` without a source. -/
theorem dirichletH0_apply_eq_response (ν : LBond S → Mat) :
    dirichletH0 hG Ω U ν = retainedNestedConstrainedResponse hG Ω U
      (DeltaAD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)) ν 0 := by
  simp only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add]
  rfl

section Lift

variable (hU : RetainedPropagatorInvertible hG Ω U)
  (hL : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
    (retainedLayerGreenKernel hG (ΩD := Ω) U
      (GsD S hG (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
        LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 (S.ef ⁻¹' Ω) (aC_ne S)))))
  (hQ : SupportedAveragesLieC hG Ω U)
include hU hL hQ

/-- The lift `H₀` is supported in the Dirichlet domain, with values in `𝔤ᶜ`. -/
theorem piF1_dirichletH0 (ν : LBond S → Mat) :
    piF1 hG (S.ef ⁻¹' Ω) (dirichletH0 hG Ω U ν) = dirichletH0 hG Ω U ν := by
  rw [dirichletH0_apply_eq_response]
  exact (retained_nested_response_equations hG Ω U _ ν 0 hU.2.2 hL hQ).1

/-- **`QH₀ = I`** on the retained rows, for data with values in `𝔤ᶜ`
(Core `thm:landau-operators`(iv)). -/
theorem dirichletH0_averages (ν : LBond S → Mat) (c : retainedLayerBonds S Ω) :
    Qseq S (fun _ ↦ True) logM U (dirichletH0 hG Ω U ν) c.val = piProj hG (ν c.val) := by
  rw [dirichletH0_apply_eq_response]
  exact (retained_nested_response_equations hG Ω U _ ν 0 hU.2.2 hL hQ).2.1 c

/-- **A form which annihilates the kernel of `Q` is `Q^*H₀^*J`** in the Dirichlet domain: if
`⟨J, A⟩ = 0` for the forms `A` supported in the domain, with values in `𝔤ᶜ`, and `QA = 0`, then
`J = Q^*μ` there, with `μ = H₀^*J` (Core, the proof of `lem:cut-source`: `J₁ = Q_c^*λ`,
`H_c^*Q_c^* = I`).  Applied to `A - H₀QA`. -/
theorem piF1_eq_piF1_QseqStar_transpose (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {J : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ A, piF1 hG (S.ef ⁻¹' Ω) A = A → Qseq S (fun _ ↦ True) logM U A = 0 →
      pairForm1 (aC S) J A = 0) :
    piF1 hG (S.ef ⁻¹' Ω) J = piF1 hG (S.ef ⁻¹' Ω) (QseqStar S (fun _ ↦ True) logM U
      (retainedNestedLayerTranspose (dirichletH0 hG Ω U) J)) := by
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos S)).1 _ fun A ↦ ?_)
  have hA := piF1_idem hG (S.ef ⁻¹' Ω) A
  have hH := piF1_dirichletH0 hU hL hQ (Qseq S (fun _ ↦ True) logM U (piF1 hG (S.ef ⁻¹' Ω) A))
  have h := hJ (piF1 hG (S.ef ⁻¹' Ω) A - dirichletH0 hG Ω U
    (Qseq S (fun _ ↦ True) logM U (piF1 hG (S.ef ⁻¹' Ω) A))) (by rw [map_sub, hA, hH]) <| by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · rw [map_sub, Pi.sub_apply, dirichletH0_averages hU hL hQ _ ⟨c, hc⟩,
        RelativeAverage.piProj_self hG (hQ _ hA ⟨c, hc⟩), sub_self]
      rfl
    · exact retained_landau_Qseq_zero_off_layer hG Ω hRM
        (retained_landau_wide_domain_conditions Ω hWide).1 U _ (by rw [map_sub, hA, hH]) c hc
  rw [map_sub, sub_eq_zero] at h
  change pairForm1 (aC S) _ A = 0
  rw [map_sub, LinearMap.sub_apply, CriticalSequence.piF1_symm, CriticalSequence.piF1_symm, h,
    QseqStar_spec, retainedNestedLayerTranspose, transpose_spec, pairForm1_symm, sub_self]

end Lift

end WalkLocal

namespace WilsonLoop.DomainSeq

open SequenceOperators WalkLocal

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {G : GaugeGroup N} {hG : G.LieInput} {Ω Ω' : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 D.toSeqDom)}
  {J J₁ J' : Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {θ : Fin 4 → Site (SequenceAverages.N0 D'.toSeqDom) → ℝ} {θ₁ : LBond D'.toSeqDom → ℝ}

/-- **The source at the cut, for given data `μ`** (Core, the proof of `lem:cut-source`): the
operator `G̃` of the sequence `D` with the Dirichlet domain `Ω` has the same value on `J` and on
`θJ + (1 - θ)Q_c^*θ₁μ`, `Q_c` the averages of the sequence `D'`, if
* `J = Q_c^*μ` on the bonds of `Ω` with `θ ≠ 1` (for the components in `𝔤ᶜ`);
* a bond of a layer `j` of `D'` with `θ₁ ≠ 1` has no end in `Ω_{j+1}` of `D`, and `θ` vanishes in
  and between its blocks. -/
theorem retainedSecondProjectedGreen_cutSource_of_eq {μ : LBond D'.toSeqDom → Mat}
    (hData : RetainedNestedDirichletPairData (S := D.toSeqDom) hG Ω U J)
    (hWide : D.toSeqDom.IsWide Ω) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hJ : ∀ i x, x ∈ bondsOf (D.toSeqDom.ef ⁻¹' Ω) i → θ i x ≠ 1 → piProj hG (J i x) =
      piProj hG (QseqStar D'.toSeqDom (fun _ ↦ True) logM U μ i x))
    (hθ₁ : ∀ c, θ₁ c ≠ 1 → HasNoEndAbove D.toSeqDom c.1 ∧
      ∀ i x, (D'.toSeqDom.ef x, i) ∈ D'.toSeqDom.Bc c.1.1 c.1.2.1 c.1.2.2 → θ i x = 0) :
    retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J J =
      retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J
        (cutSource D'.toSeqDom U θ θ₁ J μ) := by
  have hzero := retainedSecondProjectedGreen_QseqStar (D := D) (D' := D') hData hWide hRM
    (μ := fun c ↦ (1 - θ₁ c : ℂ) • μ c) fun c hc ↦ (hθ₁ c fun h ↦ hc (by simp [h])).1
  have hP (f : Form1 N (SequenceAverages.N0 D.toSeqDom)) :=
    (retainedDivergence_projected_green_support (S := D.toSeqDom) hG Ω U J f).2.1
  have hsub := cutSource_eq_sub (S := D'.toSeqDom) (U := U) (fun c hc ↦ (hθ₁ c hc).2) J μ
  refine Eq.trans ?_ ((congrArg (retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J)
    hsub).trans ((map_sub (retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J)
      (cutSource D'.toSeqDom U θ 1 J μ) _).trans ((congrArg _ hzero).trans (sub_zero _)))).symm
  refine (hP J).symm.trans (Eq.trans (congrArg _ ?_) (hP _))
  funext i x
  by_cases hx : x ∈ bondsOf (D.toSeqDom.ef ⁻¹' Ω) i
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx, cutSource,
      Pi.one_apply, Complex.ofReal_one, one_smul, proj_add, proj_smul]
    by_cases h : θ i x = 1
    · simp [h]
    · rw [← hJ i x hx h, ← add_smul, add_sub_cancel, one_smul]
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx]

/-- **`lem:cut-source`, `eq:cut-source-identity`** (Core), for two sequences of domains: `D` (in the
Core the sequence of the label) with the Dirichlet domain `Ω`, and `D'` (the outer part of the cut
sequence) with the Dirichlet domain `Ω'`, at one configuration `U`, with their pair data (the
operators of `D'` which occur do not read the current `J'` of its pair).  Let `J₁` annihilate the
forms `A` supported in `Ω'` with `Q_cA = 0`, and let `H_c` be the lift `H₀` of `D'`.  Then
`G̃J = G̃(θJ + (1 - θ)Q_c^*θ₁H_c^*J₁)` for functions `θ`, `θ₁` such that
* a bond of `Ω` with `θ ≠ 1` is a bond of `Ω'`, and `J = J₁` there;
* a bond of a layer `j` of `D'` with `θ₁ ≠ 1` has no end in `Ω_{j+1}` of `D`, and `θ` vanishes in
  and between its blocks. -/
theorem retainedSecondProjectedGreen_cutSource
    (hData : RetainedNestedDirichletPairData (S := D.toSeqDom) hG Ω U J)
    (hWide : D.toSeqDom.IsWide Ω) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hData' : RetainedNestedDirichletPairData (S := D'.toSeqDom) hG Ω' U J')
    (hWide' : D'.toSeqDom.IsWide Ω') (hRM' : 2 * S.L ≤ R' * S.L ^ e')
    (hJ₁ : ∀ A : Form1 N (SequenceAverages.N0 D'.toSeqDom),
      piF1 hG (D'.toSeqDom.ef ⁻¹' Ω') A = A →
      Qseq D'.toSeqDom (fun _ ↦ True) logM U A = 0 → pairForm1 (aC D'.toSeqDom) J₁ A = 0)
    (hθ : ∀ i x, x ∈ bondsOf (D.toSeqDom.ef ⁻¹' Ω) i → θ i x ≠ 1 →
      x ∈ bondsOf (D'.toSeqDom.ef ⁻¹' Ω') i ∧ J i x = J₁ i x)
    (hθ₁ : ∀ c, θ₁ c ≠ 1 → HasNoEndAbove D.toSeqDom c.1 ∧
      ∀ i x, (D'.toSeqDom.ef x, i) ∈ D'.toSeqDom.Bc c.1.1 c.1.2.1 c.1.2.2 → θ i x = 0) :
    retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J J =
      retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J
        (cutSource D'.toSeqDom U θ θ₁ J
          (retainedNestedLayerTranspose (dirichletH0 (S := D'.toSeqDom) hG Ω' U) J₁)) := by
  refine retainedSecondProjectedGreen_cutSource_of_eq hData hWide hRM (fun i x hx hθx ↦ ?_) hθ₁
  obtain ⟨hx', hJx⟩ := hθ i x hx hθx
  have h := congrFun (congrFun (piF1_eq_piF1_QseqStar_transpose (S := D'.toSeqDom) hData'.base
    hData'.baseLayer hData'.vectorAverage hWide' hRM' hJ₁) i) x
  simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact (congrArg (piProj hG) hJx).trans ((Set.indicator_of_mem hx' _).symm.trans
    (h.trans (Set.indicator_of_mem hx' _)))

end WilsonLoop.DomainSeq

end CoreLean
