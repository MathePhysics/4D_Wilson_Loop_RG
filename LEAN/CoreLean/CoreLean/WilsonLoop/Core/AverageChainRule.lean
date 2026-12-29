module

public import CoreLean.WilsonLoop.Core.FirstFixedPoint
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Core.SequenceLayerSlopes

/-!
# The averages of a coarser sequence of domains

Let `{Ω_i}` and `{Ω''_i}` be sequences of domains on one torus and `Q`, `Q''` their averages at
one configuration `U` (Core `def:operators`(i)).  Where the second sequence is coarser than the
first, `Ω_i ⊆ Ω''_i`, its averages are averages of those of the first
(Core `lem:average-chain-rule`): for a bond `c` of the layer `i` of the second sequence,
`(Q''A)(c) = 𝔐_c(QA)`, where `𝔐_c` reads the data of the first sequence on the bonds of its
layers in or between the two blocks of `c`.  So `Q''^*μ` lies in the range of `Q^*`, and the
operator `G̃` (Core `eq:second-operators`) of the first sequence vanishes on it.

## Main definitions

* `SequenceAverages.blockBonds`: the bonds of the layers in or between the blocks `B^m(x_±)` of a
  bond of `T^{(m)}`.

## Main statements

* `SequenceAverages.Qcomp_eq_of_Qseq_eq`: the composite average at a bond of `T^{(m)}` with no
  end in `Ω_{m+1}` is determined by the data `QA` on its `blockBonds`.
* `SequenceAverages.exists_linearMap_Qcomp`: it is a linear function of these data.
* `DomainSeq.exists_linearMap_Qseq`: the map `𝔐_c`.
* `DomainSeq.QseqStar_mem_range`: `Q''^*μ` lies in the range of `Q^*`.
* `WalkLocal.Qseq_retainedSecondProjectedGreen`, `WalkLocal.pairForm1_retainedSecondProjectedGreen`:
  `QG̃ = 0`, and `G̃` is symmetric.
* `DomainSeq.retainedSecondProjectedGreen_QseqStar`: `G̃Q''^* = 0`.

## Implementation notes

* Nothing is assumed of `U`: at a configuration where a logarithm of the averages is not defined
  the linear averages have their values by convention, and the identities still hold.
* The inclusion `Ω_{i+1} ⊆ Ω''_{i+1}` enters only through the bond `c`, which has no end in
  `Ω''_{i+1}`.  The statements ask for this at the bond, or on the support of `μ`: two sequences
  which are comparable only in a part of the torus are compared there.
* `G̃Q''^* = 0` follows from `QG̃ = 0`: then `Q''G̃ = 0` by the chain rule, and `G̃` is symmetric.
  So nothing has to be said of the values of `𝔐_c^*μ` in the Lie algebra.

## References

* Core `lem:average-chain-rule`, `def:operators`(i), `eq:layers`, `eq:second-operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SeqDom SequenceIndex MultiscaleAverages LatticePaths AxialReference RetainedGauge
  RelativeAverage LocalLevels ConcretePairing

namespace MultiscaleAverages

-- TODO(move): next to `exists_inM_ofs_up_add_single`, in `Core/SequenceBlockMeanOne.lean`.
/-- **The sites of the box of an average**: a site of `T^{(j)}` in the blocks of the ends of the
bond `(y, y + e_μ)` of `T^{(j+1)}` is `Ly + d` or `L(y + e_μ) + d` with `|d|_∞ ≤ h`. -/
theorem exists_inM_of_inBoxB {h m k j : ℕ} (hj : j < k) {y : Site (nn h m k (j + 1))} {μ : Fin 4}
    {z : Site (nn h m k j)} (hz : InBoxB (up h m k j y) h μ z) :
    ∃ d, InM h d ∧ (z = ofs (up h m k j y) d ∨ z = ofs (up h m k j (y + unit _ μ)) d) := by
  obtain hz | hz := hz
  · exact ⟨_, hz, Or.inl (StraightExtension.ofs_rep _ _ _).symm⟩
  · obtain ⟨d', hd', e⟩ := exists_inM_ofs_up_add_single hj y μ
      (d := rep (up h m k j y) h z - Pi.single μ ((2 * h + 1 : ℕ) : ℤ)) (fun σ ↦ by
        have := hz σ
        by_cases hσ : σ = μ
        · subst hσ
          simp only [Pi.sub_apply, Pi.single_eq_same]
          push_cast
          have := this.2 rfl
          omega
        · simpa [Pi.single_eq_of_ne hσ] using this.1 hσ) le_rfl
    rw [sub_add_cancel, StraightExtension.ofs_rep] at e
    exact ⟨d', hd', e⟩

end MultiscaleAverages

namespace SequenceAverages

variable (S : SeqDom)

-- TODO(move): the lemmas of this section are general facts on upstream's `Qseq`; next to
-- `SequenceAverages.QseqStar_spec`, in `SequenceAverages`.
/-- **The bonds of the layers in or between the blocks of a bond**: the bonds of the layers of the
sequence with both ends in the blocks `B^m(x) ∪ B^m(x + e_μ)` of the bond `(x, x + e_μ)` of
`T^{(m)}` (Core `lem:average-chain-rule`). -/
def blockBonds {m : ℕ} (x : Site (nn (hS S) S.mT S.k m)) (μ : Fin 4) : Set (LBond S) :=
  {q | q.1.2.1 ∈ S.blocks m (levelPoint S m x) μ ∧
    S.bend q.1.1 q.1.2.1 q.1.2.2 ∈ S.blocks m (levelPoint S m x) μ}

variable {S} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- The bonds of the layers in the blocks of a bond of the box of an average lie in the blocks of
the bond of the average. -/
theorem blockBonds_subset_of_boxBond {m : ℕ} (hm : m < S.k)
    {x : Site (nn (hS S) S.mT S.k (m + 1))} {μ ρ : Fin 4} {z : Site (nn (hS S) S.mT S.k m)}
    (hz : BoxBond (up (hS S) S.mT S.k m x) (hS S) μ ρ z) :
    blockBonds S z ρ ⊆ blockBonds S x μ := by
  have hx := RetainedInteriorStraddling.levelPoint_step S (Nat.succ_le_of_lt hm) x μ
  have hz₀ := RetainedInteriorStraddling.levelPoint_step S hm.le z ρ
  rw [← SFBounds.bend_eq_step] at hx hz₀
  have key {w : Site (nn (hS S) S.mT S.k m)} (hw : InBoxB (up (hS S) S.mT S.k m x) (hS S) μ w) :
      S.Δy (m, levelPoint S m w) ⊆ S.blocks (m + 1) (levelPoint S (m + 1) x) μ := by
    intro t ht
    rw [S.mem_Δy] at ht
    obtain ⟨d, hd, rfl | rfl⟩ := exists_inM_of_inBoxB hm hw
    · exact Or.inl (S.mem_Δy.2 ⟨child_cell_subset S hm x d hd ht.1, ht.2⟩)
    · refine Or.inr (S.mem_Δy.2 ⟨?_, ht.2⟩)
      rw [← hx]
      exact child_cell_subset S hm _ d hd ht.1
  have hsub : S.blocks m (levelPoint S m z) ρ ⊆ S.blocks (m + 1) (levelPoint S (m + 1) x) μ :=
    Set.union_subset (key hz.1) (hz₀ ▸ key hz.2)
  exact fun q hq ↦ ⟨hsub hq.1, hsub hq.2⟩

/-- **The averages are determined by the data of the sequence**: at a bond `(x, x + e_μ)` of
`T^{(m)}` with no end in `Ω_{m+1}` the composite average `Q_m(U)A` depends on the `1`-form `A` only
through the data `QA` of the sequence on the bonds of the layers in or between the blocks of the
bond (the induction in the proof of Core `lem:average-chain-rule`). -/
theorem Qcomp_eq_of_Qseq_eq {U : Config N (SequenceAverages.N0 S)}
    {A B : Form1 N (SequenceAverages.N0 S)} {m : ℕ} (hm : m ≤ S.k)
    {x : Site (nn (hS S) S.mT S.k m)} {μ : Fin 4} (hx : levelPoint S m x ∉ S.Ω (m + 1))
    (hx' : levelPoint S m (x + unit _ μ) ∉ S.Ω (m + 1))
    (hAB : ∀ q ∈ blockBonds S x μ, Qseq S inN log U A q = Qseq S inN log U B q) :
    Qcomp (hS S) S.mT S.k inN log U m A μ x = Qcomp (hS S) S.mT S.k inN log U m B μ x := by
  classical
  -- a bond with an end in `Ω_m` is a bond of the layer `m`
  have layer {m : ℕ} (hm : m ≤ S.k) {x : Site (nn (hS S) S.mT S.k m)} {μ : Fin 4}
      (hx : levelPoint S m x ∉ S.Ω (m + 1)) (hx' : levelPoint S m (x + unit _ μ) ∉ S.Ω (m + 1))
      (hin : levelPoint S m x ∈ S.Ω m ∨ levelPoint S m (x + unit _ μ) ∈ S.Ω m)
      (hAB : ∀ q ∈ blockBonds S x μ, Qseq S inN log U A q = Qseq S inN log U B q) :
      Qcomp (hS S) S.mT S.k inN log U m A μ x = Qcomp (hS S) S.mT S.k inN log U m B μ x := by
    have hself {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL m) : y ∈ S.Δy (m, y) := by
      refine S.mem_Δy.2 ⟨?_, SFBounds.T_zero_of_mem S hy⟩
      rw [Δ, mem_cell, sub_self, norm_zero]
      exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)
    have hstep := RetainedInteriorStraddling.levelPoint_step S hm x μ
    rw [← SFBounds.bend_eq_step] at hstep
    have h := hAB ⟨_, isLayerBond_levelPoint S hm hx hx' hin⟩
      ⟨Or.inl (hself (levelPoint_mem_lattice S hm x)),
        Or.inr (hself (hstep ▸ levelPoint_mem_lattice S hm _))⟩
    change Qcomp _ _ _ inN log U m A μ (crd S m (levelPoint S m x)) =
      Qcomp _ _ _ inN log U m B μ (crd S m (levelPoint S m x)) at h
    rwa [RetainedInteriorStraddling.levelCoordinates S hm] at h
  induction m generalizing μ with
  | zero => exact layer hm hx hx' (Or.inl (by rw [S.Ω_zero]; trivial)) hAB
  | succ m ih =>
    by_cases hin : levelPoint S (m + 1) x ∈ S.Ω (m + 1) ∨
        levelPoint S (m + 1) (x + unit _ μ) ∈ S.Ω (m + 1)
    · exact layer hm hx hx' hin hAB
    rw [not_or] at hin
    -- the sites of the box lie outside `Ω_{m+1}`
    have out {w : Site (nn (hS S) S.mT S.k m)}
        (hw : InBoxB (up (hS S) S.mT S.k m x) (hS S) μ w) : levelPoint S m w ∉ S.Ω (m + 1) := by
      obtain ⟨d, hd, rfl | rfl⟩ := exists_inM_of_inBoxB hm hw
      · exact fun h ↦ hin.1 ((levelPoint_ofs_up_mem_Ω_succ_iff S hm x hd).1 h)
      · exact fun h ↦ hin.2 ((levelPoint_ofs_up_mem_Ω_succ_iff S hm _ hd).1 h)
    have hn := four_mul_add_two_le_nn (hS S) S.mT S.k m hm
    simp only [Qcomp_succ, LinearMap.comp_apply, Qstep_apply]
    rw [Qlin_restrict hn, Qlin_restrict hn _ (Qcomp (hS S) S.mT S.k inN log U m B)]
    congr 1
    funext ρ z
    by_cases hz : BoxBond (up (hS S) S.mT S.k m x) (hS S) μ ρ z
    · rw [restrictF_box_apply _ hz, restrictF_box_apply _ hz]
      exact ih (by omega) (out hz.1) (out hz.2) fun q hq ↦
        hAB q (blockBonds_subset_of_boxBond hm hz hq)
    · rw [restrictF_box_apply' _ hz, restrictF_box_apply' _ hz]

/-- **The averages are averages of the data of the sequence**: at a bond `(x, x + e_μ)` of
`T^{(m)}` with no end in `Ω_{m+1}` the composite average `Q_m(U)A` is a linear function of the data
`QA` on the bonds of the layers in or between the blocks of the bond. -/
theorem exists_linearMap_Qcomp (U : Config N (SequenceAverages.N0 S)) {m : ℕ} (hm : m ≤ S.k)
    {x : Site (nn (hS S) S.mT S.k m)} {μ : Fin 4} (hx : levelPoint S m x ∉ S.Ω (m + 1))
    (hx' : levelPoint S m (x + unit _ μ) ∉ S.Ω (m + 1)) :
    ∃ M : (blockBonds S x μ → Mat) →ₗ[ℂ] Mat, ∀ A : Form1 N (SequenceAverages.N0 S),
      Qcomp (hS S) S.mT S.k inN log U m A μ x = M fun q ↦ Qseq S inN log U A q := by
  let f : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Mat :=
    LinearMap.proj x ∘ₗ LinearMap.proj μ ∘ₗ Qcomp (hS S) S.mT S.k inN log U m
  let g : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] (blockBonds S x μ → Mat) :=
    LinearMap.pi fun q ↦ LinearMap.proj q.1 ∘ₗ Qseq S inN log U
  have hker : LinearMap.ker g ≤ LinearMap.ker f := fun A hA ↦ by
    have h := Qcomp_eq_of_Qseq_eq (U := U) (B := 0) hm hx hx' fun q hq ↦
      (congrFun (LinearMap.mem_ker.mp hA) ⟨q, hq⟩).trans (by simp)
    simpa [f] using h
  obtain ⟨M, hM⟩ := (LinearMap.exists_extend
    ((LinearMap.ker g).liftQ f hker ∘ₗ g.quotKerEquivRange.symm.toLinearMap))
  refine ⟨M, fun A ↦ ?_⟩
  have h := LinearMap.congr_fun hM (g.quotKerEquivRange ((LinearMap.ker g).mkQ A))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- **The range of `Q^*` is the annihilator of the kernel of `Q`**: a `1`-form orthogonal to the
forms with zero data is `Q^*ν` for a function `ν` on the bonds of the layers. -/
theorem exists_QseqStar_eq {U : Config N (SequenceAverages.N0 S)}
    {J : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ A, Qseq S inN log U A = 0 → pairForm1 (PairConcrete.aC S) J A = 0) :
    ∃ ν, QseqStar S inN log U ν = J := by
  obtain ⟨ν, hν⟩ := CriticalTheorem.mem_range_transpose (pairForm1 (PairConcrete.aC S))
    (pairLB S N) (pairForm1_nondegenerate (a0_pos S)) (pairLB_nondegenerate S N)
    (Qseq S inN log U) (QseqStar S inN log U) (QseqStar_spec S inN log U) J hJ
  exact ⟨ν, hν.symm⟩

end SequenceAverages

namespace SequenceIndex

-- TODO(move): next to upstream's `SequenceIndex.IsLayerBond`, in `SequenceIndex`.
/-- A bond `(y, y + a_je_μ)`, given with its scale `j`, has no end in the domain `Ω_{j+1}` of the
sequence.  The bonds of the layers of a coarser sequence are such bonds
(`WilsonLoop.DomainSeq.hasNoEndAbove_of_subset`). -/
def HasNoEndAbove (S : SeqDom) (q : ℕ × Tor (ellT S.L S.mT) × Fin 4) : Prop :=
  q.2.1 ∉ S.Ω (q.1 + 1) ∧ q.2.1 + step S q.1 q.2.2 ∉ S.Ω (q.1 + 1)

end SequenceIndex

namespace WalkLocal

open SequenceAverages SequenceOperators BlockFormDirichlet PairConcrete CompressedInverse SFBounds
  RetainedVariational
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)}

local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

-- TODO(move): the lemmas of this section are facts on upstream's operator `G̃`; next to
-- `retainedNestedConstrainedResponse`, in `RetainedNestedDirichlet`.
/-- `G̃f` is the constrained response to the source `f` with the data zero. -/
theorem retainedSecondProjectedGreen_apply_eq_response (f : Form1 N (SequenceAverages.N0 S)) :
    retainedSecondProjectedGreen hG Ω U J f =
      retainedNestedConstrainedResponse hG Ω U (dirichletGcOperator hG Ω U J) 0 f := by
  simp only [retainedNestedConstrainedResponse, zero_sub, map_neg, ← sub_eq_add_neg]
  rfl

/-- **`QG̃ = 0`** for the operator `G̃` of a wide domain (Core `eq:second-operators`,
`thm:landau-operators`(iv)): the data vanish on the retained rows by the projection in `G̃`, and on
the others since `G̃f` is supported in the domain. -/
theorem Qseq_retainedSecondProjectedGreen (hData : RetainedNestedDirichletPairData hG Ω U J)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (f : Form1 N (SequenceAverages.N0 S)) :
    Qseq S (fun _ ↦ True) logM U (retainedSecondProjectedGreen hG Ω U J f) = 0 := by
  have h := retained_nested_response_equations hG Ω U (dirichletGcOperator hG Ω U J) 0 f
    hData.second hData.secondLayer hData.vectorAverage
  rw [← retainedSecondProjectedGreen_apply_eq_response] at h
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · exact (h.2.1 ⟨c, hc⟩).trans
      (RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem)
  · exact retained_landau_Qseq_zero_off_layer hG Ω hRM
      (retained_landau_wide_domain_conditions Ω hWide).1 U _ h.1 c hc

/-- **`G̃` is symmetric** for the pairing of the `1`-forms (Core `eq:second-operators`). -/
theorem pairForm1_retainedSecondProjectedGreen (hData : RetainedNestedDirichletPairData hG Ω U J)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    ⟪retainedSecondProjectedGreen hG Ω U J A, B⟫ =
      ⟪A, retainedSecondProjectedGreen hG Ω U J B⟫ := by
  have h (f : Form1 N (SequenceAverages.N0 S)) :=
    retained_nested_response_equations hG Ω U (dirichletGcOperator hG Ω U J) 0 f
      hData.second hData.secondLayer hData.vectorAverage
  have hpair {f Y : Form1 N (SequenceAverages.N0 S)} :=
    pair_retainedNestedConstrainedResponse (hG := hG) (Ω := Ω) (U := U) (μ := 0) (f := f) (Y := Y)
      hData.second hData.secondLayer hData.vectorAverage
  simp only [← retainedSecondProjectedGreen_apply_eq_response] at h hpair
  have hzero (f : Form1 N (SequenceAverages.N0 S)) (c : retainedLayerBonds S Ω) :
      Qseq S (fun _ ↦ True) logM U (retainedSecondProjectedGreen hG Ω U J f) c.val = 0 :=
    ((h f).2.1 c).trans (RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem)
  have hsymm : ⟪dirichletGcOperator hG Ω U J (retainedSecondProjectedGreen hG Ω U J B),
        retainedSecondProjectedGreen hG Ω U J A⟫ =
      ⟪retainedSecondProjectedGreen hG Ω U J B,
        dirichletGcOperator hG Ω U J (retainedSecondProjectedGreen hG Ω U J A)⟫ := by
    simp only [dirichletGcOperator, LinearMap.sub_apply, map_sub]
    rw [DAD_symm S hG ⟨fun _ ↦ True, logM, U, J, 1, S.ef ⁻¹' Ω⟩ hData.base.1 hData.base.2.1 _ _
      (h B).1 (h A).1, dirichletDelta2, symOp_symm (pairForm1_symm _)]
  rw [← hpair (h A).1 (hzero A), pairForm1_symm, hsymm, hpair (h B).1 (hzero B), pairForm1_symm]

end WalkLocal

namespace WilsonLoop.DomainSeq

open SequenceAverages BlockFormDirichlet PairConcrete SequenceOperators WalkLocal

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- A bond of a layer of a coarser sequence has no end in the next domain of the finer one:
`Ω_{i+1} ⊆ Ω''_{i+1}` (Core `lem:average-chain-rule`). -/
theorem hasNoEndAbove_of_subset (hD : ∀ i, D.Ω i ⊆ D'.Ω i) (c : LBond D'.toSeqDom) :
    HasNoEndAbove D.toSeqDom c.1 :=
  ⟨fun h ↦ c.2.2.2.2.1 (Scales.toTorus_mono (hD _) h),
    fun h ↦ c.2.2.2.2.2 (Scales.toTorus_mono (hD _) h)⟩

/-- **The averages of a coarser sequence are averages of those of the finer one**
(Core `lem:average-chain-rule`): for a bond `c` of the layer `i` of the sequence `D'` which has no
end in the domain `Ω_{i+1}` of `D` (always if `Ω_{i+1} ⊆ Ω''_{i+1}`, `hasNoEndAbove_of_subset`)
there is a linear map `𝔐_c` of the functions on the bonds of the layers of `D` in or between the
blocks of `c` with `(Q''A)(c) = 𝔐_c(QA)` for every `1`-form `A`.  The forms and the data are
matrix valued; where `Q''A` has values in `𝔤ᶜ`, so has `𝔐_c(QA)`. -/
theorem exists_linearMap_Qseq (U : Config N (SequenceAverages.N0 D.toSeqDom))
    (c : LBond D'.toSeqDom)
    (hc : HasNoEndAbove D.toSeqDom c.1) :
    ∃ M : (blockBonds D.toSeqDom (m := c.1.1) (crd D.toSeqDom c.1.1 c.1.2.1) c.1.2.2 → Mat) →ₗ[ℂ]
        Mat, ∀ A : Form1 N (SequenceAverages.N0 D.toSeqDom),
      Qseq D'.toSeqDom inN log U A c = M fun q ↦ Qseq D.toSeqDom inN log U A q := by
  have hk : c.1.1 ≤ D.toSeqDom.k := c.2.1
  have hp : levelPoint D.toSeqDom c.1.1 (crd D.toSeqDom c.1.1 c.1.2.1) = c.1.2.1 :=
    levelPoint_crd D.toSeqDom hk c.2.2.1
  refine exists_linearMap_Qcomp U hk (by rw [hp]; exact hc.1) ?_
  rw [RetainedInteriorStraddling.levelPoint_step D.toSeqDom hk, hp]
  exact hc.2

/-- A `1`-form whose data vanish for the finer sequence has the data zero for the coarser one. -/
theorem Qseq_eq_zero_of_Qseq_eq_zero {U : Config N (SequenceAverages.N0 D.toSeqDom)}
    {A : Form1 N (SequenceAverages.N0 D.toSeqDom)} (hA : Qseq D.toSeqDom inN log U A = 0)
    (c : LBond D'.toSeqDom)
    (hc : HasNoEndAbove D.toSeqDom c.1) : Qseq D'.toSeqDom inN log U A c = 0 := by
  obtain ⟨M, hM⟩ := exists_linearMap_Qseq (inN := inN) (log := log) U c hc
  rw [hM, hA]
  exact map_zero M

/-- A `1`-form whose data vanish for the finer sequence is orthogonal to `Q''^*μ`. -/
theorem pairForm1_QseqStar_eq_zero {U : Config N (SequenceAverages.N0 D.toSeqDom)}
    {A : Form1 N (SequenceAverages.N0 D.toSeqDom)} (hA : Qseq D.toSeqDom inN log U A = 0)
    {μ : LBond D'.toSeqDom → Mat} (hμ : ∀ c, μ c ≠ 0 → HasNoEndAbove D.toSeqDom c.1) :
    pairForm1 (aC D.toSeqDom) (QseqStar D'.toSeqDom inN log U μ) A = 0 := by
  refine (QseqStar_spec D'.toSeqDom inN log U μ A).trans <|
    (wpair_apply _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
  by_cases h : μ c = 0
  · simp [h, ntr]
  · simp [Qseq_eq_zero_of_Qseq_eq_zero hA c (hμ c h), ntr]

/-- **`Q''^*μ` lies in the range of `Q^*`** (Core `lem:average-chain-rule`): for a function `μ` on
the bonds of the layers of the coarser sequence. -/
theorem QseqStar_mem_range (U : Config N (SequenceAverages.N0 D.toSeqDom))
    {μ : LBond D'.toSeqDom → Mat}
    (hμ : ∀ c, μ c ≠ 0 → HasNoEndAbove D.toSeqDom c.1) :
    ∃ ν, QseqStar D.toSeqDom inN log U ν = QseqStar D'.toSeqDom inN log U μ :=
  exists_QseqStar_eq (S := D.toSeqDom) fun _ hA ↦
    pairForm1_QseqStar_eq_zero (D := D) (D' := D') hA hμ

/-- **`G̃Q''^* = 0`** (Core `lem:average-chain-rule`): the operator `G̃` of the finer sequence, on a
wide domain, vanishes on `Q''^*μ`, for the averages `Q''` of the coarser sequence at the same
configuration. -/
theorem retainedSecondProjectedGreen_QseqStar [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 D.toSeqDom)}
    {J : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (hData : RetainedNestedDirichletPairData (S := D.toSeqDom) hG Ω U J)
    (hWide : D.toSeqDom.IsWide Ω) (hRM : 2 * S.L ≤ R * S.L ^ e) {μ : LBond D'.toSeqDom → Mat}
    (hμ : ∀ c, μ c ≠ 0 → HasNoEndAbove D.toSeqDom c.1) :
    retainedSecondProjectedGreen (S := D.toSeqDom) hG Ω U J
      (QseqStar D'.toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U μ) = 0 := by
  refine (pairForm1_nondegenerate (a0_pos D.toSeqDom)).1 _ fun A ↦ ?_
  exact (pairForm1_retainedSecondProjectedGreen (S := D.toSeqDom) hData _ A).trans <|
    pairForm1_QseqStar_eq_zero (D := D) (D' := D')
      (Qseq_retainedSecondProjectedGreen hData hWide hRM A) hμ

end WilsonLoop.DomainSeq

end CoreLean
