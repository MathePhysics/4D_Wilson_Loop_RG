module

public import CoreLean.WilsonLoop.Core.BondLiftAdjoint
public import CoreLean.WilsonLoop.Core.LocalAverages

/-!
# The lift of a datum on a bond reads the configuration on the blocks of the bond

The lift `I_c` of Core `def:chain-fields` is formed at the successive averages of a configuration
`U`.  This file proves that it reads `U` on the bonds in and between the two blocks of `c` only, and
that its adjoint `I_c^*J` reads `U` and `J` on these bonds only.  With this the source
`eq:cut-source` at a pair given on a part of the lattice does not depend on the continuation of the
pair.

## Main statements

* `CoreLean.MultiscaleAverages.compLift_congr`: the locality of the composite lift.
* `CoreLean.SequenceOperators.bondLift_congr`: `I_c` depends on `U` in and between the blocks of
  `c` only; `CoreLean.SequenceOperators.bondLiftAdjoint_congr`: so does `I_c^*J`, on `U` and `J`.
* `CoreLean.SequenceOperators.QseqStar_apply_congr_data`: what `Q^*μ` at a bond reads of `μ`.

## References

* Core `def:chain-fields`, `eq:cut-source`, `lem:average`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RelativeAverage RegularAverages BoxGeometry LatticeKappa AverageHolo
open scoped Matrix.Norms.L2Operator

namespace MultiscaleAverages

variable {h m k : ℕ}

/-- **The composite lift is local in the configuration**: for a family `P` of bonds of the levels as
in `of_compLift_apply_ne_zero`, it depends on the averages of `U` in the boxes of the bonds of `P`
only. -/
theorem compLift_congr {U U' : Config N (nn h m k 0)}
    {P : ∀ l, Fin 4 → Site (nn h m k l) → Prop} : ∀ {j : ℕ}, j ≤ k →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ z, Bm (up h m k l y) h z →
      Bm (up h m k l (y + unit _ κ)) h (z + unit _ κ) → P l κ z) →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ ν z, BoxBond (up h m k l y) h κ ν z →
      Mpow h m k (fun _ ↦ True) logM U l ν z = Mpow h m k (fun _ ↦ True) logM U' l ν z) →
    ∀ {C : Form1 N (nn h m k j)}, (∀ κ y, C κ y ≠ 0 → P j κ y) →
      compLift h m k U j C = compLift h m k U' j C
  | 0, _, _, _, _, _ => rfl
  | j + 1, hj, hP, hU, C, hC => by
    have hs : stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j) C =
        stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U' j) C := by
      rw [stepLift_apply, stepLift_apply]
      refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h0 : C κ y = 0
      · rw [h0, map_zero, map_zero]
      · rw [faceLift_congr (four_mul_add_two_le_nn h m k j (by omega))
          (hU j (by omega) κ y (hC κ y h0))]
    rw [compLift_succ, compLift_succ, LinearMap.comp_apply, LinearMap.comp_apply, hs]
    refine compLift_congr (P := P) (j := j) (by omega) (fun l hl ↦ hP l (by omega))
      (fun l hl ↦ hU l (by omega)) fun κ y hy ↦ ?_
    obtain ⟨y', h0, hm, hp⟩ := exists_of_stepLift_apply_ne_zero (by omega) hy
    exact hP j (by omega) κ y' (hC κ y' h0) y hm hp

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit WalkLocal ConcretePairing PairConcrete
  BlockFormDirichlet RetainedVariational RetainedInteriorStraddling

variable {S : SeqDom}

/-- The block of order `0` of a site contains the site. -/
theorem mem_blockN_zero (x : Site (SequenceAverages.N0 S)) : x ∈ blockN S 0 x := by
  change dist (S.ef x) (S.ef x) ≤ _
  rw [dist_self]
  exact (half_pos (Lattices.sp_pos S.Lpos 0)).le

/-- The block of a point in the box of a bond `(y, y + e_κ)` of `T^{(l+1)}` lies in the two blocks
of the bond. -/
theorem blockN_subset_of_bm_or_bp {l : ℕ} (hl : l < S.k) {κ : Fin 4}
    {y : Site (nn (hS S) S.mT S.k (l + 1))} {z : Site (nn (hS S) S.mT S.k l)}
    (hz : Bm (up (hS S) S.mT S.k l y) (hS S) z ∨ Bp (up (hS S) S.mT S.k l y) (hS S) κ z) :
    blockN S l z ⊆ blockN S (l + 1) y ∪ blockN S (l + 1) (y + unit _ κ) := by
  rcases hz with hz | hz
  · exact (blockN_subset_blockN_of_mem_regB S hl
      ⟨_, hz, (StraightExtension.ofs_rep _ _ _).symm⟩).trans Set.subset_union_left
  · exact (blockN_subset_blockN_of_mem_regB S hl
      ⟨_, (bp_up_iff hl).1 hz, (StraightExtension.ofs_rep _ _ _).symm⟩).trans Set.subset_union_right

/-- **The averages in a set of sites**: two configurations which agree on the bonds of a set `Q` of
fine sites have the same average at a bond with both blocks in `Q` (Core `lem:average`(ii)). -/
theorem Mpow_congr_of_blockN_subset {Q : Set (Site (SequenceAverages.N0 S))}
    {U U' : Config N (SequenceAverages.N0 S)}
    (hU : ∀ i x, x ∈ Q → x + unit _ i ∈ Q → U i x = U' i x) : ∀ {l : ℕ}, l ≤ S.k →
    ∀ {κ : Fin 4} {y : Site (nn (hS S) S.mT S.k l)}, blockN S l y ⊆ Q →
      blockN S l (y + unit _ κ) ⊆ Q →
      Mpow (hS S) S.mT S.k (fun _ ↦ True) logM U l κ y =
        Mpow (hS S) S.mT S.k (fun _ ↦ True) logM U' l κ y
  | 0, _, κ, y, hy, hy' => hU κ y (hy (mem_blockN_zero y)) (hy' (mem_blockN_zero _))
  | l + 1, hl, κ, y, hy, hy' => by
    have hlk : l < S.k := hl
    have key {z : Site (nn (hS S) S.mT S.k l)} (hz : Bm (up (hS S) S.mT S.k l y) (hS S) z ∨
        Bp (up (hS S) S.mT S.k l y) (hS S) κ z) : blockN S l z ⊆ Q :=
      (blockN_subset_of_bm_or_bp hlk hz).trans (Set.union_subset hy hy')
    change Mcfg (hS S) S.mT S.k (fun _ ↦ True) logM l
        (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM U l) κ y =
      Mcfg (hS S) S.mT S.k (fun _ ↦ True) logM l
        (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM U' l) κ y
    rw [Mcfg_LogM, Mcfg_LogM]
    exact avgM_local (four_mul_add_two_le_nn _ _ _ _ hlk) fun ν z h1 h2 ↦
      Mpow_congr_of_blockN_subset hU hlk.le (key h1) (key h2)

/-- **The lift `I_c` reads the configuration on the bonds in and between the blocks of `c` only**
(Core `def:chain-fields`). -/
theorem bondLift_congr {U U' : Config N (SequenceAverages.N0 S)} {c : LBond S}
    (hU : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → U i x = U' i x) :
    bondLift S U c = bondLift S U' c := by
  have hc := levelPoint_crd S c.2.1 c.2.2.1
  refine LinearMap.ext fun Z ↦ compLift_congr (P := IsFaceBond S c) c.2.1
    (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz') (fun l hl κ y hy ν z hz ↦ ?_)
    fun κ y hy ↦ isFaceBond_of_bondSingle_ne_zero (Z := Z) c hy
  have hlk : l < S.k := hl.trans_le c.2.1
  have key {z : Site (nn (hS S) S.mT S.k l)} (hz : Bm (up (hS S) S.mT S.k l y) (hS S) z ∨
      Bp (up (hS S) S.mT S.k l y) (hS S) κ z) :
      blockN S l z ⊆ S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 :=
    (blockN_subset_of_bm_or_bp hlk hz).trans (Set.union_subset
      (hy.2.1.trans fun x hx ↦ .inl ((S.ef_mem_Δy_iff_mem_blockN hc x).2 hx))
      (hy.2.2.1.trans fun x hx ↦ .inr ((S.ef_mem_Δy_iff_mem_blockN
        (by rw [levelPoint_step S c.2.1, hc, SFBounds.bend_eq_step]) x).2 hx)))
  exact Mpow_congr_of_blockN_subset
    (fun i x hx hx' ↦ hU i x ⟨hx, by rw [← SFBounds.ef_add_unit]; exact hx'⟩) hlk.le
    (key hz.1) (key hz.2)

/-- **`Q^*μ` at a bond `b` reads `μ` at the bonds `c` of the layers with `b` in or between their
blocks.** -/
theorem QseqStar_apply_congr_data [NeZero N] {U : Config N (SequenceAverages.N0 S)}
    {μ μ' : LBond S → Mat} {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ c, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → μ c = μ' c) :
    QseqStar S (fun _ ↦ True) logM U μ i x = QseqStar S (fun _ ↦ True) logM U μ' i x := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← Pi.sub_apply, ← map_sub]
  exact QseqStar_apply_eq_zero fun c hc hx ↦ hc (sub_eq_zero.2 (h c hx))

/-- **The adjoint `I_c^*J` reads the configuration and `J` on the bonds in and between the blocks of
`c` only** (Core `eq:cut-source`). -/
theorem bondLiftAdjoint_congr [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {U U' : Config N (SequenceAverages.N0 S)} {J J' : Form1 N (SequenceAverages.N0 S)}
    {c : LBond S} (hU : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → U i x = U' i x)
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → J i x = J' i x) :
    bondLiftAdjoint hG U J c = bondLiftAdjoint hG U' J' c := by
  have hac : ((c.ac ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (LBond.ac_pos c) 4).ne'
  have hself (W : Config N (SequenceAverages.N0 S)) (I : Form1 N (SequenceAverages.N0 S)) :
      bondLiftAdjoint hG W I c = piProj hG (bondLiftAdjoint hG W I c) :=
    (RelativeAverage.piProj_self hG (bondLiftAdjoint_mem_lieC hG I c)).symm
  refine WalkFamilies.eq_of_ntr_mul fun Z ↦ ?_
  rw [ntr_mul_comm Z, ntr_mul_comm Z, hself U, hself U', CriticalSequence.ntr_proj_symm,
    CriticalSequence.ntr_proj_symm]
  have hZ : piProj hG Z ∈ G.lieC := proj_mem hG Z
  refine mul_left_cancel₀ hac ?_
  rw [← pairForm1_bondLift hG J c hZ, ← pairForm1_bondLift hG J' c hZ,
    pairForm1_bondLift_congr _ hJ, bondLift_congr hU]

end SequenceOperators

end CoreLean
