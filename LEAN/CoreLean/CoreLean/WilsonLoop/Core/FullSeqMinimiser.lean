module

public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.FullSeqInverseForms
public import CoreLean.WilsonLoop.Core.FullSeqLandauForm

/-!
# The minimiser `H_π` of a full sequence between real fields

Core `def:landau-operators`(ii) defines `H_π = G_π Q^* (Q G_π Q^*)⁻¹` on the functions on the bonds
of the layers.  Supplement `S-prop:top-level`(c) uses it on the sequence with the single layer
`T^{(p)}` as the constrained minimiser `H = G Qᵀ (Q G Qᵀ)⁻¹` of inner product spaces.  This file
gives the two facts which are needed for its holomorphic extension in the background: the bound of
its matrix elements from the bound of its kernel, at any background, and its value at a real pair of
the Landau gauge.

## Main definitions

* `WilsonLoop.landauMinimiser`: the minimiser `H_π` on the torus at a configuration and its current.

## Main statements

* `Lattices.SeqDom.IsFull.norm_pair1_minimiser_valL2_le`: **the bound of the matrix elements** by
  `C L^{2p} ‖u‖₂ ‖w‖₂`.
* `Lattices.SeqDom.IsFull.dirichletHpi_valL2`: **at a real pair `H_π` is `L^{2p}` times the
  constrained minimiser** in the units of the level.

## References

* Core `def:landau-operators`(ii), `thm:landau-operators`(iii), `eq:minimiser-kernel`,
  `eq:summation`.
* Supplement `S-eq:pbg-propagators`, `S-prop:top-level`(c).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix.Norms.L2Operator Ring

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup Lattices PairConcrete SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The minimiser `H_π` on the torus at the pair `(U, J(U))`** (Core `def:landau-operators`(ii)):
`H_π = G_π Q^* (Q G_π Q^*)⁻¹`, `G_π = (Δ_𝖺 - Δ'_π)⁻¹`, for the torus as the Dirichlet domain and
`𝖺 = 1`; upstream's `dirichletHpi`. -/
def landauMinimiser (S : SeqDom) (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  dirichletHpi hG Set.univ U (current (PairConcrete.aC S) hG U)

end CoreLean.WilsonLoop

namespace CoreLean.Lattices.SeqDom.IsFull

open GaugeGroup GaugeGroup.LieSpace SequenceIndex SequenceAverages SequenceOperators SFBounds
  WalkLocal WilsonLoop ConcretePairing PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump
  SmallFieldBlocks Blocks CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {p : ℕ}
  (h : S.IsFull p) {δ B : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

include h

/-- **Sum over the points of the finest lattice** of the exponential of the weighted distance of the
centres of their blocks: the blocks of a full sequence of the order `p` have `L^{4p}` points (Core
`eq:summation`). -/
theorem sum_exp_neg_dB_blockCentre_le (hδ : 0 < δ)
    (hRM : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (z : Bp S) :
    ∑ x : Site (SequenceAverages.N0 S),
        Real.exp (-(δ * dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ z)) ≤
      (S.L : ℝ) ^ (4 * p) * summationC1 S.L (1 / 2) δ := by
  classical
  have hs := S.summation_fine (α := 1 / 2) (by norm_num) hδ hRM z.2
  rw [← Finset.sum_coe_sort (detB S.toDomSeq)] at hs
  have hc (y : Bp S) : (Finset.univ.filter fun x ↦
      (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y).card = S.L ^ (4 * p) := by
    rw [← h.sc_eq y.1]
    refine Eq.trans ?_ (SmallFieldBlocks.card_Blk S.toDomSeq y.2)
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Blk, Subtype.ext_iff]
    have hy := (mem_detB_iff_bc_eq S.toDomSeq y.1).1 y.2
    have := fiber_eq S.toDomSeq y.1 x
    rwa [hy] at this
  rw [← Finset.sum_fiberwise Finset.univ
    (fun x ↦ (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S))]
  have he (y : Bp S) : (∑ x with (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y,
      Real.exp (-(δ * dB S ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ z))) =
        (S.L : ℝ) ^ (4 * p) * Real.exp (-(δ * dB S y z)) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, hc y,
      nsmul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_congr rfl fun y _ ↦ he y, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun y _ ↦ ?_) hs) (by positivity)
  apply Real.exp_le_exp.mpr
  have h0 := dB_nonneg S y z
  have h1 : S.dF z.1 y.1 = dB S y z := by rw [S.dF_comm]; rfl
  rw [h1]
  nlinarith

/-- **The matrix elements of a minimiser between real fields** (Core `thm:landau-operators`(iii),
`eq:minimiser-kernel`): on a full sequence of the order `p` the bound of the kernel gives, by the
test of Schur, `|⟨u, H w⟩| ≤ C L^{2p} ‖u‖₂ ‖w‖₂` in the norms of the spacing `1`.  The factor
`L^{2p}` is the square root of the number of points of a block, of which a bond of the layer sees
one. -/
theorem norm_pair1_minimiser_valL2_le {U V : Config N (SequenceAverages.N0 S)}
    {H : (LBond S → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)} {Bβ : ℝ → ℝ}
    (hH : RetainedLandauMinimiserKernelBounds (G := G) Set.univ U V H δ B Bβ) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hL : S.L ≤ S.R * S.L ^ S.mM)
    (hRM : summationR1 S.L (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (u : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) (w : LieSpace.L2 hG (LBond S)) :
    ‖pair1 1 (valForm1L2 hG _ u) (H (valL2 hG _ w))‖ ≤
      8 * √N * B * summationC1 S.L (1 / 2) (δ / 2) * (S.L : ℝ) ^ (2 * p) * (‖u‖ * ‖w‖) := by
  classical
  have hδ' : 0 < δ / 2 := half_pos hδ
  have hc₁ := summationC1_nonneg S.L (1 / 2) (δ / 2)
  let y (x : Site (SequenceAverages.N0 S)) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let K : Matrix (Fin 4 × Site (SequenceAverages.N0 S)) (LBond S) ℝ := fun b c ↦
    √N * B * Real.exp (-(δ / 2 * dB S (y b.2) (layerInitialCenter c)))
  let t (b : Fin 4 × Site (SequenceAverages.N0 S)) (c : LBond S) : ℂ :=
    ntr (val (u.ofLp b) * H (Pi.single c (val (w.ofLp c))) b.1 b.2)
  have ht (b c) : ‖t b c‖ ≤ K b c * ‖u.ofLp b‖ * ‖w.ofLp c‖ := by
    have hx : b.2 ∈ Blk S.toDomSeq (S.toDomSeq.sc (y b.2).1) (y b.2).1 := by
      simp only [Blk, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (fiber_eq S.toDomSeq b.2 b.2).1 rfl
    have h4 : (0 : ℝ) < c.ac ^ 4 := pow_pos c.ac_pos 4
    have hk := (hH (y b.2) ⟨c, trivial, trivial⟩ (((c.ac ^ 4 : ℝ) : ℂ) • val (w.ofLp c))
      ((G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (LieSpace.val_mem _)))).1 b.2 hx b.1 0
        true
    simp only [inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h4.ne'), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg h4.le] at hk
    have hk' : ‖H (Pi.single c (val (w.ofLp c))) b.1 b.2‖ ≤
        B * Real.exp (-(δ / 2 * dB S (y b.2) (layerInitialCenter c))) * ‖val (w.ofLp c)‖ := by
      refine (le_add_of_nonneg_right ?_).trans (hk.trans_eq ?_)
      · exact mul_nonneg (mul_pos (a0_pos S) (aB_pos S (y b.2))).le (norm_nonneg _)
      · have := c.ac_pos.ne'
        field_simp
    refine (norm_ntr_mul_le _ _).trans ?_
    rw [← LieSpace.norm_eq_hs]
    calc ‖u.ofLp b‖ * hs (H (Pi.single c (val (w.ofLp c))) b.1 b.2)
        ≤ ‖u.ofLp b‖ * (B * Real.exp (-(δ / 2 * dB S (y b.2) (layerInitialCenter c))) *
            (√N * ‖w.ofLp c‖)) := by
          gcongr
          exact (hs_le_opNorm (NeZero.pos N) _).trans (hk'.trans (by
            gcongr
            exact LieSpace.norm_val_le _))
      _ = K b c * ‖u.ofLp b‖ * ‖w.ofLp c‖ := by
          unfold K
          ring
  have hrow (b) : ∑ c, K b c ≤ 8 * √N * B * summationC1 S.L (1 / 2) (δ / 2) := by
    have hs := sum_exp_layerInitialCenter_le Set.univ hL hδ' hRM (y b.2)
    have he : ∑ c : LBond S, Real.exp (-(δ / 2 * dB S (y b.2) (layerInitialCenter c))) =
        ∑ c : retainedLayerBonds S Set.univ,
          Real.exp (-(δ / 2 * dB S (y b.2) (layerInitialCenter c.val))) :=
      Finset.sum_subtype _ (fun c ↦ by simp [retainedLayerBonds]) _
    rw [← he] at hs
    unfold K
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have hcol (c) : ∑ b, K b c ≤
      8 * √N * B * summationC1 S.L (1 / 2) (δ / 2) * ((S.L : ℝ) ^ (2 * p)) ^ 2 := by
    have hs := h.sum_exp_neg_dB_blockCentre_le hδ' hRM (layerInitialCenter c)
    unfold K
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    calc _ ≤ √N * B * (((4 : ℕ) : ℝ) *
          ((S.L : ℝ) ^ (4 * p) * summationC1 S.L (1 / 2) (δ / 2))) := by gcongr
      _ = 4 * (√N * B * summationC1 S.L (1 / 2) (δ / 2) * ((S.L : ℝ) ^ (2 * p)) ^ 2) := by
          push_cast
          ring
      _ ≤ 8 * (√N * B * summationC1 S.L (1 / 2) (δ / 2) * ((S.L : ℝ) ^ (2 * p)) ^ 2) := by
          gcongr
          norm_num
      _ = _ := by ring
  have hp : pair1 1 (valForm1L2 hG _ u) (H (valL2 hG _ w)) = ∑ b, ∑ c, t b c := by
    have hw : H (valL2 hG _ w) = ∑ c, H (Pi.single c (val (w.ofLp c))) := by
      rw [← map_sum]
      exact congrArg H (Finset.univ_sum_single (valL2 hG _ w)).symm
    rw [hw, pair1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [one_pow, one_mul, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, ntr_sum]
    rfl
  rw [hp]
  refine (Matrix.norm_sum_sum_le_sqrt_mul_of_sum_le t K (fun b ↦ ‖u.ofLp b‖) (fun c ↦ ‖w.ofLp c‖)
    (fun b c ↦ by unfold K; positivity) ht hrow hcol).trans_eq ?_
  rw [← PiLp.norm_eq_of_L2, ← PiLp.norm_eq_of_L2, ← mul_assoc _ _ ((_ : ℝ) ^ 2), ← sq, ← mul_pow,
    Real.sqrt_sq (by positivity)]

variable {d : PairConcrete.Data S N} (hd : d.IsRealLandauPair hG)
include hd

/-- **The minimiser `H_π = G_π Q^* (Q G_π Q^*)⁻¹` of a full sequence on the real fields** (Core
`def:landau-operators`(ii); Supplement `S-eq:pbg-propagators`): at a real pair of the Landau gauge
it is `L^{2p}` times the constrained minimiser of the operator `K` of the pair under the averages in
the units of the level `p`. -/
theorem dirichletHpi_valL2 [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (w : LieSpace.L2 hG (LBond S)) :
    dirichletHpi hG Set.univ d.U d.J (valL2 hG _ w) =
      valForm1L2 hG _ ((S.L : ℝ) ^ (2 * p) • (h.landauPrecision hG d).constrainedMinimiser
        (h.bondAverageL2 hG d.inN d.log d.U) (h.lbondL2 hG w)) := by
  have ha := hd.agreesWithHolomorphic
  have hr := hd.retainedLandauRealAt
  have hL := L_pow_ne_zero S (2 * p)
  have hu := hd.innerLandauInvertible.isUnit_dA_sub_deltaPi
  have hF := hr.dirichletGpi_mem
  rw [hd.ΩD_eq] at hu
  rw [ha.dirichletGpi_univ hG hd.aa_eq hd.ΩD_eq, Gpi, hd.ΩD_eq] at hF
  have e : dirichletHpi hG Set.univ d.U d.J = Hop (piFun hG (LBond S))
      (cinv (piF1 hG Set.univ) (DA S hG d - DeltaPi S hG d)) (Qseq S d.inN d.log d.U)
        (QseqStar S d.inN d.log d.U) := by
    rw [dirichletHpi, ha.dirichletGpi_univ hG hd.aa_eq hd.ΩD_eq, retainedLayerInverseL_univ,
      ← ha.Qseq_eq, ← ha.QseqStar_eq, Gpi, hd.ΩD_eq]
    rfl
  rw [e, h.Hop_valL2 ha hr hu hF, h.compressForm1L2_dA_sub_deltaPi hd,
    LinearMap.constrainedMinimiser_smul (inv_ne_zero (pow_ne_zero 2 (a0_pos S).ne')),
    h.layerAverageL2_eq hG]
  have e' := LinearMap.constrainedMinimiser_smul_isometry_comp (h.landauPrecision hG d)
    (h.bondAverageL2 hG d.inN d.log d.U) (h.lbondL2 hG).symm (inv_ne_zero hL)
  refine congrArg _ ((LinearMap.congr_fun e' w).trans ?_)
  rw [inv_inv]
  rfl

end CoreLean.Lattices.SeqDom.IsFull
