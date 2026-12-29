module

public import CoreLean.ActionTorus
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# The linear average at the trivial configuration is the average `Q_j`

At the trivial configuration `U = 1` the linearised average `Q(1)` of the `1`-forms of a sequence
of domains (upstream's `CoreLean.SequenceAverages.Qseq`) is, at a bond `c` of the layer `Γ_j`, the
straight mean over the block of `c` of the means along the straight paths of `L^j` bonds
(upstream's `CoreLean.RetainedSmallField.Qseq_oneC_Qt`).  This is the average `Q_j = Q_j(id)`
of our scales (`Scales.levelAverage`, Core `def:operators`(i), `prop:momentum-space`(i)) at the
bond `(μ, y)` of `T^{(j)}` of `c` (`DomainSeq.lbondSite`): `Q(1) A (c) = (Q_j A)(μ, y)`
(`DomainSeq.Qseq_oneC_eq_levelAverage`).  So a form which `Q_j` annihilates on the layers is
annihilated by `Q(1)` (`DomainSeq.Qseq_oneC_eq_zero_of_levelAverage_eq_zero`).

## Main statements

* `DomainSeq.Qseq_oneC_eq_levelAverage`: `Q(1) A (c) = (Q_j A)(μ, y)` for the bond `c = (j, y, μ)`
  of the layers of `D.toSeqDom`.
* `DomainSeq.Qseq_oneC_eq_zero_of_levelAverage_eq_zero`: if `Q_j A = 0` on the layer `Γ_j` for
  every `j`, then `Q(1) A = 0`.

## References

* Core `def:operators`(i), `prop:momentum-space`(i), `def:linear-part`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- The points of the block `B^r(0)` as the offsets `offP r x` of upstream's `BlockPaths` and as
the natural offsets `o ∈ [0, 2r]^4` of upstream's `DiscretePoincare.box`. -/
theorem _root_.CoreLean.BlockPaths.sum_pts_eq_sum_discreteBox {M : Type*} [AddCommMonoid M]
    (r : ℕ) (g : (Fin 4 → ℕ) → M) :
    ∑ x : BlockPaths.Pts r, g (fun σ ↦ (x σ : ℕ)) =
      ∑ o ∈ DiscretePoincare.box 4 (2 * r + 1), g o := by
  refine sum_nbij' (fun x σ ↦ (x σ : ℕ)) (fun o σ ↦ ⟨o σ % (2 * r + 1), Nat.mod_lt _ (by omega)⟩)
    (fun x _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun x _ ↦ ?_) (fun o ho ↦ ?_) fun _ _ ↦ rfl
  · simp only [DiscretePoincare.box, Fintype.mem_piFinset, mem_range]
    exact fun σ ↦ (x σ).isLt
  · funext σ
    exact Fin.ext (Nat.mod_eq_of_lt (x σ).isLt)
  · simp only [DiscretePoincare.box, Fintype.mem_piFinset, mem_range] at ho
    funext σ
    exact Nat.mod_eq_of_lt (ho σ)

namespace DomainSeq

open Scales SequenceAverages SequenceIndex

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The first end of a bond of the layers of `D.toSeqDom`, read on the fine lattice of
`D.toSeqDom`, is the centre of the cell of `lbondSite`: upstream's initial fine site
(`CoreLean.BlockFormDirichlet.LayerBump.initialFine`) is `L^j y` (`Scales.levelEmbedding`). -/
theorem initialFine_eq_cast_levelEmbedding (c : LBond D.toSeqDom) :
    BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c =
      (S.levelEmbedding c.scale (c.2.1.trans (Nat.le_add_left _ _)) (D.lbondSite c)).cast
        D.size_eq_N0 := by
  have h : crd D.toSeqDom 0 c.1.2.1 = crd D.toSeqDom 0
      (S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c))) :=
    congrArg _ (D.emb_centre_lbondSite c).symm
  change crd D.toSeqDom 0 c.1.2.1 = _
  rw [h, crd_emb, Site.cast_eq_natCast_val]
  funext ν
  simp only [pow_zero, Nat.div_one]
  rfl

/-- **The linear average at `1` is `Q_j`** (Core `def:operators`(i), `prop:momentum-space`(i)):
at the bond `c = (j, y, μ)` of the layers of `D.toSeqDom`, the linearised average `Q(1)` of the
form `A` read on the fine lattice of `D.toSeqDom` is `(Q_j A)(μ, y)` (`Scales.levelAverage`).
Both are the mean over the block `B^j(y)` of the means along the straight paths of `L^j` bonds
in the direction `μ` (upstream's `CoreLean.RetainedSmallField.Qseq_oneC_Qt`). -/
theorem Qseq_oneC_eq_levelAverage (A : Fin 4 × Site S.size → Mat) (c : LBond D.toSeqDom) :
    Qseq D.toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC
        (fun μ x ↦ A (μ, x.cast D.size_eq_N0.symm)) c =
      S.levelAverage Mat c.scale (c.2.1.trans (Nat.le_add_left _ _)) A
        (c.1.2.2, D.lbondSite c) := by
  have hj : c.scale ≤ S.k := c.2.1
  have hn : 2 * Blocks.half S.L c.scale + 1 = S.L ^ c.scale := Blocks.two_half_add_one S.odd_L _
  change _ = ((((2 * Blocks.half S.L c.scale + 1 : ℕ) : ℝ) ^ 5)⁻¹ : ℝ) •
    ∑ x : BlockPaths.Pts (Blocks.half S.L c.scale), ∑ t ∈ range (2 * Blocks.half S.L c.scale + 1),
      A (c.1.2.2, LatticePaths.ofs (S.levelEmbedding c.scale (c.2.1.trans (Nat.le_add_left _ _))
        (D.lbondSite c)) (BlockPaths.offP _ x) + t • unit _ c.1.2.2)
  rw [RetainedSmallField.Qseq_oneC_Qt, SFBounds.Qt,
    SmallFieldBlocks.sum_Blk (S := D.toSeqDom.toDomSeq) _ hj
      (BlockFormDirichlet.LayerBump.initialFine_inLat _ c), D.initialFine_eq_cast_levelEmbedding c]
  have hL : D.toSeqDom.L ^ c.scale = 2 * Blocks.half S.L c.scale + 1 := hn.symm
  have hL' : D.toSeqDom.toDomSeq.L ^ c.scale = 2 * Blocks.half S.L c.scale + 1 := hn.symm
  rw [hL', hL, ← BlockPaths.sum_pts_eq_sum_discreteBox,
    show ((((2 * Blocks.half S.L c.scale + 1 : ℕ) : ℂ)) ^ 5)⁻¹ =
      (((((2 * Blocks.half S.L c.scale + 1 : ℕ) : ℝ) ^ 5)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.coe_smul]
  congr 1
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  congr 2
  rw [Nat.cast_smul_eq_nsmul, Site.cast_add, Site.cast_nsmul, Site.cast_unit,
    show SmallFieldBlocks.phi D.toSeqDom.toDomSeq c.scale
        ((S.levelEmbedding c.scale (c.2.1.trans (Nat.le_add_left _ _)) (D.lbondSite c)).cast
          D.size_eq_N0) (fun σ ↦ (x σ : ℕ)) =
      (S.levelEmbedding c.scale (c.2.1.trans (Nat.le_add_left _ _)) (D.lbondSite c)).cast
          D.size_eq_N0 + fun ν ↦ ((((x ν : ℕ) : ℤ) - Blocks.half S.L c.scale : ℤ) :
            ZMod (SequenceAverages.N0 D.toSeqDom)) from rfl,
    Site.cast_add, Site.cast_cast, Site.cast_rfl, Site.cast_intCast]
  rfl

/-- **A form which the averages `Q_j` annihilate on the layers is annihilated by `Q(1)`**: if
`(Q_j A)(b) = 0` at every bond `b` of every layer `Γ_j` of `D`, then the linearised average
`Q(1)` of `D.toSeqDom` annihilates `A` read on its fine lattice
(`Qseq_oneC_eq_levelAverage`). -/
theorem Qseq_oneC_eq_zero_of_levelAverage_eq_zero {A : Fin 4 × Site S.size → Mat}
    (hA : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
      S.levelAverage Mat j (hj.trans (Nat.le_add_left _ _)) A b = 0) :
    Qseq D.toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC
      (fun μ x ↦ A (μ, x.cast D.size_eq_N0.symm)) = 0 := by
  funext c
  rw [Qseq_oneC_eq_levelAverage]
  exact hA _ c.2.1 _ (D.mem_layerBonds_lbondSite c)

end DomainSeq

end CoreLean.WilsonLoop
