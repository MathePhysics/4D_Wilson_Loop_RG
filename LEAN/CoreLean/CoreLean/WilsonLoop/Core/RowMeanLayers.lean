module

public import CoreLean.WilsonLoop.Core.ConstraintFirstOrder
public import CoreLean.WilsonLoop.Core.BoxFormBound
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.LayerMatRows

/-!
# The block means of the rows on the layers

The first order of the constraint field contains the means of the path sums of the rows of a layer over the blocks of the points of the next lattice. They are written here on the
lattices `T^{(j)}` of the scales (Core, `eq:constraint-field`, `lem:box-shells-action`, the step (4) of the proof).

* `DomainSeq.outerMean`: the mean at an end of a bond of the layer `i`.
* `DomainSeq.rowMean_matRows`: it is the mean of the first order of the constraint field.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages AxialReference BlockPaths SequenceIndex SequenceAverages RetainedVariational RetainedGauge LatticePath RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

theorem siteL_cast {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) (y : Site n) (h : ℕ) (A : Form1 N m) :
    siteL (N := N) (y.cast e) h A = siteL (N := N) y h (fun μ x => A μ (x.cast e)) := by
  subst e; rfl

theorem bm_cast_iff {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) (y : Site n) (h : ℕ) (x : Site n) : Bm (y.cast e) h (x.cast e) ↔ Bm y h x := by
  subst e; rfl

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- The middle of the block of a point of `T^{(j+1)}`, in the coordinates of the sequence. -/
theorem up_crd_centre {j : ℕ} (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1))) :
    up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j (crd D.toSeqDom (j + 1) (S.emb ((S.cells (j + 1) hj).centre y))) =
      (blockMid hj y).cast (D.cellNum_eq_nn ((Nat.le_succ j).trans hj)) := by
  refine (congrArg (up _ _ _ j) (D.crd_emb_centre hj y)).trans ?_
  refine (Scales.up_cast_eq_cast_scaleSite hj y ((S.L_mul_cellNum_succ (by omega)).trans (D.cellNum_eq_nn ((Nat.le_succ j).trans hj)))).trans ?_
  refine Eq.trans ?_ (congrArg (Site.cast _) (S.centreChild_eq_cast_scaleSite hj y)).symm
  exact (Site.cast_cast _ _ _).symm

/-- The rows of a matrix field as a form on `T^{(j)}`: the field on the bonds of the layer `j`, and `0` elsewhere. -/
theorem rowForm_matRows (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (y : Site (S.cellNum j)) [Decidable ((μ, y) ∈ D.layerBonds j hj)] :
    rowForm D.toSeqDom (D.matRows B) j μ (y.cast (D.cellNum_eq_nn hj)) = if (μ, y) ∈ D.layerBonds j hj then B j (μ, y) else 0 := by
  classical
  by_cases hb : (μ, y) ∈ D.layerBonds j hj
  · have hq := (D.isLayerBond_levelPoint_cast_iff hj (μ, y)).2 hb
    rw [ite_eq_left hb]
    unfold rowForm
    rw [dite_eq_left hq]
    refine (congrArg (D.matRows B) (D.mk_levelPoint_cast_eq_toLBond hj hb hq)).trans ?_
    change B j (μ, D.lbondSite (D.toLBond hj (μ, y) hb)) = _
    rw [lbondSite_toLBond]
  · have hq := fun h => hb ((D.isLayerBond_levelPoint_cast_iff hj (μ, y)).1 h)
    rw [ite_eq_right hb]
    unfold rowForm
    exact dite_eq_right hq

/-- **The mean at an end `p` of a bond of the layer `i`** (Core, `eq:constraint-field`, to the first order): `0` for `i = 0` and for `p` in `Ω_i`; otherwise the mean over the block
of `p` of the path sums of the values of `B` on the bonds of the layer `i - 1`. -/
def outerMean (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) : (i : ℕ) → (hi : i ≤ S.k) → Site (S.cellNum i) → Mat
  | 0, _, _ => 0
  | j + 1, hj, p => by
    classical
    exact if (S.cells (j + 1) hj).centre p ∈ D.Ω (j + 1) then 0 else
      siteL (N := N) (blockMid hj p) S.blockRadius fun σ z => if (σ, z) ∈ D.layerBonds j ((Nat.le_succ j).trans hj) then B j (σ, z) else 0

theorem rowMean_matRows (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) {i : ℕ} (hi : i ≤ S.k) (p : Site (S.cellNum i)) :
    rowMean D.toSeqDom (D.matRows B) i (S.emb ((S.cells i hi).centre p)) = D.outerMean B i hi p := by
  classical
  rcases i with _ | j
  · rfl
  by_cases hp : (S.cells (j + 1) hi).centre p ∈ D.Ω (j + 1)
  · have hp' : S.emb ((S.cells (j + 1) hi).centre p) ∈ D.toSeqDom.Ω (j + 1) := D.emb_mem_toSeqDom_Ω.2 hp
    exact (ite_eq_left hp').trans (ite_eq_left hp).symm
  · have hp' : S.emb ((S.cells (j + 1) hi).centre p) ∉ D.toSeqDom.Ω (j + 1) := fun h => hp (D.emb_mem_toSeqDom_Ω.1 h)
    refine (ite_eq_right hp').trans (Eq.trans ?_ (ite_eq_right hp).symm)
    refine (congrArg (fun y => siteL (N := N) y (hS D.toSeqDom) (rowForm D.toSeqDom (D.matRows B) j)) (D.up_crd_centre hi p)).trans ?_
    refine (siteL_cast _ _ _ _).trans ?_
    refine congrArg (siteL (N := N) (blockMid hi p) S.blockRadius) ?_
    funext σ z
    exact D.rowForm_matRows B ((Nat.le_succ j).trans hi) σ z

open scoped Matrix.Norms.L2Operator in
/-- Data which are within `ε` of `1` on the bonds of the layer `j` in the block of a point `p` of `T^{(j+1)}`. -/
theorem isNearOneAt_toLayer {G : GaugeGroup N} (V : Data G S) {ε : ℝ} (h0 : 0 ≤ ε) {j : ℕ} (hj : j + 1 ≤ S.k) (p : Site (S.cellNum (j + 1)))
    (h : (S.cells (j + 1) hj).centre p ∉ D.Ω (j + 1) → ∀ b ∈ D.layerBonds j ((Nat.le_succ j).trans hj), Bm (blockMid hj p) S.blockRadius b.2 →
      Bm (blockMid hj p) S.blockRadius (b.2 + unit _ b.1) → ‖((V j b.1 b.2 : GLN) : Mat) - 1‖ ≤ ε) :
    IsNearOneAt D.toSeqDom (V.toLayer D) ε (j + 1) (S.emb ((S.cells (j + 1) hj).centre p)) := by
  classical
  intro hp σ w hw hw'
  have hjk := (Nat.le_succ j).trans hj
  obtain ⟨z, rfl⟩ : ∃ z : Site (S.cellNum j), z.cast (D.cellNum_eq_nn hjk) = w := ⟨w.cast (D.cellNum_eq_nn hjk).symm, by rw [Site.cast_cast, Site.cast_rfl]⟩
  rw [D.up_crd_centre hj p] at hw hw'
  have hz : Bm (blockMid hj p) S.blockRadius z := (bm_cast_iff (D.cellNum_eq_nn hjk) _ _ _).1 hw
  have hz' : Bm (blockMid hj p) S.blockRadius (z + unit _ σ) := by
    refine (bm_cast_iff (D.cellNum_eq_nn hjk) _ _ _).1 ?_
    rw [Site.cast_add, Site.cast_unit]
    exact hw'
  have hp₁ : (S.cells (j + 1) hj).centre p ∉ D.Ω (j + 1) := fun h1 => hp (D.emb_mem_toSeqDom_Ω.2 h1)
  by_cases hb : (σ, z) ∈ D.layerBonds j hjk
  · have hc := Data.layerConfig_cast_of_mem_layerBonds (D := D) V hjk hb
    exact (congrArg (fun W : GLN => ‖(W : Mat) - 1‖) hc).trans_le (h hp₁ _ hb hz hz')
  · have hq := fun h1 => hb ((D.isLayerBond_levelPoint_cast_iff hjk (σ, z)).1 h1)
    have hc : layerConfig D.toSeqDom (V.toLayer D) j σ (z.cast (D.cellNum_eq_nn hjk)) = 1 := by
      unfold layerConfig
      exact dite_eq_right hq
    rw [hc]
    simpa using h0

end DomainSeq

end CoreLean.WilsonLoop
