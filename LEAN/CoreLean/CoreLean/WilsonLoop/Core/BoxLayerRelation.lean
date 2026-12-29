module

public import CoreLean.WilsonLoop.Core.BoxNearWeight
public import CoreLean.WilsonLoop.Core.SupportAverageLayers
public import CoreLean.WilsonLoop.Core.AxialBall
public import CoreLean.WilsonLoop.Core.WilsonTerms
public import CoreLean.WilsonLoop.Core.GluedFieldStages
public import CoreLean.WilsonLoop.Core.CubeSystemNumbers
public import CoreLean.WilsonLoop.Core.BoxFormBound
public import CoreLean.WilsonLoop.Core.ComponentSupport

/-!
# The averages of the first-order move next to the box

For the last sequence of a small and old component and a field `B'` on `𝐁₀`, the straight averages of the first-order move are `B'` on the layers next to the box, up to the block means
at the surfaces between two layers and an error proportional to the distance of the base from the trivial field (Core, the proof of `lem:box-shells-action`).

* `Label.IsSmallOld.boxFieldExt`: `B'` on `𝐁₀`, and `0` on the other bonds.
* `Label.IsSmallOld.exists_norm_boxAverages_sub_le`: the averages.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex AxialReference LatticePaths LatticePath

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

open scoped Classical in
/-- The field `B'` on `𝐁₀`, extended by `0` to the other bonds. -/
def boxFieldExt {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) : Mat :=
  if ∃ hi, b ∈ hX.boxBonds hL i hi then B' i b else 0

/-- **The averages of the first-order move next to the box** (Core, the proof of `lem:box-shells-action`): there are `ε₀ > 0` and `C₀`, depending on `L` and `G` only, with the following property.
Let `(V₀, U₀)` be a base for the last sequence on the support of a small and old component, with plaquettes of at most `α(a₀/a_j)²` in the layers, `L²α ≤ ε₀`. Next to the box and outside a set `T` let `U₀` be within
`ε L^{-n}` of `1` and `V₀` within `ε ≤ ε₀`. Then on a bond of the layer `i` next to the box and outside `W_h^{∼1}`, with no site of `T` within `2L^i` of its ends, the average of the first-order move for `B'` is `B'` with the two block means. -/
theorem exists_norm_boxAverages_sub_le (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ} (hL3 : 3 ≤ L) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧ ∀ (C : CubeSystem), C.L = L → ∀ (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
      (hX : ℓ.IsSmallOld P.toOperationParams X), (hX.stageLocalSeq hL 𝔫 P.depth).toSeqDom.IsWide (C.toTorus (ℓ.componentSupport X)) →
      ∀ (V₀ : Data G C.toScales) (U₀ : GField G C.size) (a₀v r B₆ : ℝ), (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase hG (ℓ.componentSupport X) a₀v V₀ U₀ r B₆ → 0 < r → 0 ≤ B₆ →
      ∀ α : ℝ, 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ ε₀ →
      (∀ j ≤ C.k, ∀ p ∈ plaquettesIn (ℓ.componentSupport X ∩ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j), (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing j) ^ 2) →
      ∀ T : Finset (Site C.size), ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      (∀ μ, ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n), x + unit _ μ ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) → x ∉ T → x + unit _ μ ∉ T → ‖((U₀ μ x : GLN) : Mat) - 1‖ ≤ ε * ((C.L : ℝ) ^ n)⁻¹) →
      (∀ i (hi : i ≤ C.k), i ≤ n → ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) →
        (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) → (C.cells i hi).centre b.2 ∉ T → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ T → ‖((V₀ i b.1 b.2 : GLN) : Mat) - 1‖ ≤ ε) →
      ∀ B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat, (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) →
      ∀ i (hi : i ≤ C.k), i ≤ n → ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      (C.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) →
      (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) →
      (∀ y, dinf ((C.cells i hi).centre b.2) y ≤ 2 * C.L ^ i → y ∉ T) → (∀ y, dinf ((C.cells i hi).centre (b.2 + unit _ b.1)) y ≤ 2 * C.L ^ i → y ∉ T) →
      ‖((C.L : ℝ) ^ i • C.toScales.levelAverage Mat i (hi.trans (Nat.le_add_left _ _))
          (fun q => ((C.spacing 0 : ℝ) : ℂ) • (hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv hG (ℓ.componentSupport X) V₀ U₀ r B₆ (hX.boxFieldRows hL 𝔫 B') q.1 q.2)) b -
          (hX.boxFieldExt hL B' i b - (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') i hi b.2 +
            (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') i hi (b.2 + unit _ b.1))‖ ≤ C₀ * (1 + B₆) * ε * ‖hX.boxFieldRows hL 𝔫 B'‖ := by
  classical
  obtain ⟨ε₁, C₁, hε₁, hC₁, H⟩ := DomainSeq.exists_norm_smul_levelAverage_sub_le (N := N) hG hGc hL3
  refine ⟨min (ε₁ / 2) (1 / 4), 2 * C₁, by positivity, by positivity, ?_⟩
  intro C hCL hL 𝔫 n ℓ P X hX hWide V₀ U₀ a₀v r B₆ hbase hr hB₆ α hα hαε hP Ti ε h0 hε hU hV B' hB i hi hin b hb hb₁ hb₂ hbQ₁ hbQ₂ hT₁ hT₂
  obtain ⟨hε1, hε2⟩ := le_min_iff.1 hε
  have hL1 : 1 ≤ C.L := C.L_pos
  have hpow : ∀ {j : ℕ}, j ≤ n → C.L ^ j ≤ C.L ^ n := fun h => Nat.pow_le_pow_right C.L_pos h
  have h7 : 4 * C.L ^ n ≤ 7 * (C.M * C.R n * C.L ^ n) := by
    have h1 : 0 < (C.r n ℓ.ord_le).side := (C.r n ℓ.ord_le).side_pos
    rw [C.r_side] at h1
    have := Nat.le_mul_of_pos_left (C.L ^ n) (Nat.pos_of_mul_pos_right h1)
    omega
  have hnear : ∀ {x y : Site C.size}, x ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → dinf x y ≤ 2 * C.L ^ n → y ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) := fun {x y} hx hxy => by
    obtain ⟨z, hz, hzx⟩ := mem_boxNbhd.1 hx
    exact mem_boxNbhd.2 ⟨z, hz, (dinf_triangle z x y).trans (by omega)⟩
  have hsupp : ∀ {x : Site C.size}, x ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) → x ∈ ℓ.componentSupport X := fun {x} hx hxQ => by
    obtain ⟨z, hz, hzx⟩ := mem_boxNbhd.1 hx
    rw [hX.boxQ_oldOrder] at hxQ
    exact hX.mem_componentSupport_of_notMem_oldNbhd (componentInterior_subset _ (hX.mem_componentInterior_of_dinf_le hz (by omega))) hxQ
  have hbelow : ∀ p : Site (C.cellNum i), (C.cells i hi).centre p ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → (∀ y, dinf ((C.cells i hi).centre p) y ≤ 2 * C.L ^ i → y ∉ Ti) →
      (hX.stageLocalSeq hL 𝔫 P.depth).IsNearOneBelow V₀ (2 * ε) i hi p := by
    intro p hp hpT
    rcases i with _ | j
    · exact trivial
    intro _ c hc hc₁ hc₂
    have hL4 : 4 * C.blockRadius + 2 ≤ C.cellNum j := by
      have h1 := C.toScales.two_mul_L_le_cellNum (j := j) (by omega)
      unfold Scales.blockRadius
      omega
    have hcen : ∀ z : Site (C.cellNum j), Bm (blockMid hi p) C.blockRadius z → (C.cells j ((Nat.le_succ j).trans hi)).centre z ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) ∧ (C.cells j ((Nat.le_succ j).trans hi)).centre z ∉ Ti := fun z hz => by
      obtain ⟨v, hv, rfl⟩ := (RetainedSmallField.SignedPerm.bm_iff_ofs _ hL4 _ _).1 hz
      have h1 := Scales.cubeOf_centre_eq_blockPoint hi (ofs (blockMid hi p) v)
      rw [blockPoint_ofs_blockMid hi p fun μ => by have := hv μ; unfold Scales.blockRadius at this; omega] at h1
      have hd : dinf ((C.cells (j + 1) hi).centre p) ((C.cells j ((Nat.le_succ j).trans hi)).centre (ofs (blockMid hi p) v)) ≤ C.L ^ (j + 1) := by
        refine (CubeGrid.dinf_le_of_near (g := C.cells (j + 1) hi) (r := 0) ?_).trans (le_of_eq (by rw [zero_add, one_mul]; rfl))
        have e := (CubeGrid.cubeOf_centre (g := C.cells (j + 1) hi) p).trans h1.symm
        exact (congrArg (Cubes.Near 0 _) e).mp (Cubes.near_refl _ _)
      exact ⟨hnear hp (hd.trans ((hpow hin).trans (Nat.le_mul_of_pos_left _ (by norm_num)))), hpT _ (hd.trans (Nat.le_mul_of_pos_left _ (by norm_num)))⟩
    exact (hV j ((Nat.le_succ j).trans hi) ((Nat.le_succ j).trans hin) c hc (hcen _ hc₁).1 (hcen _ hc₂).1 (hcen _ hc₁).2 (hcen _ hc₂).2).trans (by linarith only [h0])
  have hbd : hX.boxFieldRows hL 𝔫 B' = (hX.stageLocalSeq hL 𝔫 P.depth).matRows (hX.boxFieldExt hL B') := rfl
  rw [hbd]
  have key := H C hCL (hX.stageLocalSeq hL 𝔫 P.depth) C.two_le_mT (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)) (ℓ.componentSupport X) hWide V₀ U₀ a₀v r B₆ hbase hr hB₆ α hα
    (hαε.trans ((min_le_left _ _).trans (by linarith only [hε₁]))) hP (2 * ε) (by positivity) (by linarith only [hε1]) i hi b hb (hsupp hb₁ hbQ₁) (hsupp hb₂ hbQ₂) ?_
    ((hV i hi hin b hb (hnear hb₁ (by rw [dinf_self]; positivity)) (hnear hb₂ (by rw [dinf_self]; positivity)) (hT₁ _ (by rw [dinf_self]; positivity)) (hT₂ _ (by rw [dinf_self]; positivity))).trans (by linarith only [h0])) (hbelow _ hb₁ hT₁) (hbelow _ hb₂ hT₂) (hX.boxFieldExt hL B') ?_
  · exact key.trans (le_of_eq (by ring))
  · intro x hx σ hx'
    have hcell : ∀ y ∈ C.bondCells hi b, y ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) ∧ y ∉ Ti := fun y hy =>
      have h1 := Scales.dinf_le_two_mul_of_mem_bondCells (C.toScales.centre_mem_bondCells_left hi b) hy
      ⟨hnear hb₁ (h1.trans (Nat.mul_le_mul_left _ (hpow hin))), hT₁ y h1⟩
    have hLr : (1 : ℝ) ≤ C.L := by exact_mod_cast hL1
    have h1 := hU σ x (hcell _ hx).1 (hcell _ hx').1 (hcell _ hx).2 (hcell _ hx').2
    have h2 : ε * ((C.L : ℝ) ^ n)⁻¹ ≤ 1 / 4 := (mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ (one_le_pow₀ hLr))).trans hε2
    obtain ⟨Y, hY, hY'⟩ := exists_eq_expU_of_norm_sub_one_le h2 h1
    refine ⟨Y, hY, hY'.trans ?_⟩
    have h3 : ((C.L : ℝ) ^ n)⁻¹ ≤ ((C.L : ℝ) ^ i)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hLr hin)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · intro j c
    unfold boxFieldExt
    split_ifs with h
    · obtain ⟨hj, hc⟩ := h; exact hB j hj c hc
    · exact G.zero_mem_lie

end Label.IsSmallOld

end CoreLean.WilsonLoop
