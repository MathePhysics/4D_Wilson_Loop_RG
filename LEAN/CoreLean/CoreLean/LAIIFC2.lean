module

public import CoreLean.LAA2Final
public import CoreLean.LAIIF6
public import CoreLean.LAIIFC1

@[expose] public section

/-! # The hypotheses `h𝔟K`, `h𝔟K'`, `h𝔟S`, `h𝔟S'`, `h𝔟`, `h𝔟'` of `VpairQ_grid_crit3`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), item (c) of (ii-f): the data `𝔟` at the rows of `Z(σ)` of the
lifts of the constituents of the first two kinds (`F12`), of the cubes of the step, and of the constituents of the third
kind (`F3(Y₀)`) are small, in both settings, given the smallness of `‖gA‖`, `‖gA^T‖` and of `‖gB‖` on `O`
(`rowsBounds_grid`, from `rows_bound`).
* The lifts lie in the region: `Y(σ) ⊂` cells of `Y` (`ySigma_sub_cells`, `finT_liftF_sub`); for `Y₀` with
  `enl2Cells Y₀ = Y`, the cells of `Y₀` lie in `Y^{∼−2}` (`centre_sub_tildeNeg_enl2`).
* The second setting: the quadruples are admissible on the cells of `τ(Y)`, `τ(Y₀)` (`admissible_cells_push`), the cells
  of the image constituents are the images (`stepFwd_cells`), and `‖gτ_*A‖ ≤ ‖gA‖` (`norm_transportNL_le`, `rowF_mono`).
* `norm_transportNL_le`, `norm_smul_transportNL_le`, `hS_corr`, `rowsBounds_grid`, `rowsBounds_gridR`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`‖τ_*A‖ ≤ ‖A‖`.** -/
lemma norm_transportNL_le (A : Form1 N (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)) :
    ‖G.transportNL A‖ ≤ ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun z' => ?_
  show ‖G.transportN A μ z'‖ ≤ ‖A‖
  unfold transportN
  split_ifs with h
  · exact (norm_le_pi_norm (A (G.τ.σ.symm μ)) _).trans (norm_le_pi_norm A (G.τ.σ.symm μ))
  · rw [norm_zero]; exact norm_nonneg _

/-- **`‖cτ_*A‖ ≤ ‖cA‖`.** -/
lemma norm_smul_transportNL_le (c : ℂ) (A : Form1 N (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)) :
    ‖c • G.transportNL A‖ ≤ ‖c • A‖ := by
  rw [← map_smul]; exact norm_transportNL_le _

/-- `h` of the second setting is that of the first. -/
lemma hS_corr : hS G.S' = hS G.S := by unfold hS; rw [G.hL]

/-- **The data at the rows of the lifts are small, in both settings** (see the module documentation). -/
theorem rowsBounds_grid (hGc : IsClosed GG.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧
    ∀ (G : WGrid) (hSh : hS G.S = h) (hG : GG.LieInput) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
      -- the inputs of `rows_quad_data` in both settings
      (hlev : ∀ l, 4 * hS G.S + 4 ≤ MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k l) (hR2 : 2 * G.S.L ≤ G.T.R)
      (hRM : 2 * (G.S.L : ℝ) ≤ ((G.T.R * G.S.L ^ G.mw : ℕ) : ℝ)) (hML : G.S.L ^ 3 ≤ G.S.L ^ G.mw) (hR8 : 8 ≤ G.S.R)
      (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR2' : 2 * G.S'.L ≤ G.T'.R)
      (hRM' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ)) (hML' : G.S'.L ^ 3 ≤ G.S'.L ^ G.mw)
      (hR8' : 8 ≤ G.S'.R)
      (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
      (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
      (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
      (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
      (hcO : ∀ c ∈ cset, c ∈ cO G.S G.n) (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
      {RW : ℕ} {ccube cE γ βp : ℝ} {RX : ℕ}
      (h𝔔 : ∀ q, QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp q 0 ⊆ QSmall GG c 9 q)
      (h𝔔₂ : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆ QSmall GG c 9 q)
      -- the carrying of the admissibility
      (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
      (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
      (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
      (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
      -- the quadruples
      (U : Config N (SequenceAverages.N0 G.T))
      (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))
      (U' : Config N (SequenceAverages.N0 G.T'))
      (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
        Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
      (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
      (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
      (UY : Config N (SequenceAverages.N0 G.T))
      (vY : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))
      (UY' : Config N (SequenceAverages.N0 G.T'))
      (vY' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
        Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
      (hΦY : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY) (Quad.move UY' vY'))
      (hadmQY : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY))
      -- the data and their smallness
      (OD : OldTermData G.S G.n) (T : Finset (OldTerm G.S)) (κp c₁₂ g : ℝ)
      (A AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
      (O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)))
      (hAs : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • A‖ ≤ c₁₂)
      (hATs : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • AT‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • AT‖ ≤ c₁₂)
      (hOs : ∀ B ∈ O, (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂),
      (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂) ∧
      (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂) ∧
      (∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂) ∧
      (∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂) ∧
      (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂) ∧
      (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT))) ≤ c₁₂) := by
  obtain ⟨c, Cb, hc, hCb, HB⟩ := rows_bound GG hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro G hSh hG hmM hvd hdN hdN' hmn hmn' hTM hTM' Y hR hlev hR2 hRM hML hR8 hlev' hR2' hRM' hML' hR8' cset bset
    cset' bset' hcO hcO' RW ccube cE γ βp RX h𝔔 h𝔔₂ hsmP hsmP' hsmw hsmw' U v U' v' hΦ hadmQ UY vY UY' vY' hΦY hadmQY
    OD T κp c₁₂ g A AT O hAs hATs hOs
  have hSh' : hS G.S' = h := hS_corr.trans hSh
  have small2 : ∀ X : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n),
      (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • X‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • X‖ ≤ c₁₂ →
      (1 + 2 * Lr (hS G.S') ^ 3 * Cb) * ‖(g : ℂ) • G.transportNL X‖ ≤ a7 (hS G.S') rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S') rM Cb ‖(g : ℂ) • G.transportNL X‖ ≤ c₁₂ := by
    intro X hX
    have hhh : hS G.S' = hS G.S := hS_corr
    rw [hhh]
    have hn : ‖(g : ℂ) • G.transportNL X‖ ≤ ‖(g : ℂ) • X‖ := norm_smul_transportNL_le (g : ℂ) X
    have hL0 : 0 ≤ Lr (hS G.S) := (Lr_pos (hS G.S)).le
    exact ⟨(mul_le_mul_of_nonneg_left hn (by positivity)).trans hX.1,
      (mul_le_mul_of_nonneg_left (rowF_mono hG _ hrM hCb (norm_nonneg _) hn) (Real.exp_pos _).le).trans hX.2⟩
  have hadm2 := admissible_cells_push hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hadmQ
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk B hB => ?_, fun k hk B hB => ?_, fun Y₀ hY₀ k hk => ?_,
    fun Y₀ hY₀ k hk => ?_⟩
  · have hCY := (Finset.mem_filter.1 hk).2
    exact HB G.S hSh G.hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 _ h𝔔 U v
      (admissible_mono hadmQ (ySigma_sub_cells G.S.mM G.n hCY (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset bset hcO hG g κp c₁₂ A hAs.1 hAs.2
  · have hCY := Finset.image_subset_image (f := G.cellMap) (Finset.mem_filter.1 hk).2
    exact HB G.S' hSh' G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' _ h𝔔₂ U' v'
      (admissible_mono hadm2 (ySigma_sub_cells G.S'.mM G.n hCY (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset' bset' hcO' hG g κp c₁₂ (G.transportNL A) (small2 A hAs).1 (small2 A hAs).2
  · exact HB G.S hSh G.hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 _ h𝔔 U v
      (admissible_mono hadmQ (ySigma_sub_cells G.S.mM G.n hk (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset bset hcO hG g κp c₁₂ B (hOs B hB).1 (hOs B hB).2
  · have hCY : stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ Y.image G.cellMap := by
      show stepCells (oldSeq G.S' G.n) G.n (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ _
      rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk]
      exact Finset.image_subset_image hk
    exact HB G.S' hSh' G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' _ h𝔔₂ U' v'
      (admissible_mono hadm2 (ySigma_sub_cells G.S'.mM G.n hCY (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset' bset' hcO' hG g κp c₁₂ (G.transportNL B) (small2 B (hOs B hB)).1 (small2 B (hOs B hB)).2
  · obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY₀ := (Finset.mem_filter.1 hk).2
    have hcells : G.T.ef ⁻¹' (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun x hx => by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hx
      rw [henl] at h1
      exact h1
    exact HB G.S hSh G.hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 _ h𝔔 UY vY
      (admissible_mono hadmQY ((ySigma_sub_cells G.S.mM G.n hCY₀ (finT_liftF_sub.trans Finset.sdiff_subset)).trans
        hcells)) cset bset hcO hG g κp c₁₂ AT hATs.1 hATs.2
  · obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY₀ := (Finset.mem_filter.1 hk).2
    have hcells : G.T.ef ⁻¹' (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun x hx => by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hx
      rw [henl] at h1
      exact h1
    have hR₀ := YRegion.mono hR (enl_sub hmn hY₀)
    have hadm2Y := admissible_cells_push hmM hmn hR₀ hsmP hsmP' hsmw hsmw' (hΦY.mono_set fun p hp => by
        have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hp
        rw [henl] at h1
        exact h1) (admissible_mono hadmQY hcells)
    exact HB G.S' hSh' G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' _ h𝔔₂ UY' vY'
      (admissible_mono hadm2Y (ySigma_sub_cells G.S'.mM G.n (Finset.image_subset_image hCY₀)
        (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset' bset' hcO' hG g κp c₁₂ (G.transportNL AT) (small2 AT hATs).1 (small2 AT hATs).2

/-- **`rowsBounds_grid` with the quadruples of the pair corresponding on a region `R`** containing the fine sites of
the cells of `Y` (`hYR`). -/
theorem rowsBounds_gridR (hGc : IsClosed GG.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧
    ∀ (G : WGrid) (hSh : hS G.S = h) (hG : GG.LieInput) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
      -- the inputs of `rows_quad_data` in both settings
      (hlev : ∀ l, 4 * hS G.S + 4 ≤ MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k l) (hR2 : 2 * G.S.L ≤ G.T.R)
      (hRM : 2 * (G.S.L : ℝ) ≤ ((G.T.R * G.S.L ^ G.mw : ℕ) : ℝ)) (hML : G.S.L ^ 3 ≤ G.S.L ^ G.mw) (hR8 : 8 ≤ G.S.R)
      (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR2' : 2 * G.S'.L ≤ G.T'.R)
      (hRM' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ)) (hML' : G.S'.L ^ 3 ≤ G.S'.L ^ G.mw)
      (hR8' : 8 ≤ G.S'.R)
      (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
      (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
      (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
      (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
      (hcO : ∀ c ∈ cset, c ∈ cO G.S G.n) (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
      {RW : ℕ} {ccube cE γ βp : ℝ} {RX : ℕ}
      (h𝔔 : ∀ q, QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp q 0 ⊆ QSmall GG c 9 q)
      (h𝔔₂ : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆ QSmall GG c 9 q)
      -- the carrying of the admissibility
      (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
      (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
      (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
      (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
      -- the quadruples
      (U : Config N (SequenceAverages.N0 G.T))
      (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))
      (U' : Config N (SequenceAverages.N0 G.T'))
      (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
        Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
      {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
      (hYR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ R)
      (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
      (UY : Config N (SequenceAverages.N0 G.T))
      (vY : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))
      (UY' : Config N (SequenceAverages.N0 G.T'))
      (vY' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
        Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
      (hΦY : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY) (Quad.move UY' vY'))
      (hadmQY : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY))
      -- the data and their smallness
      (OD : OldTermData G.S G.n) (T : Finset (OldTerm G.S)) (κp c₁₂ g : ℝ)
      (A AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
      (O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)))
      (hAs : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • A‖ ≤ c₁₂)
      (hATs : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • AT‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • AT‖ ≤ c₁₂)
      (hOs : ∀ B ∈ O, (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂),
      (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂) ∧
      (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂) ∧
      (∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂) ∧
      (∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂) ∧
      (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂) ∧
      (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT))) ≤ c₁₂) := by
  obtain ⟨c, Cb, hc, hCb, HB⟩ := rows_bound GG hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro G hSh hG hmM hvd hdN hdN' hmn hmn' hTM hTM' Y hR hlev hR2 hRM hML hR8 hlev' hR2' hRM' hML' hR8' cset bset
    cset' bset' hcO hcO' RW ccube cE γ βp RX h𝔔 h𝔔₂ hsmP hsmP' hsmw hsmw' U v U' v' R hΦ hYR hadmQ UY vY UY' vY' hΦY hadmQY
    OD T κp c₁₂ g A AT O hAs hATs hOs
  have hSh' : hS G.S' = h := hS_corr.trans hSh
  have small2 : ∀ X : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n),
      (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • X‖ ≤ a7 (hS G.S) rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • X‖ ≤ c₁₂ →
      (1 + 2 * Lr (hS G.S') ^ 3 * Cb) * ‖(g : ℂ) • G.transportNL X‖ ≤ a7 (hS G.S') rM ∧
        Real.exp (112 * κp) * rowF hG (hS G.S') rM Cb ‖(g : ℂ) • G.transportNL X‖ ≤ c₁₂ := by
    intro X hX
    have hhh : hS G.S' = hS G.S := hS_corr
    rw [hhh]
    have hn : ‖(g : ℂ) • G.transportNL X‖ ≤ ‖(g : ℂ) • X‖ := norm_smul_transportNL_le (g : ℂ) X
    have hL0 : 0 ≤ Lr (hS G.S) := (Lr_pos (hS G.S)).le
    exact ⟨(mul_le_mul_of_nonneg_left hn (by positivity)).trans hX.1,
      (mul_le_mul_of_nonneg_left (rowF_mono hG _ hrM hCb (norm_nonneg _) hn) (Real.exp_pos _).le).trans hX.2⟩
  have hadm2 := admissible_cells_pushR hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hYR hadmQ
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk B hB => ?_, fun k hk B hB => ?_, fun Y₀ hY₀ k hk => ?_,
    fun Y₀ hY₀ k hk => ?_⟩
  · have hCY := (Finset.mem_filter.1 hk).2
    exact HB G.S hSh G.hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 _ h𝔔 U v
      (admissible_mono hadmQ (ySigma_sub_cells G.S.mM G.n hCY (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset bset hcO hG g κp c₁₂ A hAs.1 hAs.2
  · have hCY := Finset.image_subset_image (f := G.cellMap) (Finset.mem_filter.1 hk).2
    exact HB G.S' hSh' G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' _ h𝔔₂ U' v'
      (admissible_mono hadm2 (ySigma_sub_cells G.S'.mM G.n hCY (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset' bset' hcO' hG g κp c₁₂ (G.transportNL A) (small2 A hAs).1 (small2 A hAs).2
  · exact HB G.S hSh G.hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 _ h𝔔 U v
      (admissible_mono hadmQ (ySigma_sub_cells G.S.mM G.n hk (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset bset hcO hG g κp c₁₂ B (hOs B hB).1 (hOs B hB).2
  · have hCY : stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ Y.image G.cellMap := by
      show stepCells (oldSeq G.S' G.n) G.n (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ _
      rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk]
      exact Finset.image_subset_image hk
    exact HB G.S' hSh' G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' _ h𝔔₂ U' v'
      (admissible_mono hadm2 (ySigma_sub_cells G.S'.mM G.n hCY (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset' bset' hcO' hG g κp c₁₂ (G.transportNL B) (small2 B (hOs B hB)).1 (small2 B (hOs B hB)).2
  · obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY₀ := (Finset.mem_filter.1 hk).2
    have hcells : G.T.ef ⁻¹' (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun x hx => by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hx
      rw [henl] at h1
      exact h1
    exact HB G.S hSh G.hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 _ h𝔔 UY vY
      (admissible_mono hadmQY ((ySigma_sub_cells G.S.mM G.n hCY₀ (finT_liftF_sub.trans Finset.sdiff_subset)).trans
        hcells)) cset bset hcO hG g κp c₁₂ AT hATs.1 hATs.2
  · obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY₀ := (Finset.mem_filter.1 hk).2
    have hcells : G.T.ef ⁻¹' (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun x hx => by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hx
      rw [henl] at h1
      exact h1
    have hR₀ := YRegion.mono hR (enl_sub hmn hY₀)
    have hadm2Y := admissible_cells_push hmM hmn hR₀ hsmP hsmP' hsmw hsmw' (hΦY.mono_set fun p hp => by
        have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hp
        rw [henl] at h1
        exact h1) (admissible_mono hadmQY hcells)
    exact HB G.S' hSh' G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' _ h𝔔₂ UY' vY'
      (admissible_mono hadm2Y (ySigma_sub_cells G.S'.mM G.n (Finset.image_subset_image hCY₀)
        (finT_liftF_sub.trans Finset.sdiff_subset)))
      cset' bset' hcO' hG g κp c₁₂ (G.transportNL AT) (small2 AT hATs).1 (small2 AT hATs).2

end WGrid
end GridMaps
end CoreLean
