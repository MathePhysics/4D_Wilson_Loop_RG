module

public import CoreLean.RAF3

@[expose] public section

/-! # `prop:action-fluctuation`, RAF4: the data at a level, and the moved field at scale `n`

* `dataAtLevel_layer`, `layerConfig_congr`, `dataAtLevel_nonlayer`, `dataAtLevel_congr`: the data at the level `j` are
  the data at the layer bonds of scale `j`, and otherwise depend only on the data of the scales `< j`.
* `dataAtLevel_oldData_moved`: for `B'` vanishing off the layer bonds of scale `n` of the old sequence, the data at the
  level `n` of the old sequence with `V_n = e^{iB'}V` are `e^{iB'}` times those with `V`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Level[" S "," j "]" => Site (MultiscaleAverages.nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

theorem dataAtLevel_layer (T : SeqDom) (V : LBond T → GLN) (j : ℕ) (μ : Fin 4) (x : Level[T,j])
    (h : IsLayerBond T (j, levelPoint T j x, μ)) : dataAtLevel T V j μ x = V ⟨_, h⟩ := by
  cases j with
  | zero => simp only [dataAtLevel, layerConfig, dif_pos h]
  | succ j => simp only [dataAtLevel, dif_pos h]

theorem layerConfig_congr (T : SeqDom) {V V' : LBond T → GLN} (j : ℕ)
    (hV : ∀ c : LBond T, c.scale = j → V c = V' c) : layerConfig T V j = layerConfig T V' j := by
  funext μ x
  unfold layerConfig
  simp only
  split_ifs with hq
  · exact hV _ rfl
  · rfl

theorem dataAtLevel_nonlayer (T : SeqDom) {V V' : LBond T → GLN} (j : ℕ) (μ : Fin 4) (x : Level[T,j])
    (h : ¬ IsLayerBond T (j, levelPoint T j x, μ)) (hV : ∀ c : LBond T, c.scale < j → V c = V' c) :
    dataAtLevel T V j μ x = dataAtLevel T V' j μ x := by
  cases j with
  | zero => simp only [dataAtLevel, layerConfig, dif_neg h]
  | succ j =>
    simp only [dataAtLevel, dif_neg h]
    rw [layerConfig_congr T j fun c hc => hV c (by omega)]

theorem dataAtLevel_congr (T : SeqDom) {V V' : LBond T → GLN} (j : ℕ)
    (hV : ∀ c : LBond T, c.scale ≤ j → V c = V' c) : dataAtLevel T V j = dataAtLevel T V' j := by
  funext μ x
  by_cases h : IsLayerBond T (j, levelPoint T j x, μ)
  · rw [dataAtLevel_layer T V j μ x h, dataAtLevel_layer T V' j μ x h]
    exact hV _ le_rfl
  · exact dataAtLevel_nonlayer T j μ x h fun c hc => hV c hc.le

theorem oldData_scale_n (S : SeqDom) (n : ℕ) (V' : LBond S → GLN) (Vn : Config N (nn (hS S) S.mT S.k n))
    (c : LBond (oldSeq S n)) (hc : ¬ c.scale < n) :
    oldData S n V' Vn c = Vn c.val.2.2 (crd S n c.val.2.1) := by
  unfold oldData
  exact dif_neg hc

/-- **The moved field at scale `n`.** -/
theorem dataAtLevel_oldData_moved (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (V' : LBond S → GLN)
    (Vn : Config N (nn (hS S) S.mT S.k n)) (B' : Form1 N (nn (hS S) S.mT S.k n))
    (hB : ∀ μ x, ¬ IsLayerBond (oldSeq S n) (n, levelPoint S n x, μ) → B' μ x = 0) :
    dataAtLevel (oldSeq S n) (oldData S n V' (AverageHolo.moveC Vn B')) n =
      AverageHolo.moveC (dataAtLevel (oldSeq S n) (oldData S n V' Vn) n) B' := by
  funext μ x
  by_cases h : IsLayerBond (oldSeq S n) (n, levelPoint (oldSeq S n) n x, μ)
  · rw [dataAtLevel_layer (oldSeq S n) _ n μ x h]
    show _ = expU (Complex.I • B' μ x) * dataAtLevel (oldSeq S n) (oldData S n V' Vn) n μ x
    rw [dataAtLevel_layer (oldSeq S n) _ n μ x h]
    rw [oldData_scale_n S n V' _ ⟨_, h⟩ (lt_irrefl n), oldData_scale_n S n V' _ ⟨_, h⟩ (lt_irrefl n)]
    have e : crd S n (levelPoint S n x) = x := RetainedInteriorStraddling.levelCoordinates S hn x
    show expU (Complex.I • B' μ (crd S n (levelPoint S n x))) * Vn μ (crd S n (levelPoint S n x)) =
      expU (Complex.I • B' μ x) * Vn μ (crd S n (levelPoint S n x))
    rw [e]
  · show _ = expU (Complex.I • B' μ x) * dataAtLevel (oldSeq S n) (oldData S n V' Vn) n μ x
    have e0 : expU (0 : Mat) = 1 := Units.ext (by simp [expU_val, NormedSpace.exp_zero])
    rw [hB μ x h, smul_zero, e0, one_mul]
    refine dataAtLevel_nonlayer (oldSeq S n) n μ x h fun c hc => ?_
    simp only [oldData, dif_pos hc]

end

end RetainedUnit
end CoreLean
