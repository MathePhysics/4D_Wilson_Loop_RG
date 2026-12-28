module

public import CoreLean.RAF2
public import CoreLean.UnitLatticeIVIso
public import CoreLean.RAF23

@[expose] public section

/-! # `prop:action-fluctuation`, RAF24: the moved minimiser lies in the fibre of the new sequence

Proof of `prop:action-fluctuation`, *the last statement*: "its averages on the layers `j < n` are `V`, on the bonds of
the layer `Γ_n` of the new sequence, which are not in `𝖻(𝒪)`, they are `V_n = V^{(n)} = V`, and on `Γ_{n+1}` they are
`M(V_n) = V`." For a configuration `X` with the old data `V_o` (the moved field `e^{iB'}V^{(n)}` at scale `n`), where
`B'` vanishes off `𝖻(𝒪)` and `M(e^{iB'}V^{(n)})(c) = M(V^{(n)})(c)` on the bonds `c` with an end in `Ω_{n+1}`:
the data of `X` for the new sequence are those of `U`. At scale `n + 1` the average reads only the bonds of the two
blocks of the ends of `c` (`avgM_local`), which lie in `Ω_n` (`box_point_mem_Ω`) and are bonds of the old layer `n`.
* `moveC_zero_at`, `averaged_succ_avgM`, `layerData_new_of_moved`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Level[" S "," j "]" => Site (MultiscaleAverages.nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A move by a form vanishing at a bond does not change the bond. -/
theorem moveC_zero_at {n : ℕ} (V : Config N n) (B : Fin 4 → Site n → Mat) {μ : Fin 4} {x : Site n} (h : B μ x = 0) :
    AverageHolo.moveC V B μ x = V μ x := by
  have e0 : expU (0 : Mat) = 1 := Units.ext (by simp [expU_val, NormedSpace.exp_zero])
  simp only [AverageHolo.moveC, h, smul_zero, e0, one_mul]

/-- `M^{n+1}(U)(x, μ) = M(M^n(U))(Lx, μ)`. -/
theorem averaged_succ_avgM [NeZero N] (S : SeqDom) (X : Config N (SequenceAverages.N0 S)) (n : ℕ)
    [NeZero (nn (hS S) S.mT S.k n)] (μ : Fin 4) (x : Level[S,n + 1]) :
    averaged S X (n + 1) μ x = avgM (averaged S X n) (up (hS S) S.mT S.k n x) μ (hS S) := by
  rw [RetainedSmallField.SignedPerm.avgM_eq_avgG]
  rfl

/-- **The moved configuration lies in the fibre of the new sequence.** -/
theorem layerData_new_of_moved [NeZero N] (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U X : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n))
    (hX : layerData (oldSeq S n) X = oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
    (hB0 : ∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0)
    (hAvg : ∀ (x : Level[S,n + 1]) (μ : Fin 4),
      (levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1)) →
      avgM (AverageHolo.moveC (averaged S U n) B') (up (hS S) S.mT S.k n x) μ (hS S) =
        avgM (averaged S U n) (up (hS S) S.mT S.k n x) μ (hS S)) :
    layerData S X = layerData S U := by
  classical
  funext c
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  change averaged S X j μ (crd S j y) = averaged S U j μ (crd S j y)
  by_cases hjn : j ≤ n
  · let c' : LBond (oldSeq S n) := ⟨(j, y, μ), isLayerBond_oldSeq_of_le S _ hc hjn⟩
    have h := congrFun hX c'
    change averaged S X j μ (crd S j y) = _ at h
    rcases hjn.lt_or_eq with hlt | heq
    · rw [oldData_scale_lt S n _ _ c' hlt] at h
      exact h
    · subst heq
      rw [oldData_scale_n S j _ _ c' (lt_irrefl _)] at h
      rw [h]
      apply moveC_zero_at
      apply hB0
      have hk : j ≤ S.k := hn.le
      have hy : levelPoint S j (crd S j y) = y := levelPoint_crd S hk hc.2.1
      rw [RetainedInteriorStraddling.levelPoint_step S hk, hy]
      rintro (h1 | h1)
      · exact hc.2.2.2.1 h1
      · exact hc.2.2.2.2 h1
  · by_cases hj1 : j = n + 1
    · subst hj1
      have hk : n + 1 ≤ S.k := hn
      have hyT := hc.2.1
      set x := crd S (n + 1) y with hxdef
      have hy : levelPoint S (n + 1) x = y := levelPoint_crd S hk hyT
      have hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1) := by
        rw [RetainedInteriorStraddling.levelPoint_step S hk, hy]; exact hc.2.2.1
      have hSize := RetainedInteriorAveragesStep.level_size S hn
      have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
      haveI : NeZero (nn (hS S) S.mT S.k n) := ⟨by omega⟩
      rw [averaged_succ_avgM, averaged_succ_avgM, ← hAvg x μ hIn]
      apply avgM_local hRoom
      intro ν p hp hp'
      have h1 := box_point_mem_Ω S hn hRM x μ hIn p hp
      have hnk : n ≤ S.k := hn.le
      have hcL : IsLayerBond (oldSeq S n) (n, levelPoint S n p, ν) := by
        refine ⟨hnk, levelPoint_mem_lattice S hnk p, ?_, ?_, ?_⟩
        · left; change _ ∈ (oldSeq S n).Ω n; rw [oldSeq_Ω_le S le_rfl]; exact h1
        · change _ ∉ (oldSeq S n).Ω (n + 1); rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
        · change _ ∉ (oldSeq S n).Ω (n + 1); rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
      let c'' : LBond (oldSeq S n) := ⟨(n, levelPoint S n p, ν), hcL⟩
      have h := congrFun hX c''
      change averaged S X n ν (crd S n (levelPoint S n p)) = _ at h
      rw [oldData_scale_n S n _ _ c'' (lt_irrefl _)] at h
      change _ = AverageHolo.moveC (averaged S U n) B' ν (crd S n (levelPoint S n p)) at h
      rw [RetainedInteriorStraddling.levelCoordinates S hnk p] at h
      exact h
    · exfalso
      have hj2 : n + 2 ≤ j := by omega
      have hsub : S.Ω j ⊆ S.Ω (n + 2) := S.Ω_anti hj2
      rw [hΩ2] at hsub
      rcases hc.2.2.1 with h | h <;> exact hsub h

end

end RetainedUnit
end CoreLean
