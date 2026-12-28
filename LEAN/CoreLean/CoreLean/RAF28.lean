module

public import CoreLean.RAF7
public import CoreLean.RetainedBondProjection

@[expose] public section

/-! # `prop:action-fluctuation`, RAF28: the constraint field of the moved data as a linear map

Proof of `prop:action-fluctuation`, *the last statement*: "`𝔟 = a_n^{-1}B'` on `𝖻(𝒪)` and `B'` is holomorphic in `B`".
The constraint field of the old data with the moved field `e^{iB'}V^{(n)}` is `ΛB'`, `(ΛB')(c) = a_c^{-1}B'(c)` at the
bonds of scale `n` and `0` below (RAF7); with `B' = CB̃ − hD̃(CB̃)` it is `ΛCB̃ − R(CB̃)`, `R = Λ∘h∘D̃`,
`‖R(B)‖ ≤ ‖Λ‖·2L³C_ul‖B‖²` (`prop:unit-linearising`(ii)). `B'` vanishes off `𝖻'`.
* `constraintRowL`, `constraintRowL_apply`, `movedData`, `row_moved`, `Bprime_support`, `rem_bound`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`Λ`**: `(ΛB)(c) = a_c^{-1}B(c)` at the bonds of scale `n` of the old sequence in the Dirichlet domain, `0` at the
others. -/
def constraintRowL (S : SeqDom) (n : ℕ) {ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))} :
    Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] (retainedLayerBonds (oldSeq S n) ΩD → Mat) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun c : retainedLayerBonds (oldSeq S n) ΩD =>
      if c.val.scale = n then
        ((((c.val.ac : ℝ) : ℂ))⁻¹ • ((LinearMap.proj (crd S n c.val.val.2.1) :
          (Site (nn (hS S) S.mT S.k n) → Mat) →ₗ[ℂ] Mat) ∘ₗ
          (LinearMap.proj c.val.val.2.2 : Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] (Site (nn (hS S) S.mT S.k n) → Mat))))
      else 0)

open Classical in
theorem constraintRowL_apply (S : SeqDom) (n : ℕ) {ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))}
    (B : Form1 N (nn (hS S) S.mT S.k n))
    (c : retainedLayerBonds (oldSeq S n) ΩD) :
    constraintRowL S n B c =
      if c.val.scale = n then (((c.val.ac : ℝ) : ℂ))⁻¹ • B c.val.val.2.2 (crd S n c.val.val.2.1) else 0 := by
  simp only [constraintRowL, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs <;> rfl

/-- **The data `V_o` of the old sequence with the moved field** `e^{iB'}V^{(n)}` at scale `n`. -/
def movedData (S : SeqDom) (n : ℕ) (U : Config N (SequenceAverages.N0 S)) (B' : Form1 N (nn (hS S) S.mT S.k n)) :
    LBond (oldSeq S n) → GLN :=
  oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')

/-- **The constraint field of the moved data is `ΛB'`.** -/
theorem row_moved [NeZero N] (S : SeqDom) {n : ℕ} {ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))} (hn : n ≤ S.k)
    (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (hB' : ∀ μ x, ‖B' μ x‖ < Real.log 2) :
    (fun c : retainedLayerBonds (oldSeq S n) ΩD =>
      principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U) c.val) =
      constraintRowL S n B' := by
  funext c
  rw [constraintRowL_apply]
  exact principalConstraintField_moved S hn U B' hB' c.val

/-- **`B' = CB̃ − hD̃(CB̃)` vanishes off `𝖻'`.** -/
theorem Bprime_support {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (B : Form1 N (nn h m k j)) {ν : Fin 4} {z : FineL h m k j} (hb : (ν, z) ∉ σ.bset) : Bprime σ B ν z = 0 := by
  classical
  have hs : (ν, z) ∉ σ.bStar := fun h' => hb h'.1
  have hc : (ν, z) ∉ σ.central := by
    rintro ⟨c, hc, hcb⟩
    exact hb (hcb ▸ σ.central_mem c hc)
  have h1 : σ.restrictStar B ν z = 0 := by simp only [CoordSetting.restrictStar, hs, if_false]
  simp only [Bprime, CoordSetting.Cmap, Pi.sub_apply, h1, hmap_apply_not_central σ _ hc, sub_zero]

/-- **`‖Λ h D̃(B)‖ ≤ ‖Λ‖·2L³C_ul‖B‖²`.** -/
theorem rem_bound [NeZero N] (S : SeqDom) {n : ℕ} {G : GaugeGroup N} {rM : ℝ}
    {ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hj : n < S.k)
    (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ‖B‖ ≤ a7 (hS S) rM) :
    ‖constraintRowL (ΩD := ΩD) S n (σ.hmap (Dset σ (a7 (hS S) rM) B))‖ ≤
      ‖constraintRowL (N := N) (ΩD := ΩD) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖ ^ 2 := by
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hD := (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.1 B hB
  have hh' := norm_hmap_le σ hh hm hj hrM (M := Cul (hS S) rM * ‖B‖ ^ 2) (by positivity) (fun c _ => hD c)
  calc ‖constraintRowL (ΩD := ΩD) S n (σ.hmap (Dset σ (a7 (hS S) rM) B))‖
      ≤ ‖constraintRowL (N := N) (ΩD := ΩD) S n‖ * ‖σ.hmap (Dset σ (a7 (hS S) rM) B)‖ := (constraintRowL (ΩD := ΩD) S n).le_opNorm _
    _ ≤ ‖constraintRowL (N := N) (ΩD := ΩD) S n‖ * (2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ‖B‖ ^ 2)) := by gcongr
    _ = ‖constraintRowL (N := N) (ΩD := ΩD) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖ ^ 2 := by ring

end

end RetainedUnit
end CoreLean
