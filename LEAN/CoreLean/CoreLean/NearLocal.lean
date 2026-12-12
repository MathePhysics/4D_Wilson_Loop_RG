import CoreLean.NearSecond
import CoreLean.P3B26b
import CoreLean.P3B18
import CoreLean.P3B19

/-! # `prop:near-pairs`, NP7: the deviation at a layer bond reads the form on the region of the bond

Proof of `prop:near-pairs`, `eq:near-data`: "Let `c` be a bond of a layer `i` of `𝖲_j`, and `𝖡_c` the bonds of `T^{(0)}`
in the blocks of its ends … `a_i‖A(𝐀)‖_{∞,𝖡_c}` is at most twice the sum of these bounds, and by Proposition
`prop:relative-average-order`(i) and (vi) … `‖B(0)(c)‖ ⩽ C(a_i/a_{n+1})Mα'₀` if `𝖡_c ⊂ □^{∼4}`." The bound at `c` needs
the form only on the bonds `𝖡_c` of the region of `c`.

* `averaged_region_congr`: the average at a layer bond of the scale `d + 1` depends only on the configuration on the bonds
  of the region of the bond (the fine points `img (baseOf …) 0 x`, `Rg (hS T) (d + 1) μ 0 x`): `coneB_of_region` and
  `SFLocality.Mpow_local`.
* `deviation_local`: for the move `e^{ia₀A'}U` at a layer bond `cb` of the scale `d + 1`, the matrix `A ∈ 𝔤^c` with
  `M^{d+1}(e^{ia₀A'}U)(cb) = e^{iA}M^{d+1}(U)(cb)` exists with `‖A‖ ⩽ K·Lα_loc`, `α_loc` the layer bound of `A'` on the
  bonds of the region of `cb` only (`regionBonds`): `supported_deviation_lieC` for the form cut off to the region, whose
  move has the same average at `cb` (`averaged_region_congr`).
* `supportDeviation_local`: the deviation `B(cb)` of `lem:support-moved-minimiser` at a layer bond of the scale `⩾ 1` is
  at most `K·Lα_loc` (`deviation_local`; `(1/i)log e^{iA} = A` for `‖A‖ < log 2`, as in `supportDeviation_bound_lieC`).
* `levels_size`, `averaged_region_congr`, `regionBonds`, `deviation_local`, `supportDeviation_local`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedInteriorStraddling
  RelativeAverage AxialReference LatticePaths RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal AxialStraightLattice
  BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete BlockFormDirichlet SequenceOperators
  RetainedVariational StepCubes Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Level[" T ", " j "]" => Site (nn (hS T) (SeqDom.mT T) (SeqDom.k T) j)

/-- The sizes of the levels. -/
theorem levels_size (T : SeqDom) (hmT : 2 ≤ T.mT) : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
  intro l
  have hExp : 2 ≤ T.mT + (T.k - l) := by omega
  have hPow := Nat.pow_le_pow_right T.Lpos hExp
  have hL := L_eq T
  have h3 := T.three_le_L
  change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
  rw [nn, ← L_eq]
  nlinarith only [hL, h3, hPow]

/-- **The average at a layer bond reads the configuration on the region of the bond.** -/
theorem averaged_region_congr (T : SeqDom) (hmT : 2 ≤ T.mT) {d : ℕ} (hjk : d + 1 ≤ T.k) (μ : Fin 4) (y : Level[T, d + 1])
    (F F' : Config N (SequenceAverages.N0 T))
    (hFF : ∀ ρ x, Rg (hS T) (d + 1) μ 0 x → Rg (hS T) (d + 1) μ 0 (x + Pi.single ρ 1) →
      F ρ (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x) =
        F' ρ (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x)) :
    averaged T F (d + 1) μ y = averaged T F' (d + 1) μ y := by
  have hSizeAll := levels_size T hmT
  have hCone := coneB_of_region (hS T) T.mT T.k (d + 1) μ hjk hSizeAll (fun σ => (y σ).val)
    (fun ν z => F ν z = F' ν z) (fun ρ x _ r₀ r₁ => by
      rw [pow_zero, one_smul] at r₁
      exact hFF ρ x r₀ r₁)
  have hTop : baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) (d + 1) = y := by
    funext σ; simp [baseOf]
  have H := SFLocality.Mpow_local hSizeAll F F' (d + 1) μ _ hCone
  rw [hTop] at H
  exact H

/-- The bonds of the region of a layer bond `(j, p, μ)` of the scale `j ⩾ 1`. -/
def regionBonds (T : SeqDom) (j : ℕ) (p : Tor (ellT T.L T.mT)) (μ : Fin 4) : Set (Fin 4 × Fine[T]) :=
  {b | ∃ x, Rg (hS T) j μ 0 x ∧ Rg (hS T) j μ 0 (x + Pi.single b.1 1) ∧
    b.2 = img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T j p σ).val) j 0) 0 x}

open Classical in
/-- **The deviation at a layer bond, from the form on the region of the bond.** -/
theorem deviation_local (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (T : SeqDom), hS T = h → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → 2 ≤ T.mT → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      ∀ cb ∈ retainedLayerBonds T (T.ef '' W), 1 ≤ cb.scale →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        b.val ∈ regionBonds T cb.scale cb.val.2.1 cb.val.2.2 → sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∃ A ∈ G.lieC,
        layerData T (supportedConfigValue T W (supportMove U A')) cb =
          expU (Complex.I • A) * layerData T (supportedConfigValue T W U) cb ∧
        ‖A‖ ≤ K * ((T.L : ℝ) * α₁) := by
  obtain ⟨c, K, hc, hK, hD⟩ := supported_deviation_lieC G hG hGc h hh
  refine ⟨c, K, hc, hK, ?_⟩
  intro T hTh W hW hRM hmT U hUG A' hA'l α₀ α₁ hα₀ hα₁ hαc hα₁c hPl cb hcb hsc hA
  -- the form cut off to the region of `cb`
  let A'' : supportBondSet T W → Mat := fun b =>
    if b.val ∈ regionBonds T cb.scale cb.val.2.1 cb.val.2.2 then A' b else 0
  have hA''l : ∀ b, A'' b ∈ G.lieC := fun b => by
    simp only [A'']
    split_ifs
    · exact hA'l b
    · exact (G.lieCSubmodule hG).zero_mem
  have hA'' : ∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
      sp T.L T.k i * ‖A'' b‖ ≤ α₁ := fun i b hb => by
    simp only [A'']
    split_ifs with hr
    · exact hA i b hb hr
    · rw [norm_zero, mul_zero]; exact hα₁.le
  obtain ⟨A, hAl, hAeq, hAn⟩ := hD T hTh W hW hRM hmT U hUG A'' hA''l α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA'' cb hcb
  refine ⟨A, hAl, ?_, hAn⟩
  rw [← hAeq]
  -- the averages at `cb` agree
  obtain ⟨⟨j, p, μ⟩, hLB⟩ := cb
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by change 1 ≤ j at hsc; omega⟩
  have hjk : d + 1 ≤ T.k := hLB.1
  change averaged T _ (d + 1) μ (crd T (d + 1) p) = averaged T _ (d + 1) μ (crd T (d + 1) p)
  refine averaged_region_congr T hmT hjk μ _ _ _ fun ρ x r₀ r₁ => ?_
  have hreg : (ρ, img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T (d + 1) p σ).val) (d + 1) 0) 0 x) ∈
      regionBonds T (d + 1) p μ := ⟨x, r₀, r₁, rfl⟩
  unfold supportedConfigValue
  split_ifs with hb
  · show expU ((Complex.I * aC T) • A' ⟨_, hb⟩) * U ⟨_, hb⟩ = expU ((Complex.I * aC T) • A'' ⟨_, hb⟩) * U ⟨_, hb⟩
    simp only [A'']
    split_ifs with hr
    · rfl
    · exact absurd hreg hr
  · rfl

open Classical in
/-- **The deviation at a layer bond of the scale `⩾ 1`, from the form on the region of the bond**: `‖B(cb)‖ ⩽ K·Lα_loc`
(`deviation_local`; the deviation is `(1/i)log` of `e^{iA}`, which is `A` for `‖A‖ < log 2`). -/
theorem supportDeviation_local (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (Q : SeqDom) (P : DerivedConstants hG Q.L)
      (hm : P.m₁ ≤ Q.mM) (Y : Set (Tor (ellT Q.L Q.mT))), hS Q = h →
      SupportCollar (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) →
      2 * Q.L ≤ (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)).R *
        Q.L ^ (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)).mM → 2 ≤ Q.mT →
      ∀ (U : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (Q.L : ℝ) ^ 2 * α₀ ≤ c → (Q.L : ℝ) * α₁ ≤ c →
      K * ((Q.L : ℝ) * α₁) < Real.log 2 →
      (∀ i μ ν x, μ ≠ ν → PlaqIn ((retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)).ef ⁻¹'
          (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)).Ω i ∩
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y)) μ ν x →
        hs ((plaq (supportedConfigValue (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) U) μ ν x : Mat) - 1) ≤
          α₀ * (a0 Q / sp Q.L Q.k i) ^ 2) →
      ∀ cb ∈ retainedLayerBonds (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ''
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y)), 1 ≤ cb.scale →
      (∀ i (b : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y)),
        b.val ∈ supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
          ((retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)).ef ⁻¹'
            (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)).Ω i ∩
            (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y)) →
        b.val ∈ regionBonds (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) cb.scale cb.val.2.1
          cb.val.2.2 → sp Q.L Q.k i * ‖A' b‖ ≤ α₁) →
      ‖supportDeviation hG Q P hm Y U (supportMove U A') cb‖ ≤ K * ((Q.L : ℝ) * α₁) := by
  obtain ⟨c, K, hc, hK, hD⟩ := deviation_local G hG hGc h hh
  refine ⟨c, K, hc, hK, ?_⟩
  intro Q P hm Y hQh hcol hRM hmT U hUG A' hA'l α₀ α₁ hα₀ hα₁ hαc hα₁c hlog hPl cb hcb hsc hA
  obtain ⟨A, -, hAeq, hAn⟩ := hD (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) hQh _ hcol hRM hmT U hUG A'
    hA'l α₀ α₁ hα₀ hα₁ hαc hα₁c hPl cb hcb hsc hA
  have hsmall : ‖Complex.I • A‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hAn.trans_lt hlog
  have hmat : supportDeviationMatrix hG Q P hm Y U (supportMove U A') cb = NormedSpace.exp (Complex.I • A) := by
    unfold supportDeviationMatrix supportData
    rw [hAeq, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, expU_val]
  unfold supportDeviation
  rw [if_pos hcb, hmat, principalLog_eq_LogM (norm_exp_sub_one_lt_one hsmall), LogM_exp hsmall, smul_smul]
  have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hII, one_smul]
  exact hAn

end RetainedSmallField
end CoreLean

end
