module

public import CoreLean.NearSetting
public import CoreLean.NearRep
public import CoreLean.NearLocal
public import CoreLean.WilsonLoop.Lattice.ConfigHol

@[expose] public section

/-! # `lem:near-data-differences`: the average as a function of the field

Proof of `lem:near-data-differences`, "The average as a function of the field" (BALABAN_CORE.tex `7b1bc7ee4571`): "For
a bond `c` as in the statement let `F_c(X) ≔ (1/i)log M^j(e^{ia₀X})(c)` for `1`-forms `X` on `𝖡_c`. By Proposition
`prop:relative-average-order`(i), (iv), and (vi) at the trivial field, `F_c` is holomorphic on the set
`a_j‖X‖_∞ < c'_4`, and `‖F_c(X)‖ ⩽ 1` for `a_j‖X‖_∞ ⩽ r_F`."

Here `F(Y)` is the deviation of `supportMove nearOne Y` (`nearF`), for data `Y` on the bonds of the support `□₀` with
values in `𝔤^c` (the complex Banach space `NearData`); the data of a near term is `B(𝐀) = F(A(𝐀)|_{□₀})` (`nearB_eq_nearF`,
the identity `hmove` of `nearB_bound`). Every bond of a domain `Ω_i` of the minimal sequence of `□₀` of the order `j`
has `i ⩽ j` (`near_seq_facts`), so that the layer bounds `a_i‖Y‖ ⩽ s` follow from `a_j‖Y‖_∞ ⩽ s`; then the deviation is
defined, in `𝔤^c`, at most `K·Ls` (`supportDeviation_bound_lieC`) and holomorphic (`supported_data_analyticAt`,
`deviation_param_analyticAt`): `nearF_facts`.
`F(Y)` at a layer bond `c` of the scale `⩾ 1` reads `Y` only on the bonds `𝖡_c` of the region of `c` (`regionBonds`, the
blocks of the ends of `c`): `nearF_region_congr` (`averaged_region_congr`).
* `NearData`, `nearF`, `nearB_eq_nearF`, `nearF_facts`, `nearF_region_congr`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge LevelsBridge AxialStraightLattice BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The data with values in `𝔤^c` on the bonds of the support `□₀` of the minimal sequence of the order `j`. -/
abbrev NearData (hG : G.LieInput) (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ)
    (hj : j ≤ S.k) : Type _ :=
  supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → G.lieCSubmodule hG

/-- **`F(Y)`**: the deviation of `e^{ia₀Y}` (moved from the trivial configuration of the support `□₀`) from the trivial
configuration, on the bonds of the layers of the minimal sequence of `□₀` of the order `j`. -/
def nearF {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ)
    (hj : j ≤ S.k) (Y : NearData hG S Q n k j hj) : LBond (nearT S Q n k j hj) → Mat :=
  supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) fun b => (Y b : Mat))

/-- **`B(𝐀) = F(A(𝐀)|_{□₀})`**, for a form `A(𝐀)` with values in `𝔤^c` on the bonds of `□₀`. -/
theorem nearB_eq_nearF {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (j : ℕ) (hj : j ≤ S.k) (h A : Form1 N (SequenceAverages.N0 S)) (Y : NearData hG S Q n k j hj)
    (hY : ∀ b, (Y b : Mat) = nearA h A b.val.1 b.val.2) :
    nearB Q n k j hj h A = nearF Q n k j hj Y := by
  have hmove : restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) =
        supportMove (nearOne S Q n k j hj) fun b => (Y b : Mat) := by
    funext b
    show expU (Complex.I • (aC S • nearA h A b.val.1 b.val.2)) * 1 =
      expU ((Complex.I * aC (nearT S Q n k j hj)) • (Y b : Mat)) * 1
    rw [hY, smul_smul]
    rfl
  unfold nearB nearF
  rw [hmove]

open Classical in
/-- **`F` is holomorphic and small** (see the module documentation): there are `c > 0` and `K ⩾ 0`, depending on `L`
and `G` only, such that for `s > 0` with `Ls ⩽ c` and `K·Ls < log 2` and data `Y` with `a_j‖Y‖_∞ ⩽ s`, `F` is
holomorphic at `Y`, `‖F(Y)‖_∞ ⩽ K·Ls`, and `F(Y)` has values in `𝔤^c`. -/
theorem nearF_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ), n + 1 ≤ S.k → ∀ (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k),
    ∀ s : ℝ, 0 < s → (S.L : ℝ) * s ≤ c → K * ((S.L : ℝ) * s) < Real.log 2 →
    ∀ Y : NearData hG S Q n k j hj, sp S.L S.k j * ‖Y‖ ≤ s →
      AnalyticAt ℂ (nearF Q n k j hj) Y ∧ ‖nearF Q n k j hj Y‖ ≤ K * ((S.L : ℝ) * s) ∧
        ∀ cb, nearF Q n k j hj Y cb ∈ G.lieC := by
  obtain ⟨c₁, K, hc₁, hK, hDev⟩ := supportDeviation_bound_lieC G hG hGc h₀ hh
  obtain ⟨cA, hcA, hDA⟩ := supported_data_analyticAt G hG hGc h₀ hh
  refine ⟨min c₁ cA, K, lt_min hc₁ hcA, hK, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj s hs0 hLs hlog Y hY
  obtain ⟨hcol, hRM, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  set Y' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat :=
    fun b => (Y b : Mat) with hY'
  have hY'l : ∀ b, Y' b ∈ G.lieC := fun b => (Y b).2
  -- the layer bounds: a bond of `Ω_i(𝖲_j)` has `i ⩽ j`, so `a_i‖Y(b)‖ ⩽ a_j‖Y‖_∞ ⩽ s`
  have hlayer : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖Y' b‖ ≤ s := by
    intro i b hb
    have hij : i ≤ j := by
      by_contra hlt
      have := hb.1.1
      rw [show (nearT S Q n k j hj).Ω i = ∅ from hempty i (by omega)] at this
      exact this
    have h1 : ‖Y' b‖ ≤ ‖Y‖ := by
      show ‖((Y b : G.lieCSubmodule hG) : Mat)‖ ≤ ‖Y‖
      exact (norm_le_pi_norm Y b)
    calc sp S.L S.k i * ‖Y' b‖ ≤ sp S.L S.k j * ‖Y‖ :=
          mul_le_mul (sp_mono (S := S) hij) h1 (norm_nonneg _) (Lattices.sp_pos S.Lpos j).le
      _ ≤ s := hY
  -- the trivial real part
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = fun _ _ => 1 := nearOne_value S Q n k j hj
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) μ ν x : Mat) - 1) ≤
        0 * (a0 (nearT S Q n k j hj) / sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := by
    intro i μ ν x _ _
    rw [hone, zero_mul]
    exact le_of_eq (by rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl,
      LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  have hone' : ∀ b, nearOne S Q n k j hj b ∈ G.carrier := fun b => by
    rw [show nearOne S Q n k j hj b = 1 from rfl]; exact G.carrier.one_mem
  have hL1 : ((nearT S Q n k j hj).L : ℝ) * s ≤ c₁ := hLs.trans (min_le_left _ _)
  have hLA : ((nearT S Q n k j hj).L : ℝ) * s ≤ cA := hLs.trans (min_le_right _ _)
  have hD := hDev (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k) hSh hcol hRM hmT
    (nearOne S Q n k j hj) hone' Y' hY'l 0 s le_rfl hs0 (by rw [mul_zero]; exact hc₁.le) hL1 hlog hPl hlayer
  obtain ⟨hdef, hbd, hmem⟩ := hD
  refine ⟨?_, hbd, hmem⟩
  -- holomorphy: the data of `supportMove` are holomorphic in the moving form, and so is the deviation
  have hDa := hDA (nearT S Q n k j hj) hSh hmT _ hcol hRM (nearOne S Q n k j hj) hone' Y' hY'l 0 s le_rfl hs0
    (by rw [mul_zero]; exact hcA.le) hLA hPl hlayer
  have hlin : AnalyticAt ℂ (fun Z : NearData hG S Q n k j hj =>
      (fun b => (Z b : Mat) : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) →
        Mat)) Y := by
    rw [analyticAt_pi_iff]
    intro b
    exact ((G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) =>
        G.lieCSubmodule hG) b)).analyticAt Y
  have hA := deviation_param_analyticAt (hG := hG) (Q := derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k))
    (P := Q.P) (hm := Q.m₁_le) (Y := cube0 S n k) (nearOne S Q n k j hj)
    (fun (Z : NearData hG S Q n k j hj) b => (Z b : Mat)) Y hlin hdef hDa
  show AnalyticAt ℂ (fun Z : NearData hG S Q n k j hj =>
    supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
      (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) fun b => (Z b : Mat))) Y
  exact hA

open Classical in
/-- **`F(Y)(c)` reads `Y` on the bonds `𝖡_c` only** (`averaged_region_congr`): data which agree on the bonds of the
region of a layer bond `c` of the scale `⩾ 1` have the same deviation at `c`. -/
theorem nearF_region_congr {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT) (cb : LBond (nearT S Q n k j hj))
    (hsc : 1 ≤ cb.scale) (Y Y' : NearData hG S Q n k j hj)
    (hYY : ∀ b, b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 → Y b = Y' b) :
    nearF Q n k j hj Y cb = nearF Q n k j hj Y' cb := by
  obtain ⟨d, hd⟩ : ∃ d, cb.scale = d + 1 := ⟨cb.scale - 1, by omega⟩
  have hjk : d + 1 ≤ (nearT S Q n k j hj).k := hd ▸ cb.2.1
  -- the moved configurations agree on the region of `cb`
  have hcfg : layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (supportMove (nearOne S Q n k j hj) fun b => (Y b : Mat))) cb =
      layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (supportMove (nearOne S Q n k j hj) fun b => (Y' b : Mat))) cb := by
    unfold layerData
    obtain ⟨⟨j', p, μ⟩, hLB⟩ := cb
    simp only [LBond.scale] at hd hsc ⊢
    subst hd
    refine averaged_region_congr (nearT S Q n k j hj) (by exact hmT) hjk μ (crd (nearT S Q n k j hj) (d + 1) p) _ _
      fun ρ x hx hx' => ?_
    unfold supportedConfigValue
    by_cases hb : (ρ, img (hS (nearT S Q n k j hj)) (baseOf (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT
        (nearT S Q n k j hj).k (fun σ => (crd (nearT S Q n k j hj) (d + 1) p σ).val) (d + 1) 0) 0 x) ∈
        supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    · simp only [hb, ↓reduceDIte]
      unfold supportMove
      exact congrArg (fun v : G.lieCSubmodule hG =>
        expU ((Complex.I * aC (nearT S Q n k j hj)) • (v : Mat)) * nearOne S Q n k j hj ⟨_, hb⟩)
        (hYY ⟨_, hb⟩ ⟨x, hx, hx', rfl⟩)
    · simp only [hb, ↓reduceDIte]
  unfold nearF supportDeviation
  by_cases hcb : cb ∈ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k))
  · simp only [hcb, ↓reduceIte]
    unfold supportDeviationMatrix supportData
    rw [hcfg]
  · simp only [hcb, ↓reduceIte]

end RetainedSmallField
end CoreLean

end
