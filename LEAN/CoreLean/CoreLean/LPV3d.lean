module

public import CoreLean.AA6c
public import CoreLean.P3S2
public import CoreLean.LPV2
public import CoreLean.LPV3a
public import CoreLean.LPV3b
public import CoreLean.LPV3c

@[expose] public section

/-! # `lem:layer-pair`(vi), LPV3d: the statement

`LayerPairVIStatementT` (P3S2): (i) at the chart (`layerPair_i`, with `c_dl`, `C_dl⁰`), `B ∈ 𝔤^c` (`vi_dev_lieC`) and so
`𝓗 ∈ 𝔤^c` (`chart_field_bounds`), the hypotheses of `lem:argument-admissible`(ii) on `Y^{∼−2}` (`vi_hypotheses`), the walk
condition (`vi_walk_condition`), the numbers (`vi_numbers`), and `argument_admissible_ii_T`; with `K = ψ = 0` the form
`p''` of that lemma is `J(𝐔^Y)` at the interior bonds of `Y^{∼−2}` (`Ds2_zero`, `D0_zero`).
* `layerPair_vi_T`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:layer-pair`(vi)** (see the module documentation). -/
theorem layerPair_vi_T (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : LayerPairVIStatementT (G := G) hG := by
  classical
  intro R₀ hR₀ P₀ hP₀
  obtain ⟨cdl₀, Cdl₀, hcdl₀, hCdl₀, hI⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cL, hcL, hDevL⟩ := vi_dev_lieC G hG hGc R₀
  obtain ⟨c5A, B2A, m₁A, hc5A, hB2A, hAA⟩ := argument_admissible_ii_T G hG hGc hconn R₀ hR₀
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  set K : ℝ := 1 + (R₀.L : ℝ) ^ m₁A with hKdef
  have hK1 : 1 ≤ K := by have : (0 : ℝ) ≤ (R₀.L : ℝ) ^ m₁A := by positivity
                         linarith
  have hK0 : 0 < K := by linarith
  set cdl := min (min cdl₀ (1 / (8 * Cdl₀))) cL with hcdldef
  have hcdl : 0 < cdl := lt_min (lt_min hcdl₀ (by positivity)) hcL
  have hcdlI : cdl ≤ cdl₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hcdlL : cdl ≤ cL := min_le_right _ _
  have hCc : Cdl₀ * cdl ≤ 1 / 8 := by
    have h : cdl ≤ 1 / (8 * Cdl₀) :=
      (min_le_left (min cdl₀ (1 / (8 * Cdl₀))) cL).trans (min_le_right cdl₀ (1 / (8 * Cdl₀)))
    have : Cdl₀ * cdl ≤ Cdl₀ * (1 / (8 * Cdl₀)) := mul_le_mul_of_nonneg_left h hCdl₀.le
    rwa [show Cdl₀ * (1 / (8 * Cdl₀)) = 1 / 8 by field_simp] at this
  refine ⟨cdl, 2 * (R₀.L : ℝ) ^ 3 * Cdl₀, c5A / K, K * B2A + 1,
    ((6 * R₀.L * (21 * R₀.L) * R₀.L ^ m₁A : ℕ) : ℝ), hcdl, by positivity, by positivity, by positivity, ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 hT10 mw RW hmw hMw hRW hϱs hC T' hM hR ΩD hD _ ccube cE cGam cGam' γ β RX
    hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 Y hY Ys hYs W hWs hYW SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hV hA'lie hPl0 hA0 d Ym UY p''
    Mstar 𝔔 z hz1 hz2 hz3
  have hVeq : V = supportMove U A' := funext hV
  subst hVeq
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    obtain ⟨-, -, e_R₂, -⟩ := hSame
    rw [e_R₂]; omega
  -- (i) at the chart
  obtain ⟨-, hall⟩ := hI cdl Cdl₀ hcdl hcdlI le_rfl hCc S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 Y hY Ys hYs α₀ α₁ hα₀ hα₁
    hsmall U (supportMove U A') A' hUG hA'lie rfl hPl0 hA0
  obtain ⟨-, -, -, -, -, -, hfield, hplaq, hcur⟩ := hall d
  clear hall hI
  -- `B ∈ 𝔤^c`, `𝓗 ∈ 𝔤^c`
  have hBlie := hDevL S n Q hSL hR₂2 hϱ hn h27 hmc hM2 Y hY Ys hYs α₀ α₁ hα₀ hα₁ (hsmall.trans hcdlL) U A' hUG hA'lie
    hPl0 hA0
  have hHlie := (chart_field_bounds d hBlie).1
  clear hDevL
  have hU0G : ∀ μ x, supportedConfigValue TY Yf d.U₀ μ x ∈ G.carrier := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact d.minimal.2.1.1 _
    · exact G.carrier.one_mem
  -- the hypotheses of `lem:argument-admissible`(ii)
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have hmM : S.mM ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hM2
      have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
      have h2 : 2 * (27 + S.L) ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.le_mul_of_pos_right _ h1
      omega
    have h1 : S.L ≤ S.L ^ S.mM := Nat.le_self_pow hmM S.L
    calc 2 * S.L ≤ 27 * S.L := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ S.R * S.L ^ S.mM := Nat.mul_le_mul h27 h1
  have hs0 : 0 ≤ α₀ + α₁ := by linarith only [hα₀, hα₁]
  have hCs : 0 ≤ Cdl₀ * (α₀ + α₁) := by positivity
  obtain ⟨o1, o2, o3, o4⟩ := vi_hypotheses hG hRM hn.le Y Ys W hYW (supportedConfigValue TY Yf d.U₀) d.critical d.field
    (C := Cdl₀) (s := α₀ + α₁) (α₁ := α₁) hCs hfield (fun μ ν x hμν hP => (hplaq μ ν x hμν hP).1)
    (fun μ x hb h6 => (hcur μ x hb h6).1) (fun μ x hb h6 => (hcur μ x hb h6).2) β
  have hsz := vi_walk_condition Q hMw hRW
  have h126 : 6 * S.L * (21 * S.L) * S.L ^ m₁A ≤ S.L ^ mw := by
    have h : ((6 * R₀.L * (21 * R₀.L) * R₀.L ^ m₁A : ℕ) : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact hϱs
    have h' : 6 * R₀.L * (21 * R₀.L) * R₀.L ^ m₁A ≤ S.L ^ mw := by exact_mod_cast h
    calc 6 * S.L * (21 * S.L) * S.L ^ m₁A = 6 * R₀.L * (21 * R₀.L) * R₀.L ^ m₁A := by rw [hSL]
      _ ≤ S.L ^ mw := h'
  -- the numbers
  have hMA : (2 * RW + 20) * (S.L : ℝ) * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁A ≤ K * Mstar := by
    have e : K = 1 + (S.L : ℝ) ^ m₁A := by rw [hKdef, hSLr]
    rw [e]
    exact mstar_compare S.L RW mw m₁A Q.P.m₁ S.Lpos
  have hMA0 : 0 ≤ (2 * RW + 20) * (S.L : ℝ) * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁A := by positivity
  have hw1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith only [norm_nonneg z]
  have hSL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hz1' : Mstar * (2 * (S.L : ℝ) ^ 3 * Cdl₀) * (α₀ + α₁) ≤ c5A / K := by rw [hSLr]; exact hz1
  have hz2' : 16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * (2 * (S.L : ℝ) ^ 3 * Cdl₀) * (α₀ + α₁) < γ := by
    rw [hSLr]
    have e : 16 * (R₀.L : ℝ) ^ 3 * (1 + ‖z‖) * (2 * (R₀.L : ℝ) ^ 3 * Cdl₀) * (α₀ + α₁) =
        16 * (R₀.L : ℝ) ^ 3 * (1 + ‖z‖) * (2 * (R₀.L : ℝ) ^ 3 * Cdl₀) * (α₀ + α₁) := rfl
    have h := hz2
    rw [hSLr] at h
    linarith only [h]
  have hz3' : 2 * (S.L : ℝ) ^ 2 * (K * B2A + 1) * Mstar * (2 * (S.L : ℝ) ^ 3 * Cdl₀) * (α₀ + α₁) +
      (S.L : ℝ) ^ 2 * (1 + ‖z‖) * (2 * (S.L : ℝ) ^ 3 * Cdl₀) * α₁ < cGam' := by
    have h := hz3
    rw [hSLr] at h ⊢
    linarith only [h]
  obtain ⟨n1, n2, n3⟩ := vi_numbers hSL1 hK1 hCdl₀ hs0 hα₁.le hMA hMA0 hB2A hw1 hz1' hz2' hz3'
  have hw0 : (1 : ℝ) ≤ 1 + 0 := by norm_num
  have n2' : 2 * (S.L : ℝ) ^ 2 * B2A * ((2 * RW + 20) * (S.L : ℝ) * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁A) *
      ((S.L : ℝ) ^ 3 * (Cdl₀ * (α₀ + α₁))) + (S.L : ℝ) ^ 2 * (2 * (Cdl₀ * α₁)) < cGam' := by
    have : (S.L : ℝ) ^ 2 * (2 * (Cdl₀ * α₁)) ≤ (S.L : ℝ) ^ 2 * (1 + ‖z‖) * (2 * (Cdl₀ * α₁)) := by
      have h0 : 0 ≤ (S.L : ℝ) ^ 2 * (2 * (Cdl₀ * α₁)) := by positivity
      nlinarith only [h0, hw1]
    linarith only [this, n2]
  have n3' : 16 * (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * (Cdl₀ * (α₀ + α₁))) < γ := by
    have : 16 * (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * (Cdl₀ * (α₀ + α₁))) ≤
        16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * ((S.L : ℝ) ^ 3 * (Cdl₀ * (α₀ + α₁))) := by
      have h0 : 0 ≤ 16 * (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * (Cdl₀ * (α₀ + α₁))) := by positivity
      nlinarith only [h0, hw1]
    linarith only [this, n3]
  -- `lem:argument-admissible`(ii)
  have hAAi := hAA S n hSL hn.le hS2 hT10 mw RW hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β β RX hc0 hc1 hc2 hc3
    hc48 hγ hβ le_rfl hβ1 (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y) (isCubeUnion_tildeNeg S 2 Y) W hWs
    (supportedConfigValue TY Yf d.U₀) d.field 0 0 _ _ _ _ hU0G hHlie (fun _ _ _ => by simp) o1 o2 (WalkFamilies.FormBoundOn.of_norm o3)
    (WalkFamilies.LocalSizeAt.mono (Set.inter_subset_inter_left _ Set.subset_union_left) hβ.le o4) n1 n2' n3'
  -- the form `p''` of the lemma is that of the statement
  clear hAA
  have hpeq : ∀ q : Form1 N (SequenceAverages.N0 T'),
      (∀ μ x, q μ x = if IsInteriorBond S (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ∩ latSupport S W)) μ x then
        current (PairConcrete.aC S) hG d.critical μ x else 0) → p'' = q := by
    intro q hq
    funext μ x
    rw [hq μ x]
    simp only [p'']
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  have hval : ∀ μ x, (if IsInteriorBond S (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ∩ latSupport S W)) μ x then
      (if IsInteriorBond S (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ∩ latSupport S W)) μ x then
        current (PairConcrete.aC S) hG d.critical μ x else 0) +
        (Ds2 (PairConcrete.aC S) (supportedConfigValue TY Yf d.U₀) 0 μ x -
          Ds2 (PairConcrete.aC S) (AverageHolo.moveC (supportedConfigValue TY Yf d.U₀)
            (PairConcrete.aC S • d.field)) 0 μ x) +
        (D0 (PairConcrete.aC S) (supportedConfigValue TY Yf d.U₀) 0 μ x -
          D0 (PairConcrete.aC S) (AverageHolo.moveC (supportedConfigValue TY Yf d.U₀)
            (PairConcrete.aC S • d.field)) 0 μ x) else 0) =
      if IsInteriorBond S (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ∩ latSupport S W)) μ x then
        current (PairConcrete.aC S) hG d.critical μ x else 0 := by
    intro μ x
    simp only [Ds2_zero, D0_zero, Pi.zero_apply, sub_self, add_zero]
    split_ifs <;> rfl
  have hP := hpeq _ hval
  refine ⟨?_, ?_⟩
  · have h := hAAi.1
    exact (congrArg (fun q => WalkFamilies.Admissible hD RW 𝔔 Ym ⟨UY, 0, 0, q⟩) hP).mpr h
  · have h := hAAi.2 z n2 n3
    exact (congrArg (fun q => WalkFamilies.Admissible hD RW 𝔔 Ym
      (Quad.mix (supportedConfigValue TY Yf d.U₀ : Config N (SequenceAverages.N0 T')) d.field 0 0 q z)) hP).mpr h

end RetainedSmallField
end CoreLean

end
