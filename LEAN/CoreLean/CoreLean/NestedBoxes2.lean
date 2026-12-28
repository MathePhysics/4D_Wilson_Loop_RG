module

public import CoreLean.NearDerivDecay
public import CoreLean.NearChartOrbit

@[expose] public section

/-! # `lem:nested-boxes`: the gauge transformation of the chart near the smaller box

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i): "The transformation `w_B` is that of a gauged move of
the trivial configuration, which is in the axial gauge, by the form `𝓗(B)` (Lemma `lem:admissible-explicit`(iii)), and
Lemma `lem:gauged-bound` on the block `Δ(y)` gives `‖w_B(x) − id‖ ⩽ C_{gm}a_j‖𝓗(B)‖_{∞,Δ(y)}` … at the points `x` … in the
block, provided that `C_𝓗σ(B) ⩽ c_{gm}`."

The gauge `u(B)` of the chart (`zoneGauge`) is the principal admissible transformation of `e^{ia₀𝓗(B)}` over the trivial
configuration, which is the transformation of the admissible pair `(id, 0, 𝓗(B))` (its clause `principal`); the size
clause of the admissible pair gives, at the sites of a determining block `Δ(p)` of the scale `⩾ 1`,
`‖u(B)(x) − id‖ ⩽ 12C₁t_p` with `t_p = a_{j(p)}sup_{Δ(p)}‖𝓗(B)‖` (`admissibleBlockFieldSize`), local to the block, as in
`cube_w_Ad`. The admissible pair is obtained from `retained_admissible_pair_small_fields_all_scales`, whose hypothesis is
the smallness of `𝓗(B)` on the whole torus, `vectorBlockSpacing·‖𝓗(B)‖ ⩽ c_{small}/2`; it follows from the bound
`C_mm‖B‖_∞` of the chart (`RetainedSupportMovedMinimiserAt`) for `‖B‖_∞ ⩽ r_g`. This smallness of `‖B‖_∞` replaces the
local hypothesis `C_𝓗σ(B) ⩽ c_{gm}` of the core; the bound itself is local.
* `zoneGauge_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths LatticeKappa RelativeAverage
  PairConcrete RetainedGauge WalkLocal AverageHolo RetainedAdmissiblePair RetainedVariational BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`‖u(B)(x) − id‖ ⩽ C_g t_p` at the sites of a determining block** (see the module documentation). -/
theorem zoneGauge_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ rg Cg Pg : ℝ, 0 < rg ∧ 0 ≤ Cg ∧ 0 < Pg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
    ∀ (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat),
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B‖ ≤ rg → (∀ cb, B cb ∈ G.lieC) →
    ∀ p : BPt (zoneT S Q Z' j hj), 1 ≤ p.val.1 →
      Pg * admissibleBlockFieldSize (zoneT S Q Z' j hj) p (zoneH c' B) ≤ 1 →
    ∀ x : Site (SequenceAverages.N0 (zoneT S Q Z' j hj)),
      (zoneT S Q Z' j hj).ef x ∈ (zoneT S Q Z' j hj).Δy p.val →
      ‖((zoneGauge c' B x : Matˣ) : Mat) - 1‖ ≤ Cg * admissibleBlockFieldSize (zoneT S Q Z' j hj) p (zoneH c' B) := by
  classical
  have hh : 1 ≤ hS R₀ := by change 1 ≤ (R₀.L - 1) / 2; have := R₀.three_le_L; omega
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hcS, hC₁, hC₂, -, -, -, hField⟩ :=
    retained_admissible_pair_small_fields_all_scales G hGc (hS R₀) hh (r₀ := 1) one_pos
  refine ⟨cSmall / (2 * (|P₀.Cmm| + 1)), 12 * C₁, pairSizeConstant c₄ C₁ C₂, by positivity, by positivity,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro S Q hSL hSame hϱ hM Z' j hj1 hj hZ' c' B hBr hBg hBl p hp hPt x hx
  obtain ⟨-, hRM, hSh, -, -, -, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ'
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  -- the bound of `𝓗(B)` of the chart
  obtain ⟨-, -, hAll⟩ := c'.move
  obtain ⟨-, -, -, -, -, hland, -⟩ := hAll B hBr hBl
  have hn₃ : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Site (SequenceAverages.N0 (zoneT S Q Z' j hj)) → Mat),
      0 ≤ landauValueNorm (S := zoneT S Q Z' j hj) (fun _ => 1) (-3) f := fun f => landauValueNorm_nonneg _ f
  have hland' : landauFieldNorm (S := zoneT S Q Z' j hj)
      (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
      (fun _ => 1) (zoneH c' B) ≤ Q.P.Cmm * ‖B‖ := by
    have h1 := hn₃ (Ds2 (aC (zoneT S Q Z' j hj))
      (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
      (D1 (aC (zoneT S Q Z' j hj))
        (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
        (zoneH c' B)))
    have h2 := hn₃ (fun i => Lap (aC (zoneT S Q Z' j hj))
      (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
      (zoneH c' B i))
    have hland2 : landauFieldNorm (S := zoneT S Q Z' j hj)
        (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
        (fun _ => 1) (zoneH c' B) +
        landauValueNorm (S := zoneT S Q Z' j hj) (fun _ => 1) (-3) (Ds2 (aC (zoneT S Q Z' j hj))
          (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
          (D1 (aC (zoneT S Q Z' j hj))
            (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
            (zoneH c' B))) +
        landauValueNorm (S := zoneT S Q Z' j hj) (fun _ => 1) (-3) (fun i => Lap (aC (zoneT S Q Z' j hj))
          (supportedConfigValue (zoneT S Q Z' j hj) (SeqDom.ef (zoneT S Q Z' j hj) ⁻¹' Z') (zoneOne S Q Z' j hj))
          (zoneH c' B i)) ≤ Q.P.Cmm * ‖B‖ := hland
    linarith only [hland2, h1, h2]
  have hsz : ∀ μ y, vectorBlockSpacing (zoneT S Q Z' j hj) y *
      ‖(0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z' j hj))) μ y‖ ≤
      cSmall / 2 ∧ vectorBlockSpacing (zoneT S Q Z' j hj) y * ‖zoneH c' B μ y‖ ≤ cSmall / 2 := fun μ y => by
    refine ⟨?_, ?_⟩
    · rw [show ‖(0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z' j hj))) μ y‖ = 0 by simp, mul_zero]
      positivity
    have h1 := le_landauValueNorm (S := zoneT S Q Z' j hj) (fun _ => 1) (-1) (zoneH c' B) μ y
    rw [neg_neg, Real.rpow_one] at h1
    simp only [landauSiteWeight, one_mul] at h1
    have h2 : landauValueNorm (S := zoneT S Q Z' j hj) (fun _ => 1) (-1) (zoneH c' B) ≤ Q.P.Cmm * ‖B‖ :=
      (le_max_left _ _).trans hland'
    have h3 : Q.P.Cmm * ‖B‖ ≤ cSmall / 2 := by
      rw [e_Cmm]
      have hB0 := norm_nonneg B
      have hc1 : 0 < |P₀.Cmm| + 1 := by positivity
      have h4 : |P₀.Cmm| * ‖B‖ ≤ (|P₀.Cmm| + 1) * (cSmall / (2 * (|P₀.Cmm| + 1))) := by
        have : ‖B‖ ≤ cSmall / (2 * (|P₀.Cmm| + 1)) := hBg
        nlinarith only [this, hB0, abs_nonneg P₀.Cmm]
      have e : (|P₀.Cmm| + 1) * (cSmall / (2 * (|P₀.Cmm| + 1))) = cSmall / 2 := by field_simp
      have h5 : P₀.Cmm * ‖B‖ ≤ |P₀.Cmm| * ‖B‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
      linarith only [h4, e, h5]
    exact h1.trans (h2.trans h3)
  have hRMr : 2 * ((zoneT S Q Z' j hj).L : ℝ) ≤
      (((zoneT S Q Z' j hj).R * (zoneT S Q Z' j hj).L ^ (zoneT S Q Z' j hj).mM : ℕ) : ℝ) := by
    exact_mod_cast hRM
  have hP := (hField (zoneT S Q Z' j hj) hSh hRMr (fun _ _ => 1) 0 (zoneH c' B) 0 le_rfl
    (by rw [mul_zero]; exact hcS.le) (fun μ x => G.carrier.one_mem) (fun i _ μ ν y _ _ => by
      rw [show plaq ((fun _ _ => 1) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))) μ ν y = 1 from
        plaq_one μ ν y, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity) hsz).1
  have ht0 : admissibleBlockFieldSize (zoneT S Q Z' j hj) p (0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z' j hj))) =
      0 := by
    unfold admissibleBlockFieldSize
    have : {r : ℝ | ∃ (μ : Fin 4) (y : Site (SequenceAverages.N0 (zoneT S Q Z' j hj))),
        (zoneT S Q Z' j hj).ef y ∈ (zoneT S Q Z' j hj).Δy p.val ∧
        (zoneT S Q Z' j hj).ef (y + unit _ μ) ∈ (zoneT S Q Z' j hj).Δy p.val ∧
          r = ‖(0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z' j hj))) μ y‖} ⊆ {0} := by
      rintro r ⟨μ, y, -, -, rfl⟩; simp
    rcases Set.subset_singleton_iff_eq.1 this with h0 | h0 <;> rw [h0] <;> simp
  have hsize := hP.size p hp hPt (by rw [ht0, mul_zero]; exact zero_le_one) x hx
  have hprin := hP.principal x
  simp only [smul_zero, AverageHolo.moveC_zero] at hprin
  have hz : zoneGauge c' B x = pairTransformation (zoneT S Q Z' j hj) (fun _ _ => 1) 0 (zoneH c' B) x := by
    rw [← hprin]
    unfold zoneGauge zoneE
    rw [zoneOne_value S Q Z' hj]
    rfl
  rw [hz]
  exact hsize.1

end RetainedSmallField
end CoreLean

end
