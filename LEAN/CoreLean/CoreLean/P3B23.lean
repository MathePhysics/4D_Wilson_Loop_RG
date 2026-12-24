module

public import CoreLean.P3B22c
public import CoreLean.RetainedTwoMovesGauge
public import CoreLean.P3B4

@[expose] public section

/-! # `lem:layer-pair`(i), P3B23: the bound of `w_B`

`w_B` is the principal admissible transformation of the move of `U₀` by `𝓗` (`SupportChart.wB`). By
`retained_two_moves_principal_gauge_bound` with the moves `0` and `𝓗` (`lem:gauged-bound`, through the admissible pair
of the block), on the determining block `Δ(y)` of a point `y` of the layer `j`,
`‖w_B - id‖ ≤ C a_j sup_{Δ(y)} ‖𝓗‖`; the sites of `Δ(y)` are within `a_j/2` of `y`, hence in `Ω_{j-1}`, with units at
least `a_j/L`, so that `a_j‖𝓗‖ ≤ L ℓ‖𝓗‖ ≤ L C_mm‖B‖` (P3B22b). The plaquette charts of the blocks come from the
regularity `B₃ε₁` of `U₀` (`blockCharts_of_supported`).
* `vectorBlockSpacing_ge_of_block`, `chart_wB_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The units of the sites of a determining block of the layer `j` are at least `a_j/L`. -/
theorem vectorBlockSpacing_ge_of_block (T : SeqDom) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) (p : BPt T)
    (z : Site (SequenceAverages.N0 T)) (hz : T.ef z ∈ T.Δy p.val) :
    sp T.L T.k p.val.1 ≤ T.L * vectorBlockSpacing T z := by
  obtain ⟨⟨j, y⟩, hjk, hyΓ⟩ := p
  change T.ef z ∈ T.Δy (j, y) at hz
  change sp T.L T.k j ≤ _
  have hd := T.mem_Δ_dist hz
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hLpos : (0 : ℝ) < T.L := by linarith
  have hsp_succ (i : ℕ) : sp T.L T.k (i + 1) = T.L * sp T.L T.k i := by
    simp only [Lattices.sp, pow_succ]; ring
  have hvb : ∀ i, z ∈ T.toDomSeq.Ω i → sp T.L T.k i ≤ vectorBlockSpacing T z := by
    intro i hi
    have h := (T.toDomSeq.mem_iff z i).1 hi
    unfold vectorBlockSpacing
    simp only [Lattices.sp, a0]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h) (eta_pos (k := T.k) T.Lpos).le
  rcases Nat.lt_or_ge j 2 with hj | hj
  · -- `a_j ≤ L a₀ ≤ L ℓ(z)`
    have h1 : sp T.L T.k j ≤ T.L * sp T.L T.k 0 := by
      interval_cases j
      · have := Lattices.sp_pos (k := T.k) T.Lpos 0; nlinarith
      · rw [hsp_succ]
    have h2 : sp T.L T.k 0 ≤ vectorBlockSpacing T z := hvb 0 (by
      change T.ef z ∈ T.Ω 0; rw [T.Ω_zero]; trivial)
    nlinarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hy : y ∈ T.Ω (i + 1) := hyΓ.1.1
    have hzΩ : T.ef z ∈ T.Ω i := by
      by_contra hzn
      have hk : i < T.k := by omega
      have hsep := T.sep i (by omega) hk ⟨_, hzn⟩ ⟨_, hy⟩
      have h2 := setDist_le (show T.ef z ∈ (T.Ω i)ᶜ from hzn) hy
      have hRMr : (2 : ℝ) * T.L ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
      have hspi := Lattices.sp_pos (k := T.k) T.Lpos i
      rw [hsp_succ] at hd
      nlinarith
    have h1 := hvb i hzΩ
    rw [hsp_succ]
    exact mul_le_mul_of_nonneg_left h1 hLpos.le

/-- **The bound of `w_B`** (see the module documentation). -/
theorem chart_wB_bound (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
      (d : SupportChart hG Q P hm Y U V),
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      hS T = h → SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ {α : ℝ}, 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ 2 * r → SupportedRegularField T hG Yf d.U₀ α →
      (∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC) →
      (T.L : ℝ) * (P.Cmm * ‖supportDeviation hG Q P hm Y U V‖) ≤ r / 2 →
      ∀ x, ‖(d.wB x : Mat) - 1‖ ≤ C * ((T.L : ℝ) * (P.Cmm * ‖supportDeviation hG Q P hm Y U V‖)) := by
  obtain ⟨r, C, hr, hC, hTwo⟩ := retained_two_moves_principal_gauge_bound G hGc h hh
  refine ⟨r, C, hr, hC, ?_⟩
  intro hG Q P hm Y U V d T Yf hTh hcol hRM α hα hαr hreg hBlie hsmall x
  set ρ := P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ with hρdef
  let U₀ := supportedConfigValue T Yf d.U₀
  have hU0 : LatticeKappa.IsGField G U₀ := by
    intro ρ' z
    change supportedConfigValue T Yf d.U₀ ρ' z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hRM' : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hPla : ∀ p : BPt T, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart T p U₀ α :=
    fun p hp => blockCharts_of_supported hG hcol hRM' hα hreg p hp
  obtain ⟨-, hFB⟩ := chart_field_bounds d hBlie
  have hL : (0 : ℝ) ≤ T.L := by positivity
  let p := determiningBlockOfFine T x
  have hxp : T.ef x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  have hK : ∀ i z, T.ef z ∈ T.Δy p.val → T.ef (z + unit _ i) ∈ T.Δy p.val →
      let a := sp T.L T.k p.val.1
      a * ‖(0 : Form1 N (SequenceAverages.N0 T)) i z‖ ≤ r / 2 ∧ a * ‖d.field i z‖ ≤ r / 2 ∧
        a * ‖(d.field - 0) i z‖ ≤ (T.L : ℝ) * ρ := by
    intro i z hz _ a
    have hb : a * ‖d.field i z‖ ≤ (T.L : ℝ) * ρ := by
      have h1 := vectorBlockSpacing_ge_of_block T hRM p z hz
      have h2 := (hFB z i i).1
      calc a * ‖d.field i z‖ ≤ (T.L * vectorBlockSpacing T z) * ‖d.field i z‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = T.L * (vectorBlockSpacing T z * ‖d.field i z‖) := by ring
        _ ≤ T.L * ρ := mul_le_mul_of_nonneg_left h2 hL
    refine ⟨?_, hb.trans hsmall, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity
    · simpa only [sub_zero] using hb
  have hρ0 : 0 ≤ (T.L : ℝ) * ρ := by
    have hCmm : 0 ≤ P.Cmm := P.B₆_nonneg.trans P.B₆_le
    positivity
  obtain ⟨hw, -⟩ := hTwo T hTh U₀ α hα hαr hU0 hPla p 0 d.field ((T.L : ℝ) * ρ) hρ0 hK x hxp
  have hw1 : principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • (0 : Form1 N _))) =
      fun _ => 1 := by
    rw [smul_zero, AverageHolo.moveC_zero, principalAdmissibleTransformation_self]
  have hwB : d.wB x = retainedTwoMovesGauge (S := T)
      (principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • (0 : Form1 N _))))
      (principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • d.field))) x := by
    rw [hw1]
    simp only [retainedTwoMovesGauge, inv_one, mul_one]
    rfl
  rw [hwB]
  exact hw

end CoreLean.RetainedSmallField

end
