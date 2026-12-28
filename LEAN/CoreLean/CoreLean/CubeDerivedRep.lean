module

public import CoreLean.CubeIdentityRep

@[expose] public section

/-! # `prop:cube-gauge`, CG10d: the derived minimiser of a representative is the configuration of a chart

At a representative `(e^{ia₀A'}U, 𝐉)` of `𝔘^c_{n+1}(□₀; α'₀, α'₁)` with `M(α'₀ + α'₁) ≤ c₁₁`, the pair restricted to the
bonds of `T_□` is the move of the restricted base `U` by the form `A'` read on the bonds of `T_□`
(`restrict_pair_eq_move`); the facts of the deviation at the base `U` (`cube_dev_explicit`, with `c₀ = α'₀` and
`c₁ = ρ > α'₁ ≥ a_{n+1}‖A'‖`) give the deviation `B` with values in `𝔤^c` and `‖B‖ ≤ KLρ`, below the radius
`C_d(2L²α'₀ + 2(K + 1)Lρ)` of the charts of `cube_chart_explicit`, which give a chart (`cube_derived_rep`). These are the
hypotheses of `cubeDerived_axial`: `𝐔₀` is in the axial gauge.
* `cube_derived_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **A chart of the derived minimiser at a representative, and the values of its deviation.** -/
theorem cube_derived_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))) ∧
      (∀ cb, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) cb ∈
          G.lieC) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cD, K, hcD, hK, hDev⟩ := cube_dev_explicit G hG hGc R₀ P₀ hP₀
  obtain ⟨cax, hcax, -⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cC, hcC, hCh⟩ := cube_chart_explicit G hG hGc hconn R₀ P₀ hP₀ hcax hK
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨c₀, hc₀, hSm⟩ := cube_smallness N hL1 (lt_min hcD hcC) one_pos one_pos hK
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm q U A' hq
  have hLL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha := a0_pos S
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hr0 : 0 < a0 S / sp S.L S.k (n + 1) := div_pos ha hsp
  have hr1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hℓr := (side_ratio S n).trans (congrArg (fun t : ℝ => 12 * (S.L : ℝ) ^ S.mM / t) hLL)
  obtain ⟨hρα, hρ0, -, -, h1, h2, -⟩ :=
    hSm c₁₁ hc₁₁ hc₁₁₀ (ℓ := 2 * (6 * S.L ^ (S.mM + n))) hM1 hr0 hr1 hℓr hα₀ hα₁ hsm
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = 2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  rw [← hρd] at hρα hρ0 h2
  rw [← hLL] at h1 h2
  have hqe : q = cubeMkPair n k A' U q.2 := Prod.ext (funext hq.rep) rfl
  -- the bonds of `A'`
  have bondA : ∀ b : XBonds S (cube0 S n k), sp S.L S.k (n + 1) * ‖A' b‖ ≤ ρ := fun b => by
    have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
        sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
        (a := b.val) b.2
    rw [formValue_on S A' b.2] at h1
    exact ((mul_le_mul_of_nonneg_left h1 hsp.le).trans hq.form_sup).trans hρα.le
  have hUG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S (cube0 S n k)) U) := fun μ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have hdev := hDev S Q hSL hSame hϱ hM n hn k (supportedConfigValue S (fineSet S (cube0 S n k)) U) hUG α₀ ρ hα₀
    hρ0 (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _)) hq.real_plaq
    (formT S Q n hn k A') (formT_mem Q n hn k hq.form_mem) (fun b => bondA ⟨b.val, b.2⟩)
  obtain ⟨hex, -⟩ := hCh S Q hSL hSame hϱ hM n hn k (supportedConfigValue S (fineSet S (cube0 S n k)) U) hUG α₀ ρ
    hα₀ hρ0 (h1.trans (min_le_right _ _)) (h2.trans (min_le_right _ _)) hq.real_plaq
  have hpair : restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q) =
      supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A') := by
    rw [hqe]; exact restrict_pair_eq_move Q n hn k U q.2 A'
  -- the radius of the charts
  have hLρ : 0 < (S.L : ℝ) * ρ := mul_pos (by exact_mod_cast S.Lpos) hρ0
  have hL2α : 0 ≤ (S.L : ℝ) ^ 2 * α₀ := by positivity
  have hKLρ : 0 ≤ K * ((S.L : ℝ) * ρ) := mul_nonneg hK hLρ.le
  have hKless : K * ((S.L : ℝ) * ρ) < 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ) := by
    have e : 2 * (K + 1) * ((S.L : ℝ) * ρ) = 2 * (K * ((S.L : ℝ) * ρ)) + 2 * ((S.L : ℝ) * ρ) := by ring
    rw [e]; linarith only [hLρ, hL2α, hKLρ]
  have hrad : K * ((S.L : ℝ) * ρ) < Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ)) :=
    lt_of_lt_of_le hKless (le_mul_of_one_le_left (by linarith only [hKless, hKLρ]) Q.P.one_le_C_d)
  have hdef := hdev.1
  have hnorm := hdev.2.1
  have hlie := hdev.2.2.1
  rw [← hpair] at hdef hnorm hlie
  obtain ⟨d, -⟩ := hex _ hdef (lt_of_le_of_lt hnorm hrad)
  exact ⟨⟨d.toDerived⟩, hlie⟩

end RetainedSmallField
end CoreLean

end
