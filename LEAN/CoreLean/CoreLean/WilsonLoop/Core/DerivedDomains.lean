module

public import CoreLean.WilsonLoop.Core.StepArgJoined
public import CoreLean.PairSpaceGauge

@[expose] public section

/-!
# The derived configurations under a change of the domains of the reference sequence

Core, `def:derived-minimiser`, `def:pair-space`(iv): the derived configuration `U_{m,Z}(𝐔; U)` is formed over the minimal sequence of `Z`, which reads the lattice and the constants. It is
defined with a choice of a chart; on the bonds of `Z` it is the configuration of every chart (`derivedMinimiser_eq_chart`), and the charts for two sequences on one torus are the same.
So the condition (iv) of the spaces of pairs is the same for both.

* `derivedMinimiser_domains`: the derived configurations for two sequences agree on the bonds of `Z`.
* `derivedBounds_domains`: the condition (iv) holds for one if it holds for the other.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational RetainedGauge
  MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal WalkFamilies RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derived configurations over two sequences agree on the bonds of the domain.** -/
theorem derivedMinimiser_domains (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ R' hR' Ω' h0 h1 h2 h3 h4 (l : ℕ) (hl : l ≤ S.k) (j' : ℕ), 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k → ∀ (Z : Set (Tor (ellT S.L S.mT))),
      IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Z) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ H : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → H μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H μ x‖ ≤ c₁) →
      ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ →
        derivedMinimiser (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)) μ x =
          derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)) μ x := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cax, hcax, hAxC0⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨c1, K, hc1, hK, hDC⟩ := union_disc_chart G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c2, hc2, hCF⟩ := union_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax hK
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ hc₀c hc₁c hPl H hH
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ := union_setting_facts hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hj' hj'k hZ
  -- the chart for the first sequence
  obtain ⟨d, hd, hdτ⟩ := hDC S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_left _ _))
    (hc₁c.trans (min_le_left _ _)) hPl 1 one_pos (fun _ => H) (fun _ _ => analyticAt_const) (fun _ _ => hH)
  obtain ⟨hBn, hBl, -, hW⟩ := hdτ 0 (by rw [norm_zero]; exact one_pos)
  have hO := (hCF S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ (hc₀c.trans (min_le_right _ _))
    (hc₁c.trans (min_le_right _ _)) hPl).2
  have hLc₁ : 0 < (S.L : ℝ) * c₁ := mul_pos (by exact_mod_cast S.Lpos) hc₁
  have hKL : 0 ≤ K * ((S.L : ℝ) * c₁) := mul_nonneg hK hLc₁.le
  have h2L : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
  have hBε : K * ((S.L : ℝ) * c₁) < d.ε₁ := by rw [hd]; linarith only [hLc₁, hKL, h2L]
  have hε : 0 < d.ε₁ := hKL.trans_lt hBε
  -- it is a chart for the second one
  have hEq := derivedMinimiser_eq_chart hGc hComplex (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub
    (AverageHolo.moveC Ub (aC S • H)) hcol hRM (cax := cax) (fun W α hα hαc hW' => hAxC0 _ hTh hRM _ hcol W α hα hαc hW') d hε
    (le_mul_of_one_le_left hε.le Q.P.one_le_C_d) (fun B hB hBr => hO B (by rw [← hd]; exact hB.le) hBr) (hBn.trans_lt hBε) hBl
  exact fun μ x hx => (hEq μ x hx).trans (hW μ x hx).symm

/-- **The condition (iv) of the spaces of pairs is the same for two sequences on one torus.** -/
theorem derivedBounds_domains (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ R' hR' Ω' h0 h1 h2 h3 h4 {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ (Ub : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S X) μ ν x → hs ((plaq Ub μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S X) μ → H μ x ∈ G.lieC ∧ sp S.L S.k j * ‖H μ x‖ ≤ α₁) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ Ub (AverageHolo.moveC Ub (aC S • H)) →
      DerivedBounds (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ Ub (AverageHolo.moveC Ub (aC S • H)) := by
  obtain ⟨c, hc, hDD⟩ := derivedMinimiser_domains G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c, hc, ?_⟩
  intro S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 j X α₀ α₁ hα₀ hα₁ hc₀ hc₁ Ub H hUb hPl hH hD m hm1 hmj hmk Z hZX hZc
  obtain ⟨d1, d2, d3⟩ := hD m hm1 hmj hmk Z hZX hZc
  -- the grid of `Z`, and the units
  have hmk' : m ≤ S.k := hmk
  have hmcM := mc_lt_mM S hM
  have hmM : 1 ≤ S.mM := by omega
  have hZ' : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (m - 1))) Z := by
    rw [← gridSide_eq_mc S hmcM.le]; exact hZc
  have hj'1 : 1 ≤ S.mM - Q.mc + (m - 1) := by omega
  have hj'k : Q.mc + (S.mM - Q.mc + (m - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hmjsp : sp S.L S.k m ≤ sp S.L S.k j := S.sp_mono hmj
  have hZXf : RetainedSmallField.fineSet S Z ⊆ RetainedSmallField.fineSet S X := preimage_mono hZX
  have hPlZ : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Z) μ ν x → hs ((plaq Ub μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k m) ^ 2 :=
    fun μ ν x hμν hP => (hPl μ ν x hμν (plaqIn_mono S hZXf hP)).trans (sq_ratio_mono S (l := m) hα₀ hmjsp)
  have hHZ : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → H μ x ∈ G.lieC ∧ sp S.L S.k m * ‖H μ x‖ ≤ α₁ := fun μ x hx =>
    ⟨(hH μ x ⟨hZXf hx.1, hZXf hx.2⟩).1, (mul_le_mul_of_nonneg_right hmjsp (norm_nonneg _)).trans (hH μ x ⟨hZXf hx.1, hZXf hx.2⟩).2⟩
  have hzero : AverageHolo.moveC Ub (aC S • (0 : Form1 N (SequenceAverages.N0 S))) = Ub := by
    funext μ x
    simp only [AverageHolo.moveC, smul_zero, Pi.zero_apply, expU_zero, one_mul]
  have h0Z : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → (0 : Form1 N (SequenceAverages.N0 S)) μ x ∈ G.lieC ∧
      sp S.L S.k m * ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ ≤ α₁ := fun μ x _ =>
    ⟨(G.lieCSubmodule hG).zero_mem, by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hα₁.le⟩
  have hint := interior_of_tildeNeg_two S (n := m - 1) (by omega) hmM Z
  -- the bounds pass to a configuration which agrees on the bonds of `Z`
  have hbd : ∀ W W' : Config N (SequenceAverages.N0 S), (W' = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H)) ∨
        W' = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub Ub) → (∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → W μ x = W' μ x) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ ν x →
        hs ((plaq W μ ν x : Mat) - 1) ≤ sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG W μ x‖ ≤ sp S.L S.k m / sp S.L S.k j * α₀) := fun W W' hW' hE => by
    obtain ⟨b1, b2⟩ := d3 W' hW'
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · obtain ⟨-, h6⟩ := hint μ x ⟨hP.1, hP.2.1⟩
      rw [plaq_congr_of_plaqIn hE (h6 ν hμν.symm).1]
      exact b1 μ ν x hμν hP
    · rw [SupportCont.current_local (aC S) hG W W' μ x (six_of_interior hE (hint μ x hx))]
      exact b2 μ x hx
  refine ⟨d1, d2, ?_⟩
  rintro W (rfl | rfl)
  · exact hbd _ _ (Or.inl rfl) (hDD S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 m hmk _ hj'1 hj'k Z hZ' Ub hUb α₀ α₁ hα₀ hα₁ hc₀ hc₁ hPlZ H hHZ)
  · have h : ∀ V : Config N (SequenceAverages.N0 S), V = AverageHolo.moveC Ub (aC S • (0 : Form1 N (SequenceAverages.N0 S))) →
        ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → derivedMinimiser (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub V μ x =
          derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z Ub V μ x := by
      rintro _ rfl
      exact hDD S Q hSL hSame hϱ hM R' hR' Ω' h0 h1 h2 h3 h4 m hmk _ hj'1 hj'k Z hZ' Ub hUb α₀ α₁ hα₀ hα₁ hc₀ hc₁ hPlZ 0 h0Z
    exact hbd _ _ (Or.inr rfl) (h Ub hzero.symm)

end CoreLean.WilsonLoop
