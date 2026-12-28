module

public import CoreLean.CovGaugeIII
public import CoreLean.LCM6
public import CoreLean.CubeSites
public import CoreLean.SS6o

@[expose] public section

/-! # `lem:covariant-gauge`, CVG6: the second sentence of (iii)

"This is the case if `𝐔 = U` is a gauge field as in Lemma `lem:critical-membership` for a domain `X ⊃ □₀` at scale
`n + 1`: that lemma, for `m = n + 1` and the union `Z = □₀` of cubes of `π^{M_c}_{n+1}`, gives the hypothesis."

`critical_membership` at the scale `j = n + 1`, for `m = n + 1` and `Z = □₀`, which is a union of cubes of
`π^{M_c}_{n+1}` (`cube0_isCubeUnion_fine`, with `m_c < m_M`, `mc_lt_mM`), gives `u` with values in
`G`, equal to `id` at the points of the determining set (`FixesDetermining`, read at the centres by `ups_crd`), with
`U_{n+1,□₀}(U; U) = U^u` on the bonds of `□₀`. If the representative and its real part agree with `U` on these bonds,
the derived minimiser of the representative is `U_{n+1,□₀}(U; U)` (`derivedMinimiser_congr`), and `U^u` is the transform
of the configuration of the representative by `u` there; this is the hypothesis of `cube_theta_gauge`. The constants of
`DerivedConstants.Good` are shared by sets of constants with the same numbers (`DerivedConstants.good_of_sameNumbers`).
* `DerivedConstants.good_of_sameNumbers`, `cube_theta_gauge_critical`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`DerivedConstants.Good` depends on the numbers only.** -/
theorem DerivedConstants.good_of_sameNumbers {G : GaugeGroup N} {hG : G.LieInput} {L L₀ : ℕ}
    {P : DerivedConstants hG L} {P₀ : DerivedConstants hG L₀} (hL : L = L₀) (h : P.SameNumbers P₀)
    (h₀ : P₀.Good) : P.Good := by
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h₀
  subst hL
  refine ⟨by rw [e1]; exact g1, by rw [e2]; exact g2, by rw [e2, e3]; exact g3, by rw [e4]; exact g4,
    by rw [e5]; exact g5, by rw [e6]; exact g6, ?_⟩
  intro S' hS' hmM hR h10 W hW V ε hε0 hε hV hD
  rw [e4, e6]
  rw [e1] at hmM hW
  rw [e3] at hR hW
  rw [e5] at hε
  exact g7 S' hS' hmM hR h10 W hW V ε hε0 hε hV hD

open Classical in
/-- **`lem:covariant-gauge`(iii), second sentence**: at a representative which is a gauge field as in
`lem:critical-membership` for a domain `X ⊃ □₀` at the scale `n + 1`, `𝐔^Θ = e^{ia₀𝔥}` on the bonds of `□₀`. -/
theorem cube_theta_gauge_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (Uf : Config N (SequenceAverages.N0 S)), RegularOn S hG W Uf Q.P.aV0 → CriticalField S hG Uf →
    ∀ (X : Set (Tor (ellT S.L S.mT))), cube0 S n k ⊆ X → X ⊆ S.Ω (n + 1) →
    ∀ α : ℝ, 0 < α → α ≤ c₀ → (S.L : ℝ) ^ 2 * α ≤ c₀ → (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α)) ≤ c₀ →
      Q.P.C_d' * (2 * α) ≤ Q.P.aV1' → 2 * α ≤ Q.P.aV1 →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq Uf μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (n + 1)) ^ 2) →
      (∀ B : CoverGridBox, PairBox S X (n + 1) B →
        BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) Uf)) (n + 1) B
          (boxSide S (n + 1) B / sp S.L S.k (n + 1) * Q.Br * α)) →
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG Uf μ x‖ ≤ α) →
    ∀ {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb) q U A',
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → pairConfig S q μ x = Uf μ x) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        supportedConfigValue S (fineSet S (cube0 S n k)) U μ x = Uf μ x) →
      ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S q).gauge (cubeTheta g q U A') μ x = expU ((Complex.I * aC S) • g.h q U A' μ x) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c₁, hc₁, hIII⟩ := cube_theta_gauge G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₂, hc₂, hCM⟩ := critical_membership G hG hGc hconn (hS R₀) hh
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 hRMS n hn k α₀ α₁ hα₀ hα₁ hsm W hcolW Uf hReg hCrit X hX0 hXΩ α hα
    hαc hαLc hαBc hadm haV1 hPl hBox hJ xb g q U A' hq hqU hUU
  have hc₂' : min c₁ c₂ ≤ c₂ := min_le_right _ _
  have hSh : hS S = hS R₀ := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hP : Q.P.Good := DerivedConstants.good_of_sameNumbers hSL hSame hP₀
  -- `lem:critical-membership` at `m = n + 1` and `Z = □₀`
  obtain ⟨hDer, -⟩ := hCM S hSh Q hP hM hϱ hRMS hcolW Uf hReg hCrit (n + 1) hn X hXΩ
    (fun _ hx => hcolW.mem (Nat.succ_pos n) (hXΩ hx)) α hα (hαc.trans hc₂')
    (hαLc.trans hc₂') (hαBc.trans hc₂') hadm haV1 hPl hBox hJ
  obtain ⟨u, -, hfix, hu⟩ := hDer (n + 1) (by omega) le_rfl hn (cube0 S n k) hX0 (n + 1) (by omega)
    (by have := Q.mc_le; omega) (cube0_isCubeUnion_fine hn (mc_lt_mM S hM) k)
  -- the hypothesis of `cube_theta_gauge`
  have hfix' : ∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), u (crd S 0 y.val.2) = 1 :=
    fun y => by
      have h1 := hfix y
      rw [ups_crd (cubeT S Q n hn k) y.property.1 y.property.2.1.2] at h1
      exact h1
  have hres : ∀ F F' : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → F μ x = F' μ x) →
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) F =
        restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) F' :=
    fun F F' hFF => funext fun b => hFF b.val.1 b.val.2 b.2
  have hgauge : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      cubeDerived Q n hn k q U μ x = (pairConfig S q).gauge u μ x := by
    intro μ x hx
    have e : cubeDerived Q n hn k q U =
        derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k) Uf Uf :=
      derivedMinimiser_congr S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k) (hres _ _ hUU) (hres _ _ hqU)
    rw [e, hu μ x hx]
    show u x * Uf μ x * (u (x + unit _ μ))⁻¹ = u x * pairConfig S q μ x * (u (x + unit _ μ))⁻¹
    rw [hqU μ x hx]
  exact hIII c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_left _ _)) S Q hSL hSame hϱ hM h10 n hn k hα₀ hα₁ hsm g q U A' u hq
    hfix' hgauge

end RetainedSmallField
end CoreLean

end
