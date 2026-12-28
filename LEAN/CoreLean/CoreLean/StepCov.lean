module

public import CoreLean.StepDetIso
public import CoreLean.StepDensity
public import CoreLean.StepExpIso

@[expose] public section

/-! # The integrals of a step on the torus under the isometries

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance". Let `r` be an isometry of the torus which maps `T^{(n+1)}`
onto itself, and consider the torus setting with the background `U` and with the background `rU`, with the same couplings and
the cut-offs of one function. The map `A ↦ rA` carries the density of the fluctuation integral of the first into that of the
second, point by point: the core compares the densities of the averages of the fluctuation field, and here the exponents are
compared at each field (`exponent_iso`), which needs no change of the variables on the group. So
* `step_integral_iso`: the Gaussian integral times the fluctuation integral agree for `U` and `rU`;
* `step_exp_iso`: with the invariance of the determinants (`prod_det_iso`) and the identity on the torus (`torus_identity`),
  `exp Σ_z 𝐄^{(n+1)}(rU, z) = exp Σ_z 𝐄^{(n+1)}(U, z)`, with the families of the two settings. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational
  RetainedSmallField AverageHolo ActStep ComplexGauss

variable {N : ℕ} [NeZero N]

section Data

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- The couplings and the old terms of a step with other data. -/
abbrev _root_.CoreLean.RetainedUnit.StepCouplings.withD {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc) : StepCouplings ρ (𝒢.withD D h) α₀ α₁ E₀ where
  g := 𝒞.g
  g_pos := 𝒞.g_pos
  T := 𝒞.T
  β := 𝒞.β
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref := 𝒞.ref

/-- **A step on the torus**: `Ω_1 = ⋯ = Ω_{n+1} = 𝕋`, `Λ = 𝕋`, `bs = 𝖻^*(𝕋)`, and the old terms with `Λ_j = 𝕋`,
`𝒵_j = T^{(j)}`, `φ_j = 1`. -/
structure _root_.CoreLean.RetainedUnit.StepGeometry.IsTorus (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : Prop where
  Ω : ∀ i ≤ n + 1, 𝒢.S.Ω i = Set.univ
  Λ : 𝒢.Λ = Set.univ
  bs : 𝒢.bs = bStarO 𝒢.S n
  OD : 𝒢.OD.IsTorus

/-- The support of a step on the torus is the torus: it contains the points near `Ω_1 = 𝕋`. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.IsTorus.W_eq {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (h : 𝒢.IsTorus) :
    𝒢.W = Set.univ :=
  Set.eq_univ_of_forall fun x => 𝒢.near x (𝒢.S.ef x) (by rw [h.Ω 1 (by omega)]; trivial)
    (by rw [dist_self]; exact mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos 𝒢.S.Lpos 1).le)

/-- The numbers of the theorems of this file: `(m, R)` bounds the block size, `(a₆, c₀, a)` the radii and the data, and `ρ` the
size of the data. -/
structure CovNumbers (P₀ : DerivedConstants hG R₀.L) (ν : SettingNumbers) (B₃ : ℝ) (mM m R : ℕ) (a₆ c₀ a α₀ α₁ r ε₁ : ℝ) :
    Prop where
  layer : P₀.ϱ ≤ ν.layer.ϱb
  mesh : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM
  βd : ν.βd ≤ P₀.βb
  hm : m ≤ mM
  hR : R ≤ R₀.L ^ (mM - m)
  α₀_pos : 0 < α₀
  α₁_pos : 0 < α₁
  α₀_le : α₀ ≤ a₆
  α₁_le : α₁ ≤ a₆
  r_nonneg : 0 ≤ r
  r_le : r ≤ c₀ * min α₀ α₁
  r_le_a : r ≤ a
  r_le_eps : r ≤ c₀ * (P₀.C_d * (P₀.aV1' / P₀.C_d'))
  ε₁_le : B₃ * ε₁ ≤ a

end Data

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The integrals of the step at `U` and at `rU` agree**, and so do the products of the determinants; the integral at `U` is real
if the old families have real sums, its density being the exponential of a real function. -/
theorem step_integral_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {aV0 aV1 B₃ εBF : ℝ} (hB₃1 : 1 ≤ B₃) (hData : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ} (hrM : 0 < rM)
    (hrMG : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) :
    ∃ (m R : ℕ) (a₆ c₀ a : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → ∃ εc : ℝ, 0 < εc ∧
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W}
      {h' : B₃ * D'.ε₁ ≤ cloc} (X' : FluctStep 𝔫 (𝒢.withD D' h') (𝒞.withD D' h')),
      𝔫.rM = rM → 𝔫.εf ≤ εc → 𝒢.IsTorus → CovNumbers P₀ ν B₃ mM m R a₆ c₀ a α₀ α₁ r 𝒢.D.ε₁ →
      ∀ B : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)), (∀ μ x, B μ x ∈ G.lie) → ‖B‖ ≤ r →
        (∀ μ x, averaged 𝒢.S 𝒢.D.U (n + 1) μ x = expU (Complex.I • B μ x)) →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → (∀ b, X'.cut.χ b = χ₀) →
      ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 𝒢.S)), 𝒢.S.ef t ∈ 𝒢.S.TL (n + 1) → D'.U = P.config t 𝒢.D.U →
      (X'.gauss : ℂ) * X'.integral 𝒱 = (X.gauss : ℂ) * X.integral 𝒱 ∧
      (∀ (hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie)
        (hq' : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X'.avg (X'.bot c) c.1 (hS 𝒢.S) B ∈ G.lie) (σ₀ : ℝ),
        ∏ c : Bd 𝒢.S (n + 1), (σ₀ * |LinearMap.det (JacReal.restrR hG (JacF.Lq X'.avg (X'.bot c) c.1 (hS 𝒢.S))
            (JacF.Lq_mem_lie (hq' c)))|)⁻¹ =
          ∏ c : Bd 𝒢.S (n + 1), (σ₀ * |LinearMap.det (JacReal.restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S))
            (JacF.Lq_mem_lie (hq c)))|)⁻¹) ∧
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
        ((X.gauss : ℂ) * X.integral 𝒱).im = 0) := by
  obtain ⟨m, R, a₆, c₀, a, ha₆, hc₀, ha, H⟩ := SignedPerm.exponent_iso G hG hGc hconn R₀ P₀ hP₀ hB₃1 hData hrM hrMG
  have hh₀ : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega
  refine ⟨m, R, a₆, c₀, a, ha₆, hc₀, ha, fun r hr => ?_⟩
  obtain ⟨εc, hεc, Hr⟩ := rows_uniform (N := N) hG (hS R₀) hh₀ hrM hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 D' h' X' hrM' hεf hT hN B hB hBn hBU χ₀ hχ hχ' P t ht hD'
  subst hrM'
  have hSL := 𝒢.L_eq
  have hSh : hS 𝒢.S = hS R₀ := hS_eq_of_L hSL
  have hn : n < 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨-, -, -, -, -, -, hCd, hCd', -, haV, -, -, -, -, hϱ, hβb⟩ := 𝒢.numbers.P_eq
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  obtain ⟨hAvG, hI, hExp⟩ := H 𝒢.S 𝒢.Q hSL 𝒢.numbers.P_eq (by rw [hϱ, 𝒢.numbers.layer_eq]; exact hN.layer)
    (by rw [hSL, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hN.mesh) (by rw [hβb, 𝒢.numbers.βd_eq]; exact hN.βd)
    (by rw [𝒢.mM_eq]; exact hN.hm) (by rw [hSL, 𝒢.mM_eq]; exact hN.hR) 𝒢.wide hn hT.Ω 𝒢.step.empty 𝒢.D.U (B₃ * 𝒢.D.ε₁)
    (mul_nonneg hB₃.le 𝒢.D.ε₁_nonneg) hN.ε₁_le (StepData.U_regular_of_univ hT.W_eq 𝒢.D) (StepData.critical_of_univ hT.W_eq 𝒢.D)
  have hExp := hExp hN.α₀_pos hN.α₁_pos hN.α₀_le hN.α₁_le r hr.le hN.r_le hN.r_le_a
    (by rw [hCd]; unfold cubeEps; rw [haV, hCd']; exact hN.r_le_eps) B hB hBn hBU P t ht
  have hΩ : ∀ i z, z ∈ 𝒢.S.Ω i ↔ P.applyT z + 𝒢.S.ef t ∈ 𝒢.S.Ω i := fun i z => by
    by_cases hi : i ≤ n + 1
    · rw [hT.Ω i hi]; exact iff_of_true trivial trivial
    · rw [𝒢.step.empty i (not_le.1 hi)]; exact iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)
  have hVn : 𝒢.D.Vn n = averaged 𝒢.S 𝒢.D.U n := rfl
  have hVn' : D'.Vn n = averaged 𝒢.S (P.config t 𝒢.D.U) n := congrArg (fun W => averaged 𝒢.S W n) hD'
  have hfil : ∀ σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n, (∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) →
      σ.cset = Finset.univ.filter (· ∈ cO 𝒢.S n) := fun σ h => Finset.ext fun c => by
    rw [h c, Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ c)).symm
  -- the exponent at a field and at its transport
  have hgn : ‖(𝒞.g : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hE := fun (σ σ' : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) s1 s2 s3 s4 s1' s2' s3'
      (A : 𝒢.Fld) (hA : 𝒢.IsRealField 𝒞.g 𝔫.εf A) => by
    have hgA : ‖(𝒞.g : ℂ) • A‖ < εc := by rw [norm_smul, hgn]; exact hA.1.small.trans_le hεf
    obtain ⟨r1, r2, -⟩ := Hr 𝒢.S hSh 𝒢.S.one_le_mT hn σ ((𝒞.g : ℂ) • A) hgA
    exact hExp σ σ' s1 (Eq.trans s1' hVn') (hfil σ s2) (hfil σ' s2') s3 s3' s4 ((𝒞.g : ℂ) • A)
      (fun μ z h => by
        have h1 : A μ z = 0 := hA.1.supp μ z (by rw [hT.bs]; exact h)
        rw [Pi.smul_apply, Pi.smul_apply, h1, smul_zero])
      (fun μ z => G.smul_mem_lie (hA.2 μ z) 𝒞.g) r1 r2.le
  refine ⟨?_, ?_, ?_⟩
  · -- the integrals
    refine X.integral_iso 𝒱 X' rfl hχ hχ' P ht hΩ (fun b => ?_) (fun μ x => hAvG n (Nat.le_succ n) μ x) ?_
    · rw [hT.bs]; exact P.bStarO_iso 𝒢.S hn t ht hΩ b
    intro σ σ' s1 s2 s3 s4 s1' s2' s3' s4' A hA
    have hsm : (𝒞.g : ℂ) • RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (averaged 𝒢.S 𝒢.D.U n) A =
        RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (averaged 𝒢.S 𝒢.D.U n) ((𝒞.g : ℂ) • A) :=
      ((P.isoFormL (SignedPerm.levelTrans 𝒢.S n t) (averaged 𝒢.S 𝒢.D.U n)).map_smul (𝒞.g : ℂ) A).symm
    obtain ⟨Un, hM1, hM2, e1, e2, e3, -, e4⟩ := hE σ σ' s1 s2 s3 s4 s1' s2' s3' A hA
    refine ⟨Un, P.config t Un, supportedMinimalField_of_univ (T := oldSeq 𝒢.S n) hT.W_eq hM1, ?_, ?_⟩
    · refine supportedMinimalField_of_univ (T := oldSeq 𝒢.S n) hT.W_eq ?_
      rw [hVn, hsm, hD']; exact hM2
    · unfold StepGeometry.dExp
      show -((𝒞.g : ℂ) ^ 2)⁻¹ * (actionOn (oldSeq 𝒢.S n) 𝒢.W (P.config t Un) - actionOn (oldSeq 𝒢.S n) 𝒢.W D'.U + gaugeFix 𝒢.S n σ'.Vref (Bprime σ' ((𝒞.g : ℂ) •
          RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (averaged 𝒢.S 𝒢.D.U n) A))) +
        ((∑ c ∈ σ'.cset, Jc σ' hG (σ'.Cmap ((𝒞.g : ℂ) •
            RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (averaged 𝒢.S 𝒢.D.U n) A)) c) +
          ∑ b ∈ σ'.bset, Complex.log (detC hG (Bprime σ' ((𝒞.g : ℂ) •
            RetainedUnit.isoForm P (SignedPerm.levelTrans 𝒢.S n t) (averaged 𝒢.S 𝒢.D.U n) A) b.1 b.2))) +
        ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD), (τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β (P.config t Un) -
          τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β D'.U) = _
      rw [(actionOn_of_univ (T := oldSeq 𝒢.S n) hT.W_eq hM2.1.1).trans (P.action_config t Un), ((actionOn_of_univ (T := oldSeq 𝒢.S n) hT.W_eq D'.U_G).trans (congrArg _ hD')).trans (P.action_config t 𝒢.D.U),
        actionOn_of_univ (T := oldSeq 𝒢.S n) hT.W_eq hM1.1.1, actionOn_of_univ (T := oldSeq 𝒢.S n) hT.W_eq 𝒢.D.U_G, hsm, hD', e1, e2, e3, (e4 𝒢.OD hT.OD 𝒞.T 𝒞.β).1]
      rfl
  · -- the determinants
    intro hq hq' σ₀
    have hσ : ∀ {D₁ : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h₁ : B₃ * D₁.ε₁ ≤ cloc} (Y : FluctStep 𝔫 (𝒢.withD D₁ h₁) (𝒞.withD D₁ h₁)),
        Y.σ.Vref = averaged 𝒢.S D₁.U n ∧ Y.σ.cset = Finset.univ.filter (· ∈ cO 𝒢.S n) ∧
          ∀ b, b ∈ Y.σ.bset ↔ b ∈ bO 𝒢.S n := fun {D₁ h₁} Y => by
      have hU : (pt hG D₁.U (bgW hG (T := walkSeq 𝒢.S n 𝔫.mw Y.hmw Y.hC) D₁.U)).U = D₁.U :=
        congrArg Quad.U (pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw Y.hmw Y.hC) hG D₁.U_G)
      refine ⟨Y.bg.st.1.trans (congrArg (fun V => RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k V n) hU),
        (setting_hyps Y.bg.st.2.1 Y.bg.st.2.2).1, fun b => (Y.bg.st.2.2 b).trans (iff_of_true (Or.inl ?_) ?_)⟩
      all_goals
        refine Or.inl ?_
        show _ ∈ 𝒢.S.Ω (n + 1)
        rw [hT.Ω (n + 1) le_rfl]
        trivial
    obtain ⟨v1, v2, v3⟩ := hσ (D₁ := 𝒢.D) (h₁ := 𝒢.small) X
    obtain ⟨v1', v2', v3'⟩ := hσ X'
    refine SignedPerm.prod_det_iso (hI P t ht X.σ X'.σ v1 (v1'.trans hVn') v2 v2' v3 v3') hG (fun c => ?_) v1 v1' hq hq' σ₀
    refine Or.inl ?_
    show _ ∈ 𝒢.S.Ω (n + 1)
    rw [hT.Ω (n + 1) le_rfl]
    trivial
  · -- the reality
    intro hR
    obtain ⟨σ, s1, s2, s3, s4, hd⟩ := X.dens_eq 𝒱
    obtain ⟨σ', s1', s2', s3', -, -⟩ := X'.dens_eq 𝒱
    have hre : ∀ x, (X.dens 𝒱 x).im = 0 := fun x => by
      by_cases hx : ∀ b ∈ 𝒢.bs, 𝒞.g * ‖X.field x b.1 b.2‖ < 𝔫.εf
      · have hF : 𝒢.IsRealField 𝒞.g 𝔫.εf (X.field x) := X.field_real x hx
        obtain ⟨Un, hM1, -, -, -, -, ⟨f1, f2, f3⟩, e4⟩ := hE σ σ' s1 s2 s3 s4 s1' s2' s3' _ hF
        have a1 : (actionOn (oldSeq 𝒢.S n) 𝒢.W Un).im = 0 := actionOn_im _ _ _
        have a2 : (actionOn (oldSeq 𝒢.S n) 𝒢.W 𝒢.D.U).im = 0 := actionOn_im _ _ _
        have hg : -((𝒞.g : ℂ) ^ 2)⁻¹ = ((-(𝒞.g ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
        have h1 : (𝒢.dExp 𝒞 σ (X.field x) Un).im = 0 := by
          unfold StepGeometry.dExp
          rw [Complex.add_im, Complex.add_im, Complex.add_im, f2, f3, (e4 𝒢.OD hT.OD 𝒞.T 𝒞.β).2 hR, hg, Complex.im_ofReal_mul,
            Complex.add_im, Complex.sub_im, a1, a2, f1]
          ring
        rw [hd x hF Un (supportedMinimalField_of_univ (T := oldSeq 𝒢.S n) hT.W_eq hM1), Complex.im_ofReal_mul, Complex.exp_im, h1, Real.sin_zero, mul_zero, mul_zero]
      · have h0 : X.cutP x = 0 := by
          push Not at hx
          obtain ⟨b, hb, hbx⟩ := hx
          exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (X.cut.zero b _ hbx)
        unfold FluctStep.dens
        rw [h0, Complex.ofReal_zero, zero_mul, Complex.zero_im]
    rw [X.gauss_mul_integral 𝒱, show (fun x => X.dens 𝒱 x) = fun x => (((X.dens 𝒱 x).re : ℝ) : ℂ) from
      funext fun x => Complex.ext (Complex.ofReal_re _).symm ((hre x).trans (Complex.ofReal_im _).symm)]
    rw [integral_complex_ofReal, Complex.ofReal_im]

/-- **`exp Σ_z 𝐄^{(n+1)}(rU, z) = exp Σ_z 𝐄^{(n+1)}(U, z)`** (see the module documentation), with the families of the settings
at `U` and at `rU`; the exponential is real if the old families have real sums. -/
theorem step_exp_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cΓ γ₀ : ℝ, 0 < cΓ ∧ 0 < γ₀ ∧ ∀ {aV0 aV1 B₃ εBF : ℝ} (_ : 1 ≤ B₃) (_ : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ}
      (_ : 0 < rM) (_ : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))),
    ∃ (m R : ℕ) (a₆ c₀ a : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → ∃ εc : ℝ, 0 < εc ∧
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W}
      {h' : B₃ * D'.ε₁ ≤ cloc} (X' : FluctStep 𝔫 (𝒢.withD D' h') (𝒞.withD D' h')),
      𝔫.rM = rM → 𝔫.F.cGam ≤ cΓ → 𝔫.γ ≤ γ₀ → 𝔫.εf ≤ εc → 𝒢.IsTorus →
      CovNumbers P₀ ν B₃ mM m R a₆ c₀ a α₀ α₁ r 𝒢.D.ε₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → X'.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      ∀ B : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)), (∀ μ x, B μ x ∈ G.lie) → ‖B‖ ≤ r →
        (∀ μ x, averaged 𝒢.S 𝒢.D.U (n + 1) μ x = expU (Complex.I • B μ x)) →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → (∀ b, X'.cut.χ b = χ₀) →
      ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 𝒢.S)), 𝒢.S.ef t ∈ 𝒢.S.TL (n + 1) → D'.U = P.config t 𝒢.D.U →
      Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X'.newE 𝒱 Br hBr) D'.U z) =
        Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) 𝒢.D.U z) ∧
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
        (Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) 𝒢.D.U z)).im = 0) := by
  obtain ⟨cΓ, hcΓ, γ₀, hγ₀, HT⟩ := torus_identity hG hGc hconn hN R₀ hR₀ P₀ hP₀
  refine ⟨cΓ, γ₀, hcΓ, hγ₀, ?_⟩
  intro aV0 aV1 B₃ εBF hB₃1 hData rM hrM hrMG
  obtain ⟨m, R, a₆, c₀, a, ha₆, hc₀, ha, H⟩ := step_integral_iso G hG hGc hconn R₀ P₀ hP₀ hB₃1 hData hrM hrMG
  refine ⟨m, R, a₆, c₀, a, ha₆, hc₀, ha, fun r hr => ?_⟩
  obtain ⟨εc, hεc, H⟩ := H r hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 D' h' X' hrM' hcg hγ hεf hT hNum Br hBr hBrQ a₀ a₁ hrad hrad' hmm
    B hB hBn hBU χ₀ hχ hχ' P t ht hD'
  obtain ⟨hInt, hDet, hRe⟩ := H X 𝒱 X' hrM' hεf hT hNum B hB hBn hBU hχ hχ' P t ht hD'
  obtain ⟨hq, e1⟩ := HT X 𝒱 hcg hγ hNum.layer hNum.mesh hT.Λ hBr hBrQ hrad hmm
  obtain ⟨hq', e2⟩ := HT X' 𝒱 hcg hγ hNum.layer hNum.mesh hT.Λ hBr hBrQ hrad' hmm
  refine ⟨(e2 1 zero_lt_one).trans (Eq.trans ?_ (e1 1 zero_lt_one).symm), fun hR => ?_⟩
  rotate_left
  · rw [e1 1 zero_lt_one, mul_assoc, mul_assoc, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hRe hR, mul_zero, mul_zero]
  have alg : ∀ K D D' g g' i i' : ℂ, D' = D → g' * i' = g * i → K * D' * g' * i' = K * D * g * i := by
    intro K D D' g g' i i' hD h
    rw [hD, mul_assoc (K * D), mul_assoc (K * D), h]
  exact alg _ _ _ _ _ _ _ (congrArg Complex.ofReal (hDet hq hq' 1)) hInt

end WalkFamilies
end CoreLean

end

end
