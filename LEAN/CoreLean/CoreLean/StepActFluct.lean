module

public import CoreLean.LALocalisedAction
public import CoreLean.StepFluct
public import CoreLean.StepActExists

@[expose] public section

/-! # `thm:fluctuation-integral`: its numbers and its setting exist

BALABAN_CORE.tex, `thm:fluctuation-integral` with `eq:activity-conditions`: for `κ ≥ κ_l` and small numbers `γ` of the walks there
is a block size `M'(κ)` such that the theorem holds in every setting of `prop:localised-action` with `M ≥ M'(κ)`, a region
`Λ` in the interior of `𝒪` with `𝖻^*(Λ)`, and a threshold `ε^f` with the two conditions of the theorem.

The numbers: `F`, `m`, `c_A`, `C_A` depend on `L`, `G`, `β_d` only; the operators of the activities exist by `exists_actStep`,
the background is admissible by `step_bg` with the constant `c_loc ≥ B₃ε₁`, where `Mc_loc ≤ a₉ min{1, γ}` for large `M`, and
the coordinates at the background are those of the identity of `prop:localised-action`(i), with the bonds of the blocks
of `𝖼(𝒪)` added.
* `exists_fluctStep`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit RetainedGauge
  RetainedSmallField ActStep

variable {N : ℕ} [NeZero N]

/-- **The settings of `thm:fluctuation-integral` exist** (see the module documentation). -/
theorem exists_fluctStep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀)
    (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (cJ : ℝ) (hcJ : 0 < cJ) :
    ∃ (F : ActNums) (mF : ℕ) (cA CA Cr rM : ℝ) (a₆ C₂₀ δ₆ C₁₈ bnp aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ),
      ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr ∧ 0 < F.cGam' ∧ F.cGam ≤ cJ ∧
      0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ₆ ∧ 0 < C₁₈ ∧ 0 < bnp ∧ 1 ≤ B₃ ∧ 0 < aV1 ∧ 0 < εBF ∧
      StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧ 0 < rM ∧ (∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) ∧
    ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cloc' γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cloc' ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ q : ℕ, ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∃ M' : ℝ, ∀ mm : ℝ, 0 < mm → mm ≤ a₆ → ∃ C₁₀ : ℝ, 0 < C₁₀ ∧
    ∀ mM : ℕ, M' ≤ (R₀.L : ℝ) ^ mM → ν.block.Mloc C₂₀ δ₆ κ mm ≤ R₀.L ^ mM →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM ∧
    ∀ cloc : ℝ, cloc = cloc' * min mm (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
    ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ →
    ∀ (α₀ α₁ E₀ : ℝ), 0 < α₀ → 0 < α₁ → min α₀ α₁ = mm → C₁₈ * α₁ ≤ bnp → 1 ≤ E₀ → ∀ k n : ℕ,
    ∃ 𝔫 : FluctNums, (𝔫.F = F ∧ 𝔫.mw = mF ∧ 𝔫.cA = cA ∧ 𝔫.CA = CA ∧ 𝔫.Cr = Cr ∧ 𝔫.rM = rM ∧ 𝔫.γ = γ ∧ 𝔫.εf = εf ∧
        𝔫.C₁₀ = C₁₀ ∧ 𝔫.C₁₈ = C₁₈ ∧ 𝔫.q = q ∧ 𝔫.csp = cloc' * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)) ∧
      Nonempty (LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) ∧
      ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
        IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) 𝔫.εf,
        c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
        Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q) ≤ εf →
        ∃ X : FluctStep 𝔫 𝒢 𝒞, X.cut = cut := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h28 : 28 ≤ R₀.L := by omega
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL0 : (0 : ℝ) < R₀.L := zero_lt_one.trans_le hL1
  have hL2 : 1 < R₀.L := by omega
  have hβ1 : βd < 1 := hβb.trans_lt P₀.βb_lt_one
  -- the radius of the logarithm and the radius `r_M`
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  have hr0 : 0 < r := hr.pos
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW h => by
    obtain ⟨A, hA, -, -, h1, -⟩ := hr.chart W hW h
    rw [h1, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
    exact hA
  have hLr : 0 < Lr (hS R₀) := by rw [Lr_eq_real]; positivity
  obtain ⟨rMax, hrMax, HA⟩ := exists_actStep hG hGc hconn R₀ h28
  obtain ⟨rM, hrMe⟩ : ∃ x, x = min rMax (r / (16 * Lr (hS R₀))) := ⟨_, rfl⟩
  have hrM : 0 < rM := by rw [hrMe]; exact lt_min hrMax (by positivity)
  have hrM1 : rM ≤ rMax := hrMe.le.trans (min_le_left _ _)
  have hrM2 : rM ≤ r / (16 * Lr (hS R₀)) := hrMe.le.trans (min_le_right _ _)
  obtain ⟨F, mA, hRW, hRX, hFβ, hF1, hF2, hF3, hF4, hF5, haw, hγr, hFJ, HA⟩ := HA βd hβ0 hβ1 rM hrM hrM1 cJ hcJ
  obtain ⟨mB₀, HB⟩ := step_bg hG hGc hconn R₀ h28 hrM F haw hF1 hF2 hF3 hF4
  obtain ⟨mB, hmB, hmB4⟩ : ∃ m, mB₀ ≤ m ∧ 4 ≤ m := ⟨max mB₀ 4, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨γU, M₀, hγU, HA⟩ := HA (max mA mB) (le_max_left _ _)
  obtain ⟨M₁, a₉, ha₉, HB⟩ := HB (max mA mB) (hmB.trans (le_max_right _ _))
  obtain ⟨cA, CA, Cr, hact⟩ := exists_actConst F N (Module.finrank ℝ (HS hG))
  have h28' : 28 ≤ 2 * hS R₀ + 1 := by rw [← SequenceAverages.L_eq]; exact h28
  obtain ⟨a₆, C₂₀, δ₆, C₁₈, bnp, aV0, aV1, B₃, εBF, a₈, RW₀, k1, k2, k3, k4, k5, k6, k7, k8, -, hSD, HL⟩ :=
    localised_action G hG hGc hconn hN R₀ h28 P₀ hP₀ h28' rM hrM hsimple hh hPG hLog hrM2
      ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb 1 one_pos
  refine ⟨F, max mA mB, cA, CA, Cr, rM, a₆, C₂₀, δ₆, C₁₈, bnp, aV0, aV1, B₃, εBF, RW₀, hact, hF1, hFJ, k1, k2, k3, k4, k5, k6,
    k7, k8, hSD, hrM, ⟨r, hr, hrM2⟩, fun RW hRW₀ => ?_⟩
  obtain ⟨mw₀, HL⟩ := HL RW hRW₀
  refine ⟨mw₀, fun mw hmw => ?_⟩
  obtain ⟨δ₁, crl, cΓ₀, cloc', cloc'', d1, d2, d3, d4, -, HL⟩ := HL mw hmw
  refine ⟨δ₁, crl, min cΓ₀ F.cGam', cloc', min γU 1, d1, d2, lt_min d3 hF1, d4, lt_min hγU one_pos, ?_⟩
  intro ν n1 n2 n3 n4 hδM hϱ
  obtain ⟨q, HL⟩ := HL ν n1 n2 n3 n4 hδM hϱ
  refine ⟨q, fun κ hκ γ hγ hγ0 hγl => ?_⟩
  obtain ⟨CD, HA⟩ := HA γ hγ (hγ0.trans (min_le_left _ _))
  obtain ⟨M₂, -, HM⟩ := exists_blockThr hact.1 F.δI_pos CA κ
  have hγ1 : γ ≤ 1 := hγ0.trans (min_le_right _ _)
  obtain ⟨M', hM'e⟩ : ∃ M' : ℝ, M' = max (max M₀ M₁) (max (max M₂ (cloc' / a₉))
    (max ((R₀.L : ℝ) ^ (max mA mB)) (2 * (27 + R₀.L) * (R₀.L : ℝ) ^ ν.mc))) := ⟨_, rfl⟩
  refine ⟨M', fun mm hmm hmm6 => ?_⟩
  obtain ⟨C₁₀, hC₁₀, HL⟩ := HL κ hκ mm hmm hmm6
  refine ⟨C₁₀, hC₁₀, fun mM hM hMloc => ?_⟩
  rw [hM'e] at hM
  obtain ⟨hMa, hMb⟩ := max_le_iff.1 hM
  obtain ⟨hM₀, hM₁⟩ := max_le_iff.1 hMa
  obtain ⟨hMc, hMd⟩ := max_le_iff.1 hMb
  obtain ⟨hM₂, hM₃⟩ := max_le_iff.1 hMc
  obtain ⟨hM₄, hM₅⟩ := max_le_iff.1 hMd
  have hmF : max mA mB ≤ mM := (Nat.pow_le_pow_iff_right hL2).1 (by exact_mod_cast hM₄)
  refine ⟨by exact_mod_cast hM₅, fun cloc hcloc => ?_⟩
  obtain ⟨cΓ, hcΓ⟩ : ∃ x, x = min cΓ₀ F.cGam' := ⟨_, rfl⟩
  have hcΓ0 : 0 < cΓ := by rw [hcΓ]; exact lt_min d3 hF1
  rw [← hcΓ] at hcloc ⊢
  obtain ⟨-, εf₀, hεf₀, HL⟩ := HL mM hMloc cΓ γ hcΓ0 (hcΓ.le.trans (min_le_left _ _)) hγ hγl cloc _ _ hcloc rfl rfl
  refine ⟨εf₀, hεf₀, fun εf hεf hεf' α₀ α₁ E₀ hα₀ hα₁ hmin h18 hE k n => ?_⟩
  obtain ⟨Vb, Vp, Vl, hcl⟩ := HL εf hεf hεf' α₀ α₁ E₀ hα₀ hα₁ hmin h18 hE k n
  refine ⟨⟨rM, a₈, εf, C₁₀, _, _, C₁₈, q, F, max mA mB, γ, CD, cA, CA, Cr⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨Vb, Vp, Vl, hcl⟩⟩, ?_⟩
  intro 𝒢 𝒞 hin hbs cut ht₁ ht₂
  have hSL := 𝒢.L_eq
  have hM0 : (0 : ℝ) < (R₀.L : ℝ) ^ mM := pow_pos hL0 _
  have hLM : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by rw [hSL, 𝒢.mM_eq]
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hmw' : max mA mB ≤ (oldSeq 𝒢.S n).mM := hmF.trans 𝒢.mM_eq.ge
  have hC : RetainedBaseCells (oldSeq 𝒢.S n) (max mA mB) := retained_base_cells (S := oldSeq 𝒢.S n) hmw'
  have hΩ : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty _ (by omega)
  have hW : (oldSeq 𝒢.S n).IsWide (Set.univ : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))) := Or.inl rfl
  have hA := HA 𝒢.S n hSL hj 𝒢.wide 𝒢.step.sep hΩ hW (hLM.symm ▸ hM₀) hmw' hC
  -- the background with the constant `c_loc`
  have hm0 : 0 < min mm (min γ cΓ) := lt_min hmm (lt_min hγ hcΓ0)
  have hcl0 : 0 < cloc := by rw [hcloc]; positivity
  have hUr : RegularField 𝒢.S hG 𝒢.D.U cloc := regularField_mono 𝒢.D.U_regular 𝒢.small
  have hMcl : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * cloc ≤ a₉ * min 1 γ := by
    have e : (R₀.L : ℝ) ^ mM * cloc = cloc' / (R₀.L : ℝ) ^ mM * min mm (min γ cΓ) := by
      rw [hcloc]; field_simp
    rw [hLM, e, min_eq_right hγ1]
    exact mul_le_mul ((div_le_iff₀ hM0).2 ((div_le_iff₀' ha₉).1 hM₃)) ((min_le_right _ _).trans (min_le_left _ _)) hm0.le
      ha₉.le
  have hhS : hS 𝒢.S = hS R₀ := by unfold hS; rw [hSL]
  obtain ⟨hadm, hBg⟩ := HB γ hγ 𝒢.S n hSL hj 𝒢.wide 𝒢.step.sep hΩ hW (hLM.symm ▸ hM₁) hmw' hC CD hA 𝒢.D.U cloc hcl0 hUr
    hMcl hr0 hLog (hhS.symm ▸ hrM2)
  -- the coordinates
  obtain ⟨m₁, hm₁, σ, α, a₄, BH, C₆, d, hσV, hσc, -⟩ := ((hcl 𝒢).1 𝒞).1
  have hBond : ∀ c ∈ cO 𝒢.S n, BondHyp G (hS 𝒢.S) rM (RetainedUnit.cm (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n c) c.1 (averaged 𝒢.S 𝒢.D.U n) (σ.u c)
      (σ.A c) := fun c hc => by
    have h := coordBondHyp σ (hhS.symm ▸ hh) 𝒢.S.one_le_mT hj ((hσc c).2 hc)
    rw [hσV] at h
    exact h
  obtain ⟨hσr, hσ'⟩ := hBg (stepSetting 𝒢.S n hj (averaged 𝒢.S 𝒢.D.U n) σ.u σ.A hBond) rfl
    (fun c => by simp only [stepSetting, Finset.mem_filter, Finset.mem_univ, true_and])
    (fun b => by simp only [stepSetting, Finset.mem_filter, Finset.mem_univ, true_and]) 𝒢.bs
    (by rw [hbs]; exact fun _ h => h.1)
  exact ⟨{
    hmw := hmw'
    hC := hC
    A := hA
    act := hact
    L49 := hSL.symm ▸ h49
    hκ := hκ
    hE := zero_le_one.trans hE
    C₁₀_pos := hC₁₀
    εf_pos := hεf
    block := HM _ (hLM.symm ▸ hM₂)
    thr₁ := by rw [hLM, hSL]; exact ht₁
    thr₂ := by rw [hLM, hSL]; exact ht₂
    inner := hin
    bs_eq := hbs
    σ := _
    adm := hadm
    bg := hσ'
    real := ⟨hσr, hrM, r, hr, hhS.symm ▸ hrM2⟩
    cut := cut
    walks := ⟨by show 30 ≤ F.RW; rw [hRW]; omega, hmB4.trans (le_max_right _ _),
      by show 32 * 𝒢.S.L ≤ F.RX; rw [hRX, hSL]; omega, by show F.RW ≠ F.RX; rw [hRW, hRX]; omega,
      zero_lt_one.trans_le hγr⟩
    dom := ⟨hF1, hF2, hF3, hF4, hF5.trans (by norm_num), hγ, hFβ.symm ▸ hβ0, by rw [hFβ, n1], by rw [n1]; exact hβ1⟩
    lieC := AverageHolo.carrier_le_complexified G hGc hconn }, rfl⟩

end WalkFamilies
end CoreLean
