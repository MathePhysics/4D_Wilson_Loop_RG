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
The bound `c_J` of `c_Γ` and a lower bound for the block size `M_w`, which may depend on `r_M`, are given in advance.
* `ActNums.IsGood`: the conditions on `F`; `exists_fluctStep`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit RetainedGauge
  RetainedSmallField ActStep

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **A support of the step is a support for smaller walk cubes**: `(RW' + 12)M_{w'} ≤ (RW + 12)M_w`. -/
theorem IsWalkSupport.of_le {S : SeqDom} {n mw RW mw' RW' : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))}
    {W : Set (Site (SequenceAverages.N0 S))} (h : IsWalkSupport S n mw RW ΩD W)
    (hm : (RW' + 12) * S.L ^ mw' ≤ (RW + 12) * S.L ^ mw) : IsWalkSupport S n mw' RW' ΩD W := by
  have hm' : ((RW' : ℝ) + 12) * ((S.L ^ mw' : ℕ) : ℝ) ≤ ((RW : ℝ) + 12) * ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast hm
  have key : ∀ j, 2 * ((RW' : ℝ) + 12) * (((S.L ^ mw' : ℕ) : ℝ) * sp S.L S.k j) ≤
      2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j) := fun j => by
    have := mul_le_mul_of_nonneg_right hm' (Lattices.sp_pos (k := S.k) S.Lpos j).le
    linarith only [this]
  exact ⟨fun x v hv hx => h.near_domain x v hv (hx.trans (key 0)),
    fun j hj hjn x v hv hx => h.near_layer j hj hjn x v hv (hx.trans (key j))⟩

/-- **The conditions on the numbers `F` of the walks** which do not depend on the block sizes: the radii `R_W = 200L`, `R_X = 50L`, the exponent `β`, the chain
`0 < c_Γ' ≤ c_Γ ≤ c_E ≤ c_cube ≤ 1/256` of the radii of the domains, and a given upper bound `c_J` for `c_Γ`. -/
structure ActNums.IsGood (F : ActNums) (L : ℕ) (β cJ : ℝ) : Prop where
  RW_eq : F.RW = 200 * L
  RX_eq : F.RX = 50 * L
  β_eq : F.β = β
  cGam'_pos : 0 < F.cGam'
  cGam'_le : F.cGam' ≤ F.cGam
  cGam_le : F.cGam ≤ F.cE
  cE_le : F.cE ≤ F.ccube
  ccube_le : F.ccube ≤ 1 / 256
  aw_pos : 0 < F.aw
  one_le_γr : 1 ≤ F.γr
  cGam_le_bound : F.cGam ≤ cJ

/-- **The operators of the activities exist for the numbers `𝔫`**, on every sequence with the block size `L^{m_M}` and every wide Dirichlet domain; and a real gauge field with the constant `c_loc` on a
support of the walks is admissible for them, with the properties of the background. -/
structure StepOpsExist {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (𝔫 : FluctNums) (mM : ℕ) (cloc : ℝ) : Prop where
  act : ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → S.mM = mM → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
    ∀ (hmw : 𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝔫.mw) (ΩD : Set (Tor (ellT S.L S.mT))) [Fact (S.IsWide ΩD)],
      (∀ hM hR, GridDirichlet (walkSeq S n 𝔫.mw hmw hC) hM hR ΩD) → ActStep hG 𝔫.rM 𝔫.F hj hmw hC ΩD 𝔫.γ 𝔫.CD
  bg : ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → S.mM = mM → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
    ∀ (hmw : 𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝔫.mw) {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
      (A : ActStep hG 𝔫.rM 𝔫.F hj hmw hC ΩD 𝔫.γ 𝔫.CD) {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n 𝔫.mw 𝔫.F.RW ΩD W →
    ∀ U : Config N (SequenceAverages.N0 S), RegularOn S hG W U cloc → (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) →
      (∀ (W : Finset (scaleGrid S (n + 1)).Idx) (CA : ℝ), A.AdmT W CA U (bgW hG (T := walkSeq S n 𝔫.mw hmw hC) U)) ∧
        ∀ σ : CoordSetting G (r0 (hS S) 𝔫.rM) (hS S) S.mT S.k n, σ.Vref = averaged S U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) → ∀ Sb ⊆ bStarO S n,
          σ.IsReal ∧ A.Bg Sb (pt (T := walkSeq S n 𝔫.mw hmw hC) hG U (bgW hG (T := walkSeq S n 𝔫.mw hmw hC) U)) σ

/-- **The settings of `thm:fluctuation-integral` exist** (see the module documentation). The number `r_M` is chosen first, so the bound `c_J` of `c_Γ` and the bounds `ā`, `C` may depend
on it; the lower bound of the block size is `C'(1 + κ)`, with `C'` independent of `κ` and `γ`; the block size `m_F` of the walks of the activities is chosen after the constants of the minimiser, above any given number. -/
theorem exists_fluctStep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀)
    (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) :
    ∃ rM : ℝ, 0 < rM ∧ (∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) ∧ ∀ cJ : ℝ, 0 < cJ → ∀ ā : ℝ, 0 < ā → ∀ C : ℝ,
    ∃ (F : ActNums) (cA CA Cr : ℝ) (a₆ C₂₀ δ₆ C₁₈ bnp aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ),
      ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr ∧ 0 < F.cGam' ∧ F.cGam ≤ cJ ∧ F.IsGood R₀.L βd cJ ∧
      0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ₆ ∧ 0 < C₁₈ ∧ 0 < bnp ∧ 1 ≤ B₃ ∧ 0 < aV1 ∧ 0 < εBF ∧
      OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧ StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF ∧
    ∀ mlow : ℕ, ∃ mF : ℕ, mlow ≤ mF ∧ ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cloc' γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cloc' ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ (q : ℕ) (C' : ℝ), 1 ≤ C' ∧ ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∀ mm : ℝ, 0 < mm → mm ≤ a₆ → ∃ C₁₀ : ℝ, 0 < C₁₀ ∧
    ∀ mM : ℕ, C' * (1 + κ) ≤ (R₀.L : ℝ) ^ mM → ν.block.Mloc C₂₀ δ₆ κ mm ≤ R₀.L ^ mM →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM ∧
    ∀ cloc : ℝ, cloc = cloc' * min mm (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
    ∃ (εf₀ : ℝ) (𝔫 : FluctNums), 0 < εf₀ ∧ (𝔫.F = F ∧ 𝔫.mw = mF ∧ 𝔫.cA = cA ∧ 𝔫.CA = CA ∧ 𝔫.Cr = Cr ∧ 𝔫.rM = rM ∧ 𝔫.γ = γ ∧ 0 < 𝔫.cly ∧
        𝔫.C₁₀ = C₁₀ ∧ 𝔫.C₁₈ = C₁₈ ∧ 𝔫.q = q ∧ 𝔫.csp = cloc' * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)) ∧ StepOpsExist hG R₀ 𝔫 mM cloc ∧
    ∀ (α₀ α₁ E₀ : ℝ), 0 < α₀ → 0 < α₁ → min α₀ α₁ = mm → C₁₈ * α₁ ≤ bnp → 1 ≤ E₀ → ∀ k n : ℕ,
      Nonempty (LAFamily 𝔫 εf₀ hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) ∧
      ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ → ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
        BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) εf,
        c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
        Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q) ≤ εf →
        ∃ X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞, X.cut = cut := by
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
  refine ⟨rM, hrM, ⟨r, hr, hrM2⟩, fun cJ hcJ ā hā C => ?_⟩
  obtain ⟨F, mA, hRW, hRX, hFβ, hF1, hF2, hF3, hF4, hF5, haw, hγr, hFJ, HA⟩ := HA βd hβ0 hβ1 rM hrM hrM1 cJ hcJ
  obtain ⟨mB₀, HB⟩ := step_bg hG hGc hconn R₀ h28 hrM F haw hF1 hF2 hF3 hF4
  obtain ⟨cA, CA, Cr, hact⟩ := exists_actConst F N (Module.finrank ℝ (HS hG))
  have h28' : 28 ≤ 2 * hS R₀ + 1 := by rw [← SequenceAverages.L_eq]; exact h28
  obtain ⟨a₆, C₂₀, δ₆, C₁₈, bnp, aV0, aV1, B₃, εBF, a₈, RW₀, k1, k2, k3, k4, k5, k6, k7, k8, -, hbd, hSD, hFE, HL⟩ :=
    localised_action G hG hGc hconn hN R₀ h28 P₀ hP₀ h28' rM hrM hsimple hh hPG hLog hrM2 hā C
      ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb 1 one_pos
  refine ⟨F, cA, CA, Cr, a₆, C₂₀, δ₆, C₁₈, bnp, aV0, aV1, B₃, εBF, RW₀, hact, hF1, hFJ, ⟨hRW, hRX, hFβ, hF1, hF2, hF3, hF4, hF5, haw, hγr, hFJ⟩, k1, k2, k3, k4, k5, k6,
    k7, k8, hbd, hSD, hFE, fun mlow => ?_⟩
  -- the block size of the walks of the activities
  obtain ⟨mB, hmB, hmB4, hmBl⟩ : ∃ m, mB₀ ≤ m ∧ 4 ≤ m ∧ mlow ≤ m := ⟨max mB₀ (max 4 (mlow)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨γU, M₀, hγU, HA⟩ := HA (max mA mB) (le_max_left _ _)
  obtain ⟨M₁, a₉, ha₉, HB⟩ := HB (max mA mB) (hmB.trans (le_max_right _ _))
  refine ⟨max mA mB, hmBl.trans (le_max_right _ _), fun RW hRW₀ => ?_⟩
  obtain ⟨mw₀, HL⟩ := HL RW hRW₀
  -- the walk cubes of the step are larger than those of the activities
  refine ⟨max mw₀ (max mA mB + 3), fun mw hmw => ?_⟩
  have hmwF : max mA mB + 3 ≤ mw := (le_max_right _ _).trans hmw
  obtain ⟨δ₁, crl, cΓ₀, cloc', cloc'', d1, d2, d3, d4, d5, HL⟩ := HL mw ((le_max_left _ _).trans hmw)
  refine ⟨δ₁, crl, min cΓ₀ F.cGam', cloc', min γU 1, d1, d2, lt_min d3 hF1, d4, lt_min hγU one_pos, ?_⟩
  intro ν n1 n2 n3 n4 hδM hϱ
  obtain ⟨q, HL⟩ := HL ν n1 n2 n3 n4 hδM hϱ
  -- the lower bound of the block size
  obtain ⟨CB, -, HM⟩ := exists_blockThr_linear hact.1 F.δI_pos CA
  obtain ⟨C', hC'1, hC₀, hC₁, hC₂, hC₃, hC₄, hC₅⟩ : ∃ C' : ℝ, 1 ≤ C' ∧ M₀ ≤ C' ∧ M₁ ≤ C' ∧ CB ≤ C' ∧ cloc' / a₉ ≤ C' ∧ (R₀.L : ℝ) ^ (mw + 1) ≤ C' ∧
      2 * (27 + R₀.L) * (R₀.L : ℝ) ^ ν.mc ≤ C' :=
    ⟨max 1 (max M₀ (max M₁ (max CB (max (cloc' / a₉) (max ((R₀.L : ℝ) ^ (mw + 1)) (2 * (27 + R₀.L) * (R₀.L : ℝ) ^ ν.mc)))))),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨q, C', hC'1, fun κ hκ γ hγ hγ0 hγl => ?_⟩
  have hκ0 : 0 ≤ κ := le_trans (by unfold kappaL; positivity) hκ
  obtain ⟨CD, HA⟩ := HA γ hγ (hγ0.trans (min_le_left _ _))
  replace HM := HM κ hκ0
  have hγ1 : γ ≤ 1 := hγ0.trans (min_le_right _ _)
  refine fun mm hmm hmm6 => ?_
  obtain ⟨C₁₀, hC₁₀, HL⟩ := HL κ hκ mm hmm hmm6
  refine ⟨C₁₀, hC₁₀, fun mM hM hMloc => ?_⟩
  have hM' : C' ≤ (R₀.L : ℝ) ^ mM := (le_mul_of_one_le_right (zero_le_one.trans hC'1) (by linarith only [hκ0])).trans hM
  have hM₀ := hC₀.trans hM'
  have hM₁ := hC₁.trans hM'
  have hM₂ : CB * (1 + κ) ≤ (R₀.L : ℝ) ^ mM := (mul_le_mul_of_nonneg_right hC₂ (by linarith only [hκ0])).trans hM
  have hM₃ := hC₃.trans hM'
  have hM₄ := hC₄.trans hM'
  have hM₅ := hC₅.trans hM'
  have hmM : mw + 1 ≤ mM := (Nat.pow_le_pow_iff_right hL2).1 (by exact_mod_cast hM₄)
  have hmF : max mA mB ≤ mM := by omega
  refine ⟨by exact_mod_cast hM₅, fun cloc hcloc => ?_⟩
  obtain ⟨cΓ, hcΓ⟩ : ∃ x, x = min cΓ₀ F.cGam' := ⟨_, rfl⟩
  have hcΓ0 : 0 < cΓ := by rw [hcΓ]; exact lt_min d3 hF1
  rw [← hcΓ] at hcloc ⊢
  obtain ⟨-, εf₀, hεf₀, HL⟩ := HL mM hMloc cΓ γ hcΓ0 (hcΓ.le.trans (min_le_left _ _)) hγ hγl cloc _ _ hcloc rfl rfl
  have hM0' : (0 : ℝ) < (R₀.L : ℝ) ^ mM := pow_pos hL0 _
  have hm0' : 0 < min mm (min γ cΓ) := lt_min hmm (lt_min hγ hcΓ0)
  refine ⟨εf₀, ⟨rM, a₈, εf₀, C₁₀, _, _, C₁₈, q, F, max mA mB, γ, CD, cA, CA, Cr⟩, hεf₀,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, div_pos (mul_pos d5 hm0') (pow_pos hM0' 2), rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩, fun α₀ α₁ E₀ hα₀ hα₁ hmin h18 hE k n => ?_⟩
  -- the operators, and the background with the constant `c_loc`
  · intro S n hSL hSM hj hwide hsep hΩ hmw' hC ΩD _ hgrid
    exact HA S n hSL hj hwide hsep hΩ (by rw [hSL, hSM]; exact hM₀) hmw' hC ΩD hgrid
  · intro S n hSL hSM hj hwide hsep hΩ hmw' hC ΩD _ A W hWs U hUr hU1
    have hcl0 : 0 < cloc := by rw [hcloc]; positivity
    have hhS : hS S = hS R₀ := by unfold hS; rw [hSL]
    refine HB γ hγ S n hSL hj hwide hsep hΩ (by rw [hSL, hSM]; exact hM₁) hmw' hC CD A hWs U cloc hcl0 hUr hU1 ?_ hr0 hLog (hhS.symm ▸ hrM2)
    have e : (R₀.L : ℝ) ^ mM * cloc = cloc' / (R₀.L : ℝ) ^ mM * min mm (min γ cΓ) := by
      rw [hcloc]; field_simp
    rw [hSL, hSM, e, min_eq_right hγ1]
    exact mul_le_mul ((div_le_iff₀ hM0').2 ((div_le_iff₀' ha₉).1 hM₃)) ((min_le_right _ _).trans (min_le_left _ _)) hm0'.le ha₉.le
  obtain ⟨Vb, Vp, Vl, hcl⟩ := HL α₀ α₁ E₀ hα₀ hα₁ hmin h18 hE k n
  refine ⟨⟨⟨Vb, Vp, Vl, hcl⟩⟩, fun εf hεf hεf' => ?_⟩
  have hcl := hcl εf hεf hεf'
  intro 𝒢 𝒞 hargs hin hbs cut ht₁ ht₂
  have hSL := 𝒢.L_eq
  have hM0 : (0 : ℝ) < (R₀.L : ℝ) ^ mM := pow_pos hL0 _
  have hLM : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by rw [hSL, 𝒢.mM_eq]
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hmw' : max mA mB ≤ (oldSeq 𝒢.S n).mM := hmF.trans 𝒢.mM_eq.ge
  have hC : RetainedBaseCells (oldSeq 𝒢.S n) (max mA mB) := retained_base_cells (S := oldSeq 𝒢.S n) hmw'
  have hΩ : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty _ (by omega)
  -- the Dirichlet domain is a union of the cubes of the activities, and `W` is a support for them
  have hν : ν.mw ≤ (oldSeq 𝒢.S n).mM := (show mw ≤ 𝒢.S.mM by rw [𝒢.mM_eq]; omega).trans' n4.le
  have hCν : RetainedBaseCells (oldSeq 𝒢.S n) ν.mw := retained_base_cells (S := oldSeq 𝒢.S n) hν
  have hL12 : 12 ≤ 𝒢.S.L := by rw [hSL]; omega
  have hM12 : 12 ≤ (walkSeq 𝒢.S n ν.mw hν hCν).L ^ (walkSeq 𝒢.S n ν.mw hν hCν).mM := by
    show 12 ≤ 𝒢.S.L ^ ν.mw
    exact hL12.trans (Nat.le_self_pow (by omega) _)
  have hR12 : 12 * (walkSeq 𝒢.S n ν.mw hν hCν).L ≤ (walkSeq 𝒢.S n ν.mw hν hCν).R := by
    show 12 * 𝒢.S.L ≤ 𝒢.S.R * 𝒢.S.L ^ (𝒢.S.mM - ν.mw)
    exact Nat.mul_le_mul ((by norm_num : 12 ≤ 27).trans 𝒢.step.sep)
      (Nat.le_self_pow (by have := 𝒢.mM_eq; omega) _)
  have hcells := RetainedUnit.cells_of_gridDirichlet (walkSeq 𝒢.S n ν.mw hν hCν) hM12 hR12 (𝒢.grid hν hCν hM12 hR12)
  have hgrid : ∀ hM hR, WalkBridge.GridDirichlet (walkSeq 𝒢.S n (max mA mB) hmw' hC) hM hR 𝒢.ΩD := fun hM hR =>
    RetainedUnit.gridDirichlet_reblock (oldSeq 𝒢.S n) (max mA mB) hmw' (by omega : max mA mB ≤ ν.mw) hν hC hcells hM hR
  have hWs : IsWalkSupport 𝒢.S n (max mA mB) F.RW 𝒢.ΩD 𝒢.W := 𝒢.supportW.of_le (by
    have h1 : F.RW + 12 ≤ 𝒢.S.L ^ 3 := by
      rw [hRW, hSL]
      have h2 : 212 ≤ R₀.L ^ 2 := (by norm_num : 212 ≤ 49 ^ 2).trans (Nat.pow_le_pow_left h49 2)
      calc 200 * R₀.L + 12 ≤ 212 * R₀.L := by omega
        _ ≤ R₀.L ^ 2 * R₀.L := Nat.mul_le_mul_right _ h2
        _ = R₀.L ^ 3 := (pow_succ _ _).symm
    calc (F.RW + 12) * 𝒢.S.L ^ max mA mB ≤ 𝒢.S.L ^ 3 * 𝒢.S.L ^ max mA mB := Nat.mul_le_mul_right _ h1
      _ = 𝒢.S.L ^ (3 + max mA mB) := (pow_add _ _ _).symm
      _ ≤ 𝒢.S.L ^ ν.mw := Nat.pow_le_pow_right 𝒢.S.Lpos (by omega)
      _ ≤ (ν.RW + 12) * 𝒢.S.L ^ ν.mw := Nat.le_mul_of_pos_left _ (by omega))
  have hA := HA 𝒢.S n hSL hj 𝒢.wide 𝒢.step.sep hΩ (hLM.symm ▸ hM₀) hmw' hC 𝒢.ΩD hgrid
  -- the background with the constant `c_loc`
  have hm0 : 0 < min mm (min γ cΓ) := lt_min hmm (lt_min hγ hcΓ0)
  have hcl0 : 0 < cloc := by rw [hcloc]; positivity
  have hUr : RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U cloc := 𝒢.regularOn
  have hMcl : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * cloc ≤ a₉ * min 1 γ := by
    have e : (R₀.L : ℝ) ^ mM * cloc = cloc' / (R₀.L : ℝ) ^ mM * min mm (min γ cΓ) := by
      rw [hcloc]; field_simp
    rw [hLM, e, min_eq_right hγ1]
    exact mul_le_mul ((div_le_iff₀ hM0).2 ((div_le_iff₀' ha₉).1 hM₃)) ((min_le_right _ _).trans (min_le_left _ _)) hm0.le
      ha₉.le
  have hhS : hS 𝒢.S = hS R₀ := by unfold hS; rw [hSL]
  obtain ⟨hadm, hBg⟩ := HB γ hγ 𝒢.S n hSL hj 𝒢.wide 𝒢.step.sep hΩ (hLM.symm ▸ hM₁) hmw' hC CD hA hWs 𝒢.D.U cloc hcl0 hUr
    (fun i x h => 𝒢.D.U_outside i x h) hMcl hr0 hLog (hhS.symm ▸ hrM2)
  -- the coordinates
  obtain ⟨m₁, hm₁, σ, α, a₄, BH, C₆, d, hσV, hσc, -⟩ := ((hcl 𝒢).1 𝒞 hargs).1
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
    lieC := AverageHolo.carrier_le_complexified G hGc hconn
    bgArgs := hargs }, rfl⟩

end WalkFamilies
end CoreLean
