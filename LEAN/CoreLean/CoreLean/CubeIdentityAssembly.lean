module

public import CoreLean.CubeRealHyps
public import CoreLean.CubeFixedChart
public import CoreLean.CubeAnalyticB
public import CoreLean.CubeBall
public import CoreLean.CubeIdentityComplex
public import CoreLean.CubeFactsExplicit

@[expose] public section

/-! # `prop:cube-gauge`, CG6f-2: the identity `(𝐔₀^u)^ĝ = W` on the ball `𝒜`

Proof of `prop:cube-gauge`, "The transformation", assembled. Constants: `c_D, K` of `cube_dev_facts` (the deviation of
the data of `e^{ia₀A}U` from those of `U`), `c_C` of `cube_chart_facts` (the charts of `def:derived-minimiser` and the
orbits of the moved data on the minimal sequence of `□₀`), `c_ax` of `retained_support_axial_chart`, and `r_G` of
`lem:logarithm`(ii) (`cubeX_mem`). Under the smallness conditions listed as hypotheses (each a bound of `α'₀`, `ρ`, or
`c_X = 48ℓ(a₀/a_{n+1})(√Nα'₀ + 10ρ)` by one of these constants), at every point `A'` of the ball
`𝒜 = {a_{n+1}‖A'‖ < ρ, a_{n+1}²‖∇_UA'‖ < ρ}` with values in `𝔤^c`:
* the deviation `B(A')` of `e^{ia₀A'}U` from `D(U)` is defined, `‖B‖ ≤ KLρ`, with values in `𝔤^c` (in `𝔤` at real
  `A'`), and the data of `e^{ia₀A''}U` are analytic at `A'`; a chart at `U` with `ε₁ = 2L²α'₀ + 2(K + 1)Lρ` exists, and
  the moved data have orbits of small constants;
* `‖𝐔^u − id‖ ≤ ½` (`cube_ball_dev`), `X(A') ∈ 𝔤^c` (`cubeX_mem`), `a_{n+1}‖X‖ ≤ c_X` (`cubeX_size`), and the same facts
  hold for `B''(A')` at the trivial base;
* at the real points, the hypotheses of `cube_identity_real` (`cube_real_hyps`, `cubeGauge_minimal`,
  `cubeDerived_axial`, `orbit_layerData`, `cube_data_eq`), and the identity holds there;
* the two sides are analytic (`fixed_side_analyticAt`, `cube_side_analyticAt`) and the derived minimiser is the fixed
  chart's configuration on the bonds of `□₀` (`cubeDerived_eq_fixed`);
so the identity holds at `A'` (`cube_identity_of_facts`): `cube_identity`.
* `cube_identity`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The values of `formT A'` are values of `A'`. -/
theorem formT_mem {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {A' : XBonds S (cube0 S n k) → Mat} {s : Set Mat}
    (hA : ∀ b, A' b ∈ s) (b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)) :
    formT S Q n hn k A' b ∈ s := by
  unfold formT
  exact hA ⟨b.val, b.2⟩

open Classical in
/-- **The identity `(𝐔₀^u)^ĝ = W` on the ball `𝒜`** (see the module documentation). -/
theorem cube_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cD K cC rG : ℝ, 0 < cD ∧ 0 ≤ K ∧ 0 < cC ∧ 0 < rG ∧ rG < 1 ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
      (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) (α₀ ρ : ℝ),
      (∀ b, U b ∈ G.carrier) → 0 ≤ α₀ → 0 < ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
        hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν x : Mat) - 1) ≤
          α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) →
      (S.L : ℝ) ^ 2 * α₀ ≤ min cD cC → (S.L : ℝ) * ρ ≤ min cD cC →
      (S.L : ℝ) * (48 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (a0 S / sp S.L S.k (n + 1)) *
        (Real.sqrt N * α₀ + 10 * ρ)) ≤ min cD cC →
      Real.sqrt N * α₀ ≤ 1 / 512 → ρ ≤ 1 / 512 →
      Real.exp (a0 S * ρ / sp S.L S.k (n + 1)) ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2 →
      24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
        ((Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2) ≤ 1 / 2 →
      a0 S * ρ / sp S.L S.k (n + 1) ≤ 1 →
      24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
        (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) +
          ((1 + 2 * (a0 S * ρ / sp S.L S.k (n + 1))) ^ 4 - 1)) ≤ rG →
      K * ((S.L : ℝ) * (48 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (a0 S / sp S.L S.k (n + 1)) *
        (Real.sqrt N * α₀ + 10 * ρ))) < Q.P.C_d * cubeEps S Q →
    ∀ A' ∈ cubeBall S n k U ρ, (∀ b, A' b ∈ G.lieC) →
    ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge (cubeU S n k (cubeMkPair n k A' U J))).gauge
        (CubeChart.ghat Q n hn k (cubeMkPair n k A' U J) U)) μ x = c.W (cubeMkPair n k A' U J) μ x := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cD, K, hcD, hK, hDev⟩ := cube_dev_explicit G hG hGc R₀ P₀ hP₀
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cC, hcC, hCh⟩ := cube_chart_explicit G hG hGc hconn R₀ P₀ hP₀ hcax hK
  obtain ⟨rG, hrG0, hrG1, hXmem⟩ := cubeX_mem G hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨cD, K, cC, rG, hcD, hK, hcC, hrG0, hrG1, ?_⟩
  intro S Q hSL hSame hϱ hM h10 n hn k c U J α₀ ρ hU hα₀ hρ hplU hs1 hs2 hs3 hsN hsρ hexp hball hr1 hcrude hKX
    A' hA hAl μ x hx
  -- the setting
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  obtain ⟨hmem, hdata, hmin⟩ := cube_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hCd := Q.P.one_le_C_d
  set cX : ℝ := 48 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) * (a0 S / sp S.L S.k (n + 1)) *
    (Real.sqrt N * α₀ + 10 * ρ) with hcXdef
  have hcX : 0 < cX := by
    rw [hcXdef]
    have h1 : (0 : ℝ) < ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) := by
      have := S.Lpos; exact_mod_cast (by positivity : 0 < 2 * (6 * S.L ^ (S.mM + n)))
    have h2 : 0 < Real.sqrt N * α₀ + 10 * ρ := by
      have := mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hα₀; linarith only [this, hρ]
    have h3 : 0 < a0 S / sp S.L S.k (n + 1) := div_pos ha hsp
    positivity
  have hUG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S (cube0 S n k)) U) := fun κ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hU _
    · exact G.carrier.one_mem
  have hOneG : LatticeKappa.IsGField G (fun _ _ => (1 : GLN) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hPlOne : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν y →
      hs ((plaq (fun _ _ => (1 : GLN) : Config N (SequenceAverages.N0 S)) μ ν y : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k (n + 1)) ^ 2 := fun μ ν y _ _ => by
    rw [plaq_one, Units.val_one, sub_self, zero_mul, CoreLean.SupportCont.hs_zero]
  have hs1D : (S.L : ℝ) ^ 2 * α₀ ≤ cD := hs1.trans (min_le_left _ _)
  have hs1C : (S.L : ℝ) ^ 2 * α₀ ≤ cC := hs1.trans (min_le_right _ _)
  have hs2D : (S.L : ℝ) * ρ ≤ cD := hs2.trans (min_le_left _ _)
  have hs2C : (S.L : ℝ) * ρ ≤ cC := hs2.trans (min_le_right _ _)
  have hs3D : (S.L : ℝ) * cX ≤ cD := hs3.trans (min_le_left _ _)
  have hs3C : (S.L : ℝ) * cX ≤ cC := hs3.trans (min_le_right _ _)
  -- the deviation and the charts at the base `U`, and at the trivial base
  have hDU := hDev S Q hSL hSame hϱ hM n hn k
    (supportedConfigValue S (fineSet S (cube0 S n k)) U) hUG α₀ ρ hα₀ hρ hs1D hs2D hplU
  have hD1 := hDev S Q hSL hSame hϱ hM n hn k
    (fun _ _ => 1) hOneG 0 cX le_rfl hcX (by rw [mul_zero]; exact hcD.le) hs3D hPlOne
  obtain ⟨hexU, horbU⟩ := hCh S Q hSL hSame hϱ hM n hn k
    (supportedConfigValue S (fineSet S (cube0 S n k)) U) hUG α₀ ρ hα₀ hρ hs1C hs2C hplU
  obtain ⟨-, horb1⟩ := hCh S Q hSL hSame hϱ hM n hn k
    (fun _ _ => 1) hOneG 0 cX le_rfl hcX (by rw [mul_zero]; exact hcC.le) hs3C hPlOne
  -- the forms on the bonds of `T_□`
  have hq : ∀ A'' : XBonds S (cube0 S n k) → Mat,
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (pairConfig S (cubeMkPair n k A'' U J)) =
      supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A'') :=
    fun A'' => restrict_pair_eq_move Q n hn k U J A''
  have bondB : ∀ A'' ∈ cubeBall S n k U ρ, ∀ b : XBonds S (cube0 S n k),
      sp S.L S.k (n + 1) * ‖A'' b‖ < ρ := fun A'' hA'' b => by
    have h1 : ‖formValue S (cube0 S n k) A'' b.val.1 b.val.2‖ ≤
        sup1On S (cube0 S n k) (formValue S (cube0 S n k) A'') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A'' q.1 q.2‖)
        (a := b.val) b.2
    rw [formValue_on S A'' b.2] at h1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hsp.le) hA''.1
  -- the facts at a point of the ball
  have devU := fun (A'' : XBonds S (cube0 S n k) → Mat) (hA'' : A'' ∈ cubeBall S n k U ρ)
      (hl : ∀ b, A'' b ∈ G.lieC) =>
    hDU (formT S Q n hn k A'') (formT_mem Q n hn k hl) (fun b => (bondB A'' hA'' _).le)
  have hεU : 0 < 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ) := by
    have : 0 < 2 * (K + 1) * ((S.L : ℝ) * ρ) := by positivity
    have : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) := by positivity
    linarith
  have hLρ : 0 < (S.L : ℝ) * ρ := by positivity
  have hL2α : 0 ≤ (S.L : ℝ) ^ 2 * α₀ := by positivity
  have hKLρ : 0 ≤ K * ((S.L : ℝ) * ρ) := mul_nonneg hK hLρ.le
  have hKless : K * ((S.L : ℝ) * ρ) < 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ) := by
    have e : 2 * (K + 1) * ((S.L : ℝ) * ρ) = 2 * (K * ((S.L : ℝ) * ρ)) + 2 * ((S.L : ℝ) * ρ) := by ring
    rw [e]; linarith only [hLρ, hL2α, hKLρ]
  have hKU : ∀ t, t ≤ K * ((S.L : ℝ) * ρ) →
      t < Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ)) := fun t ht => by
    have h1 := hKless
    have h2 : 2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ) ≤
        Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ)) :=
      le_mul_of_one_le_left hεU.le hCd
    linarith only [ht, h1, h2]
  -- the fixed chart at the base `U`
  obtain ⟨hdef0, hn0, -, -, -⟩ := devU 0 (zero_mem_cubeBall k U hρ) (fun _ => (G.lieCSubmodule hG).zero_mem)
  obtain ⟨d₀, hd₀⟩ := hexU _ hdef0 (hKU _ hn0)
  -- the gauge of contours and `X` on the ball
  have hball' : 12 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
      ((Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2) ≤ 1 / 2 := by
    have : 0 ≤ ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
        ((Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2) := by positivity
    linarith only [hball, this]
  have hexp' : Real.exp (ρ * (a0 S / sp S.L S.k (n + 1))) ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2 := by
    rw [show ρ * (a0 S / sp S.L S.k (n + 1)) = a0 S * ρ / sp S.L S.k (n + 1) by ring]; exact hexp
  have hWb : ∀ A'' ∈ cubeBall S n k U ρ, ∀ ν y, y ∈ bondsOf (fineSet S (cube0 S n k)) ν →
      ‖cubeW S n k U J A'' ν y - 1‖ ≤ 24 * ((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ) *
        ((Real.sqrt N * α₀ + 10 * ρ) * (a0 S / sp S.L S.k (n + 1)) ^ 2) := fun A'' hA'' ν y hy =>
    cube_ball_dev hn h10 k hU hα₀ hplU J A'' hρ.le hA''.1.le hA''.2.le hsN hsρ hN hexp' hball' hy
  have hr0 : 0 < a0 S * ρ / sp S.L S.k (n + 1) := by positivity
  have hcrudeB : ∀ A'' ∈ cubeBall S n k U ρ, ∀ b, a0 S * ‖A'' b‖ < a0 S * ρ / sp S.L S.k (n + 1) :=
    fun A'' hA'' b => by
    have h := bondB A'' hA'' b
    have h1 : ‖A'' b‖ < ρ / sp S.L S.k (n + 1) := by rw [lt_div_iff₀ hsp, mul_comm]; exact h
    calc a0 S * ‖A'' b‖ < a0 S * (ρ / sp S.L S.k (n + 1)) := mul_lt_mul_of_pos_left h1 ha
      _ = a0 S * ρ / sp S.L S.k (n + 1) := by ring
  have hXl : ∀ A'' ∈ cubeBall S n k U ρ, (∀ b, A'' b ∈ G.lieC) →
      ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
        CubeChart.X Q n hn k (cubeMkPair n k A'' U J) b ∈ G.lieC := fun A'' hA'' hl b =>
    (hXmem hn h10 k hU hα₀ hplU J hr0 hr1 hexp hcrude b.2 A'' (hcrudeB A'' hA'')).1 hl
  have hXr : ∀ A'' ∈ cubeBall S n k U ρ, (∀ b, A'' b ∈ G.lie) →
      ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
        CubeChart.X Q n hn k (cubeMkPair n k A'' U J) b ∈ G.lie := fun A'' hA'' hr b =>
    (hXmem hn h10 k hU hα₀ hplU J hr0 hr1 hexp hcrude b.2 A'' (hcrudeB A'' hA'')).2 hr
  have hXb : ∀ A'' ∈ cubeBall S n k U ρ,
      ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
        sp S.L S.k (n + 1) * ‖CubeChart.X Q n hn k (cubeMkPair n k A'' U J) b‖ ≤ cX := fun A'' hA'' b => by
    have h := cubeX_size k U J A'' b.val.1 b.val.2 (hWb A'' hA'' _ _ b.2) hball
    refine h.trans (le_of_eq ?_)
    rw [hcXdef]
    field_simp
    ring
  have dev1 := fun (A'' : XBonds S (cube0 S n k) → Mat) (hA'' : A'' ∈ cubeBall S n k U ρ)
      (hl : ∀ b, A'' b ∈ G.lieC) =>
    hD1 (CubeChart.X Q n hn k (cubeMkPair n k A'' U J)) (hXl A'' hA'' hl) (hXb A'' hA'')
  -- the chart at a point, and the derived minimiser through the fixed chart
  have pointD : ∀ A'' ∈ cubeBall S n k U ρ, (∀ b, A'' b ∈ G.lieC) →
      Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (pairConfig S (cubeMkPair n k A'' U J)))) := fun A'' hA'' hl => by
    obtain ⟨hdef, hn', -, -, -⟩ := devU A'' hA'' hl
    obtain ⟨d, -⟩ := hexU _ hdef (hKU _ hn')
    rw [hq]
    exact ⟨d.toDerived⟩
  have hAxC' : ∀ (X : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N)
      (α : ℝ), 0 ≤ α → (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) X α →
      AxialTransportData G (cubeT S Q n hn k) .mean
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) X) :=
    fun X α hα hαc hX => hAxC (cubeT S Q n hn k) hTh hRM _ hcol X α hα hαc hX
  obtain ⟨F, hFdef⟩ : ∃ F : (XBonds S (cube0 S n k) → Mat) → Config N (SequenceAverages.N0 S), F = fun A'' =>
    d₀.moved (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A''))) := ⟨_, rfl⟩
  have ident : ∀ A'' ∈ cubeBall S n k U ρ, (∀ b, A'' b ∈ G.lieC) →
      ∀ ν y, y ∈ bondsOf (fineSet S (cube0 S n k)) ν →
        cubeDerived (S := S) Q n hn k (cubeMkPair n k A'' U J) U ν y = F A'' ν y := fun A'' hA'' hl ν y hy => by
    obtain ⟨hdef, hn', hlie, -, -⟩ := devU A'' hA'' hl
    have hD := pointD A'' hA'' hl
    have hchosen := (Classical.choice hD).small
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min (Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ)))
      (Q.P.C_d * (Classical.choice hD).ε₁)) (2 * ((S.L : ℝ) ^ 2 * α₀) + 2 * (K + 1) * ((S.L : ℝ) * ρ)) := ⟨_, rfl⟩
    have hBn : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (pairConfig S (cubeMkPair n k A'' U J)))‖ < r := by
      have h1 : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U))
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (pairConfig S (cubeMkPair n k A'' U J)))‖ ≤ K * ((S.L : ℝ) * ρ) := by rw [hq]; exact hn'
      have h2 := hKless
      rw [hrdef]
      exact lt_min (lt_min (hKU _ h1) hchosen) (lt_of_le_of_lt h1 h2)
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hBn
    have hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (pairConfig S (cubeMkPair n k A'' U J))) c ∈ G.lieC := by rw [hq]; exact hlie
    have h := cubeDerived_eq_fixed hGc Q n hn k (cubeMkPair n k A'' U J) U d₀ hD hcol hRM hComplex hAxC' hr
      (by rw [hd₀, hrdef]; exact (min_le_left _ _).trans (min_le_left _ _))
      (by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _))
      (fun B hB hreal => horbU B (le_of_lt (lt_of_lt_of_le hB (by rw [hrdef]; exact min_le_right _ _))) hreal) hBn hBl
    have hb := congrFun h ⟨(ν, y), hy⟩
    rw [hq] at hb
    rw [hFdef]
    exact hb
  have hLcX : 0 ≤ (S.L : ℝ) * cX := by positivity
  have hKless1 : K * ((S.L : ℝ) * cX) ≤ 2 * ((S.L : ℝ) ^ 2 * 0) + 2 * (K + 1) * ((S.L : ℝ) * cX) := by
    have e : 2 * ((S.L : ℝ) ^ 2 * 0) + 2 * (K + 1) * ((S.L : ℝ) * cX) =
        2 * (K * ((S.L : ℝ) * cX)) + 2 * ((S.L : ℝ) * cX) := by ring
    rw [e]; linarith only [hLcX, mul_nonneg hK hLcX]
  have hεc : 0 ≤ cubeEps S Q := div_nonneg Q.P.aV1'_pos.le Q.P.C_d'_pos.le
  have hKX' : ∀ t, t ≤ K * ((S.L : ℝ) * cX) → t < Q.P.C_d * cubeEps S Q := fun t ht => lt_of_le_of_lt ht hKX
  have hWT : ∀ A'' ∈ cubeBall S n k U ρ,
      ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
        ‖cubeW S n k U J A'' b.val.1 b.val.2 - 1‖ < 1 := fun A'' hA'' b =>
    lt_of_le_of_lt ((hWb A'' hA'' _ _ b.2).trans hball) (by norm_num)
  -- the two sides are analytic
  have hF : ∀ ν y, ∀ A'' ∈ cubeBall S n k U ρ, (∀ b, A'' b ∈ G.lieC) →
      AnalyticAt ℂ (fun B₀ => (((F B₀).gauge (blockConst (cubeT S Q n hn k)
        (cubeU S n k (cubeMkPair n k B₀ U J))) ν y : GLN) : Mat)) A'' := fun ν y A'' hA'' hl => by
    obtain ⟨hdef, hn', hlie, hdat, -⟩ := devU A'' hA'' hl
    rw [hFdef]
    exact fixed_side_analyticAt Q n hn k U J d₀ A'' hdef hdat (by rw [hd₀]; exact hKU _ hn') hlie ν y
  have hH : ∀ ν y, ∀ A'' ∈ cubeBall S n k U ρ, (∀ b, A'' b ∈ G.lieC) →
      AnalyticAt ℂ (fun B₀ => ((c.W (cubeMkPair n k B₀ U J) ν y : GLN) : Mat)) A'' := fun ν y A'' hA'' hl => by
    obtain ⟨hdef, hn', hlie, hdat, -⟩ := dev1 A'' hA'' hl
    exact cube_side_analyticAt c U J hmem (hdata _ hεc) hmin A'' (hWT A'' hA'') hdef hdat (hKX' _ hn') hlie ν y
  -- the identity at the real points
  have hReal : ∀ ν y, y ∈ bondsOf (fineSet S (cube0 S n k)) ν → ∀ A'' ∈ cubeBall S n k U ρ,
      (∀ b, A'' b ∈ G.lie) →
      (F A'').gauge (blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A'' U J))) ν y =
        c.W (cubeMkPair n k A'' U J) ν y := fun ν y hy A'' hA'' hr => by
    have hl : ∀ b, A'' b ∈ G.lieC := fun b => G.lie_subset_lieC (hr b)
    have hdv := devU A'' hA'' hl
    have hdv1 := dev1 A'' hA'' hl
    have hdefU := hdv.1
    have hnU := hdv.2.1
    have hrealU := hdv.2.2.2.2
    have hdef1 := hdv1.1
    have hn1 := hdv1.2.1
    have hreal1 := hdv1.2.2.2.2
    have hBr0 := hrealU (formT_mem Q n hn k hr)
    have hBr : ∀ c : LBond (cubeT S Q n hn k), supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (pairConfig S (cubeMkPair n k A'' U J))) c ∈ G.lie := by
      rw [hq]; exact hBr0
    have hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (pairConfig S (cubeMkPair n k A'' U J))) c ∈ G.lieC := fun c => G.lie_subset_lieC (hBr c)
    have hB''r := hreal1 (hXr A'' hA'' hr)
    have hD := pointD A'' hA'' hl
    have hu := cubeU_mem n k hU J hr
    -- the orbits of the data of `𝐔` and of `𝐔₀^u`
    obtain ⟨α₁, hα₁, hα₁c, hO1⟩ := horbU _ (le_of_lt (lt_of_le_of_lt hnU hKless)) hBr0
    have hOrbU := orbit_layerData hdefU hO1
    rw [← hq] at hOrbU
    obtain ⟨α₂, hα₂, hα₂c, hO2⟩ := horb1 _ (hn1.trans hKless1) hB''r
    have hO2' := orbit_layerData hdef1 hO2
    have hdat := cube_data_eq Q n hn k (cubeMkPair n k A'' U J) U hD hBl hcol hRM (hWT A'' hA'')
    have hOrbV := orbit_congr (fun c hc => (hdat c hc).symm) hO2'
    obtain ⟨hF₀, hFV⟩ := cube_real_hyps Q n hn k (cubeMkPair n k A'' U J) U hComplex hAxC' hD hBr hcol hRM hu
      hα₁ hα₁c hα₂ hα₂c hOrbU hOrbV
    have hVmin := cubeGauge_minimal Q n hn k (cubeMkPair n k A'' U J) U hComplex hD hBr hcol hRM hu
    have hAx := cubeDerived_axial Q n hn k (cubeMkPair n k A'' U J) U hD hBl
    have hid := cube_identity_real c (cubeMkPair n k A'' U J) U hmem (hdata _ hεc) hmin hcol hRM hD hBl
      (hWT A'' hA'') hdef1 (hKX' _ hn1) hB''r (fun x _ => hu x) hF₀ hOrbV hVmin hFV hAx ν y hy
    rw [gauge_ghat] at hid
    refine Eq.trans ?_ hid
    simp only [Config.gauge]
    rw [ident A'' hA'' hl ν y hy]
  exact cube_identity_of_facts hGc c U J hρ F hF hH hReal hA hAl (ident A' hA hAl) μ x hx

end RetainedSmallField
end CoreLean

end
