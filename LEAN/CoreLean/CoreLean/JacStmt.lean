import CoreLean.JacF
import CoreLean.UnitMapsProof

/-!
# `lem:jacobian-factor` in the setting of `lem:unit-maps`

`JacobianFactorStatement`, `jacobian_factor`: at a bond `c = (y, y + Le_μ)` of `T^{(n+1)}` and `𝐕 = e^{iX}V` with `V`
a gauge field whose plaquettes with corners in `Δ'_c` are within `α` of `id`, `X` with values in `𝔤^c`, `‖X‖_∞ ≤ ξ`
on the bonds of `Δ'_c`, `α + ξ ≤ c_um`:
(i) there is a gauge transformation `u` with values in `G`, `u(c₋) = id`, with `‖E_c‖ ≤ 1/4` for
`E_c = L⁴q_cAd_{u(z_c)}^{-1} - I` on `𝔤^c`, and `𝗓_c = -tr log(I + E_c)` is the same for every `g ∈ G` in the place of
`u(z_c)` with `‖E‖ ≤ 1/4`;
(ii) `|𝗓_c| ≤ d/3` and `(σ₀ det(Lq_c))^{-1} = σ₀^{-1}L^{3d}e^{𝗓_c}` (the determinant on `𝔤^c`, `d = dim 𝔤`);
(iii) `X ↦ 𝗓_c(e^{iX}V)` is holomorphic;
(iv) at `X = 0`, `q_c` preserves `𝔤`, `𝗓_c` is real, `det(Lq_c|_𝔤) > 0`, and
`-log(σ₀|det(Lq_c)|) = 3d log L - log σ₀ + 𝗓_c`;
(v) under a gauge transformation `w` with values in `G` on the sites of `Δ'_c` for which `𝐕^w` is of the form of the
hypothesis, `𝗓_c(𝐕^w) = 𝗓_c(𝐕)`.

The inputs: `um_bondHyp` (the axial gauge of `V` and `lem:unit-average-bond` at `𝐕`), `unitMaps` (the holomorphy of
`Q̃` in `(X, B)`, its values in `𝔤` at `X = 0`, its covariance), `qc_mem_lieC`, and `JacF`. The statements of
`unitMaps` for the small forms `B` give those for the maps `q_c` by linearity (`clm_ext_small`, `mem_of_small`).
-/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace JacStmt

open RelativeAverage JacLog JacReal JacZ JacF RetainedUnit AverageHolo LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Two linear maps of the matrices which agree near `0` are equal. -/
lemma clm_ext_small {T S : Mat →L[ℂ] Mat} {ε : ℝ} (hε : 0 < ε) (h : ∀ Z : Mat, ‖Z‖ < ε → T Z = S Z) : T = S := by
  ext1 Z
  set t : ℝ := ε / (2 * (‖Z‖ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have hsmall : ‖(t : ℂ) • Z‖ < ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ht]
    have hZ := norm_nonneg Z
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 := h _ hsmall
  rw [map_smul, map_smul] at h1
  exact smul_right_injective _ (by exact_mod_cast ht0.ne') h1

/-- A linear map of the matrices which maps the small elements of `𝔤` into `𝔤` preserves `𝔤`. -/
lemma mem_of_small {G : GaugeGroup N} {T : Mat →L[ℂ] Mat} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Z ∈ G.lie, ‖Z‖ < ε → T Z ∈ G.lie) : ∀ Z ∈ G.lie, T Z ∈ G.lie := by
  intro Z hZ
  set t : ℝ := ε / (2 * (‖Z‖ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have hsmall : ‖(t : ℂ) • Z‖ < ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ht]
    have hZ := norm_nonneg Z
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 := h _ (G.smul_mem_lie hZ t) hsmall
  rw [map_smul] at h1
  have h2 := G.smul_mem_lie h1 t⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht0.ne', Complex.ofReal_one, one_smul] at h2

lemma deltaB_lie {G : GaugeGroup N} {n : ℕ} [NeZero n] (b : Fin 4 × Site n) {Z : Mat} (hZ : Z ∈ G.lie) :
    ∀ ν z, deltaB (N := N) b Z ν z ∈ G.lie := fun ν z => by
  rw [deltaB_apply]; split_ifs
  · exact hZ
  · exact G.zero_mem_lie

lemma normC_zero {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) : normC y h μ (0 : Form1 N n) = 0 := by
  unfold normC
  have : restrictC y h μ (0 : Form1 N n) = 0 := by
    funext ν z; unfold restrictC; split_ifs <;> rfl
  rw [this, norm_zero]

open Classical in
/-- **`lem:jacobian-factor`** (core l. 10604), in the setting of `lem:unit-maps` (see the module documentation). -/
def JacobianFactorStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ (h : ℕ) (rM : ℝ), 28 ≤ 2 * h + 1 → 0 < rM →
  ∃ cum : ℝ, 0 < cum ∧
  ∀ (n : ℕ) [NeZero n], 8 * h + 8 ≤ n → ∀ (y : Site n) (μ : Fin 4) (V : Config N n) (X : Form1 N n) (α ξ : ℝ),
    IsGField G V →
    (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
      z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V μ' ν' z : GLN) : Mat) - 1) ≤ α) →
    (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → X ν z ∈ G.lieC ∧ ‖X ν z‖ ≤ ξ) →
    0 ≤ α → 0 ≤ ξ → α + ξ ≤ cum →
    let Vb := moveC V X
    let d := Module.finrank ℝ (VR hG)
    -- (i)
    (∃ u : Site n → GLN, (∀ z, u z ∈ G.carrier) ∧ u y = 1 ∧
      ‖Emap hG (L4q Vb y μ h) (u (zc y μ h))‖ ≤ 1 / 4) ∧
    (∀ g ∈ G.carrier, ‖Emap hG (L4q Vb y μ h) g‖ ≤ 1 / 4 →
      zJ hG Vb y μ h = -trL (logOne (Emap hG (L4q Vb y μ h) g))) ∧
    -- (ii)
    ‖zJ hG Vb y μ h‖ ≤ d / 3 ∧
    (∀ σ₀ : ℂ, (σ₀ * detL (res hG (Lq Vb y μ h)))⁻¹ =
      σ₀⁻¹ * ((2 * h + 1 : ℕ) : ℂ) ^ (3 * d) * Complex.exp (zJ hG Vb y μ h)) ∧
    -- (iii)
    AnalyticAt ℂ (fun X' => zJ hG (moveC V X') y μ h) X ∧
    -- (iv)
    (X = 0 → ∃ hqR : ∀ A ∈ G.lie, qc Vb y μ h A ∈ G.lie, (zJ hG Vb y μ h).im = 0 ∧
      0 < LinearMap.det (restrR hG (Lq Vb y μ h) (Lq_mem_lie hqR)) ∧
      ∀ σ₀ : ℝ, 0 < σ₀ → -Real.log (σ₀ * |LinearMap.det (restrR hG (Lq Vb y μ h) (Lq_mem_lie hqR))|) =
        3 * d * Real.log (2 * h + 1) - Real.log σ₀ + (zJ hG Vb y μ h).re) ∧
    -- (v)
    ∀ (w : Site n → GLN) (V' : Config N n) (X' : Form1 N n) (α' ξ' : ℝ), IsGField G V' →
      (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
        z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V' μ' ν' z : GLN) : Mat) - 1) ≤ α') →
      (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → X' ν z ∈ G.lieC ∧ ‖X' ν z‖ ≤ ξ') →
      0 ≤ α' → 0 ≤ ξ' → α' + ξ' ≤ cum →
      (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → (Vb.gauge w) ν z = moveC V' X' ν z) →
      (∀ z ∈ DeltaP y h, w z ∈ G.carrier) →
      zJ hG (moveC V' X') y μ h = zJ hG Vb y μ h

open Classical in
/-- **`lem:jacobian-factor`** (see the module documentation). -/
theorem jacobian_factor [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) : JacobianFactorStatement G hG := by
  intro h rM hh hrM
  obtain ⟨c₁, hc₁, hbond⟩ := um_bondHyp G hGc h hrM
  obtain ⟨cum₂, Cum, hcum₂, -, hUM⟩ := unitMaps G hGc h rM hh hrM
  obtain ⟨r, hr0, -, hlogG⟩ := log_mem_lie G hGc
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie :=
    fun W hW hWr => (hlogG W hW r hWr le_rfl).1
  refine ⟨min c₁ cum₂, lt_min hc₁ hcum₂, ?_⟩
  intro n _ hn y μ V X α ξ hV hP hX hα hξ hs Vb d
  have hn4 : 4 * h + 4 ≤ n := by omega
  obtain ⟨A, -, hu, hu0, -, H⟩ := hbond hn4 y μ V X α ξ hV hP hX hα hξ (hs.trans (min_le_left _ _))
  obtain ⟨-, hQ, -, -, -, -, -, -, hcov, hreal⟩ :=
    hUM n (by omega) y μ V X α ξ hV hP hX hα hξ (hs.trans (min_le_right _ _))
  set u₀ := axialU V y h with hu₀
  have hzcB : InBc y h μ (zc y μ h) := Or.inl (zc_Bm H.hn y μ)
  have hg₀ : u₀ (zc y μ h) ∈ G.carrier := hu _ hzcB
  have hE₀ : ‖Emap hG (L4q Vb y μ h) (u₀ (zc y μ h))‖ ≤ 1 / 4 :=
    (norm_Emap_bond hG H hGc hr0 hLog hrM).trans (by norm_num)
  have hqC : ∀ Z ∈ G.lieC, qc Vb y μ h Z ∈ G.lieC := fun Z hZ => qc_mem_lieC H hG hGc hr0 hLog hrM hZ
  refine ⟨⟨fun z => if InBc y h μ z then u₀ z else 1, fun z => ?_, ?_, ?_⟩,
    fun g hg hE => zJ_eq hG hconn hg hE, norm_zJ_le hG hconn hg₀ hE₀,
    fun σ₀ => det_formula hG hconn hg₀ hE₀ σ₀, ?_, ?_, ?_⟩
  · by_cases hz : InBc y h μ z
    · simp only [hz, ↓reduceIte]; exact hu z hz
    · simp only [hz, ↓reduceIte]; exact G.carrier.one_mem
  · by_cases hz : InBc y h μ y
    · simp only [hz, ↓reduceIte]; exact hu0
    · simp only [hz, ↓reduceIte]
  · simp only [hzcB, ↓reduceIte]; exact hE₀
  · -- (iii)
    have hQ0 := (hQ 0 (by rw [normC_zero]; exact hcum₂)).2.2.1
    exact zJ_analyticAt hG hGc hconn hr0 hLog hrM H hQ0
  · -- (iv)
    intro hX0
    have hVb : Vb = V := by show moveC V X = V; rw [hX0, RelativeAverage.moveC_zero]
    have hqR : ∀ A ∈ G.lie, qc Vb y μ h A ∈ G.lie := by
      rw [hVb]
      refine mem_of_small hcum₂ fun Z hZ hZs => ?_
      have hB := hreal (deltaB (bZero y μ h) Z) (by rw [normC_deltaB_bZero (by omega)]; exact hZs)
        (deltaB_lie _ hZ) hX0
      exact hB.1
    refine ⟨hqR, ?_⟩
    have h4 := zJ_real hG hconn hqC hqR hg₀ hE₀
    exact ⟨h4.1, h4.2.1, fun σ₀ hσ₀ => h4.2.2 σ₀ hσ₀⟩
  · -- (v)
    intro w V' X' α' ξ' hV' hP' hX' hα' hξ' hs' hgauge hwG
    have hwy : w y ∈ G.carrier := hwG y (show Blocks.dinf y y ≤ 3 * h + 1 by
      rw [Blocks.dinf]; simp [sub_self, Blocks.cd])
    have hwz : w (zc y μ h) ∈ G.carrier := hwG _ (inBc_deltaP hzcB)
    have hcovL : L4q (moveC V' X') y μ h * AdL (w (zc y μ h)) = AdL (w y) * L4q Vb y μ h := by
      refine clm_ext_small hcum₂ fun Z hZ => ?_
      have hc := (hcov w V' X' α' ξ' hV' hP' hX' hα' hξ' (hs'.trans (min_le_right _ _)) hgauge
        (deltaB (bZero y μ h) Z) (by rw [normC_deltaB_bZero (by omega)]; exact hZ)).1
      rw [AdF_deltaB] at hc
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, L4q, smul_apply, AdL_apply, qc]
      rw [hc, Ad_smul]
    exact zJ_conj hG hconn hqC hwz hwy hcovL hg₀ hE₀

end JacStmt
end CoreLean

end
