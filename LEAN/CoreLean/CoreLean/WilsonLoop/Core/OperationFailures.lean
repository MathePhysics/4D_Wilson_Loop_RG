module

public import CoreLean.WilsonLoop.Core.BoxHalfFailure
public import CoreLean.WilsonLoop.Core.BoxOuterFailure
public import CoreLean.WilsonLoop.Core.BoxSides
public import CoreLean.WilsonLoop.Core.BoxTestAction
public import CoreLean.WilsonLoop.Core.BoxTestExponents
public import CoreLean.WilsonLoop.Core.CascadeFailure
public import CoreLean.WilsonLoop.Core.ComponentAverages
public import CoreLean.WilsonLoop.Core.ComponentFactorStages
public import CoreLean.WilsonLoop.Core.OperationChain
public import CoreLean.WilsonLoop.Core.OperationFactorsSupport
public import CoreLean.WilsonLoop.Core.StageBallAction
public import CoreLean.WilsonLoop.Core.StageTestExponents

/-!
# The action outside the old region at a failed factor

The factors of the operation at a small and old component `X` are, in their order, `χ^{(0)}_X`, then for the stages `m < N` the factor `φ_m` and the tests `χ'_j`, `χ^{(j)}_cpl`, `χ'^{(j)}` of the stage `j = h + m`,
and `χ_{n,Λ}`, `χ'`, `χ_{h,1/2}`. If one of them fails, but for `χ^{(j)}_cpl`, and the ones before it do not vanish, every configuration of `𝒦_X` has a large action outside the old region (`prop:operation-failures` of the Core).

* `Label.IsSmallOld.StagesPassed`: the factors of the first stages do not vanish.
* `Label.IsSmallOld.FailsFirst`: a factor fails, and the factors before it do not vanish.
* `HasSupportMovedMinimiser.exists_le_action_of_failsFirst`: the lower bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup LatticeKappa LatticePath

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The factors before the stage `k` do not vanish** (Core, `prop:operation-failures`): `χ^{(0)}_X`, and `φ_m`, `χ'_{h+m}`, `χ'^{(h+m)}` for `m < k`, at the data `V` of the label. The factor `χ^{(h+m)}_cpl` of an outer
variable does not enter the bound. -/
structure StagesPassed (V : Data G C.toScales) (k : ℕ) : Prop where
  cascade : hX.cascadeFunction hL 𝔫 0 V ≠ 0
  stageFactor : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0
  deviation : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0
  coordinate : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0

/-- **A factor of the operation fails, and the factors before it do not vanish** (Core, `prop:operation-failures`), at the data `V` of the label. The number is the term `g_j⁻²𝐆_j` of the gauge fixing, which the bound contains
for a test of the stage `j`, where also the cutoff `χ_Ax` of the gauge fixing in `D_j` does not vanish, and `0` for the other factors. -/
inductive FailsFirst (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales) : ℝ → Prop
  | cascade : hX.cascadeFunction hL 𝔫 0 V < 1 → FailsFirst R s V 0
  | stageFactor (m : ℕ) (hm : P.oldOrder n + m < n) : hX.StagesPassed hL 𝔫 V m → hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) < 1 → FailsFirst R s V 0
  | stageTest (m : ℕ) (hm : P.oldOrder n + m < n) : hX.StagesPassed hL 𝔫 V m → hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 →
      𝔫.𝔱.axialCutoff _ (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)))
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)) ≠ 0 →
      (hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) < 1 ∨ hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) < 1) →
      FailsFirst R s V (1 / 𝔫.g (P.oldOrder n + m) ^ 2 * 𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)))
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)))
  | boxTest : hX.StagesPassed hL 𝔫 V P.depth → ℓ.boxTestFactorAt P X 𝔫 (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) < 1 → FailsFirst R s V 0
  | boxFluctuation : hX.StagesPassed hL 𝔫 V P.depth → ℓ.boxTestFactorAt P X 𝔫 (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) ≠ 0 →
      hX.boxFluctuationFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) < 1 → FailsFirst R s V 0

variable {hX hL 𝔫}

/-- Where the factors before the stage `k` do not vanish, the cascade functions `χ^{(m)}_X`, `m ≤ k`, do not vanish. -/
theorem StagesPassed.cascadeFunction_ne_zero {V : Data G C.toScales} {k : ℕ} (h : hX.StagesPassed hL 𝔫 V k) (hk : P.oldOrder n + k ≤ n) {m : ℕ} (hm : m ≤ k) :
    hX.cascadeFunction hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 := by
  rcases m with _ | m
  · exact h.cascade
  · have hm' : P.oldOrder n + m < n := by omega
    rw [Label.stageData_succ hm']
    exact left_ne_zero_of_mul (h.stageFactor m hm' (by omega))

end Label.IsSmallOld

variable [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The action outside the old region at a failed factor** (Core, `prop:operation-failures`): let a factor of the operation at a small and old component `X` fail, but for the factors `χ^{(j)}_cpl`, and let the ones before it
not vanish. Then for small couplings every `U ∈ 𝒦_X` has `(1/(2g_n²)) A(χ_{X∖Z}, U) + g_j⁻²𝐆_j ≥ 2c_⋆(log ĝ_n⁻²)^{2p₁−14r}`, `Z = Z_h ∩ X`, where the term `𝐆_j` of the gauge fixing is there for a test of the stage `j` only.
The data of the label are regular with `4L²δ̄_n`, and the tests of the cubes in `Ω_n` near `X` do not vanish: both hold where `I_n(X) = 1` and the density of the component is not zero. -/
theorem HasSupportMovedMinimiser.exists_le_action_of_failsFirst (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {cb δb Cb : ℝ} (hcb : 0 < cb) (hδb : 0 < δb) (hCb : 0 ≤ Cb)
    (hbond : K.BondComparison hr hG eMc cb δb Cb) {cs cc ϱ : ℝ} (hcs : 0 < cs) (hcc : 0 < cc) (hcoer : K.IsStageCoerciveConstant hr hG cs cc ϱ) (hϱ : ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ))
    {s : ℕ} {cB B : ℝ} (hB : IsPlaquetteBallConstants hG L s cB B) (hsM : s * L ≤ 27 * L ^ eMc)
    {cl Cα δl : ℝ} (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∀ (a : AdmissibleConstants) (M : ℕ), 0 ≤ a.p₀ → 0 ≤ a.p₁ → 0 ≤ a.q₁ → ∃ cStar > (0 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (κ : DensityConstants S.toCubeSystem G),
      (⟨κ.r, κ.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → κ.eMc = eMc → κ.eMc ≤ S.eM₂ → κ.historyTests.UsesMeanTransports →
      ∀ (g : ℕ → ℝ) (heM₁ : κ.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      (κ.stageNumbers g).HasSystemNumbers n → S.κs ≤ 1 / 4 → S.κs ≤ P.β / 4 → P.β ≤ 1 / 4 → P.aStar = aStar → P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ∀ (R : SignedPerm (Fin 4)) (V : Data G S.toScales),
      IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 V) (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) →
      (κ.stageNumbers g).cubeTest.testProduct n ℓ.ord_le (κ.stageNumbers g).κs ((κ.stageNumbers g).ε n)
        ((S.pi n ℓ.ord_le).unionSites X ∩ (S.r n ℓ.ord_le).unionSites (Cubes.enlargeIter 4 ((S.r n ℓ.ord_le).inner (ℓ.Ω n)))) (ℓ.stageData P.toOperationParams X κ.hr V P.depth n) ≠ 0 →
      ∀ U ∈ ℓ.componentConfigs X κ heM₁ (2 * P.aStar) V, ∀ Gj : ℝ, hX.FailsFirst hL (κ.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V Gj →
      2 * cStar * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤
        1 / (2 * g n ^ 2) * regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig + Gj := by
  obtain ⟨Cs, cs', hs, a₁, ha₁, Hch⟩ := K.exists_chainNumbers hr hG hQ Q.δ₂_pos hsum
  obtain ⟨a₂, c₀, ha₂, hc₀, Hbt⟩ := hS.exists_le_regionAction_of_boxFluctuationTest_eq_zero hL28 hK hMc hc hb hQ hsum hcb hδb hCb hbond
  obtain ⟨cz, C₂₄, hcz, hC₂₄, Hba⟩ := hS.exists_isBoxAt hL28 hK hMc hc hb
  have hB₃ := K.B₃_pos
  obtain ⟨a₃, ha₃, Hhalf⟩ := hS.exists_plaqDev_of_boxHalfFactor_lt_one hL28 hK hMc hc hb hQ
  have hcB := hB.2.1
  have hB0 := hB.2.2.1
  refine ⟨min (min (a₁ / 2) (cB / (2 * K.B₃))) (min a₂ a₃), by positivity, fun aStar haS haa a M hp₀ hp₁ hq₁ ↦ ⟨1, one_pos, ?_⟩⟩
  obtain ⟨haa, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨haa, haB⟩ := le_min_iff.1 haa
  obtain ⟨haa₂, haa₃⟩ := le_min_iff.1 haa₂
  rw [le_div_iff₀ (by positivity)] at haB
  have hL1 : 1 < L := by omega
  obtain ⟨hacs, hsm₀, δ, hsm, Hnear⟩ := Hch (2 * aStar) (by positivity) (by linarith only [haa])
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hB₃ε : 0 ≤ K.B₃ * (2 * aStar) := mul_nonneg K.B₃_nonneg hsm.ε_nonneg
  obtain ⟨γ₁, hγ₁, G₁⟩ := K.exists_isRegularData_stageData hr hG eMc hL28 a M hp₀ hp₁ hq₁
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ hL1 M 4 (c := Q.δ₂ / 8) (by have := Q.δ₂_pos; positivity) (lt_min haS hcc)
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_chainError_le hp₀ hp₁ hq₁ hL1 M (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) Q.Cc_nonneg) hCs hB₃ε hsm.δ_nonneg Q.δ₂_pos one_pos (2 * a.p₁ - 14 * a.r)
  obtain ⟨γ₄, hγ₄, G₄⟩ := a.exists_rpow_le_of_stageTest hp₁ hL1 hcs (T := 2 * 1) (by norm_num)
  obtain ⟨γ₅, hγ₅, G₅⟩ := a.exists_mul_ε_le 1 hcc
  obtain ⟨γ₆, hγ₆, G₆⟩ := (Filter.Eventually.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) (a.eventually_forall_ref (((tendsto_couplingThreshold a.A₁ a.p₁).eventually (ge_mem_nhds one_pos)).and (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos))))).exists
  obtain ⟨γ₇, hγ₇, G₇⟩ := Hbt aStar haS haa₂ a M hp₀ hp₁ hq₁
  obtain ⟨γ₈, hγ₈, G₈⟩ := a.exists_rpow_le_of_boxTest hL1 M hc₀ (T := 2 * 1) (by norm_num)
  obtain ⟨γ₉, hγ₉, G₉⟩ := a.exists_mul_pow_le_cascadeThreshold hp₀ (D := 10 * Q.Cc * (2 * (Cs * (K.B₃ * (2 * aStar)))) / K.B₃) (by have := Q.Cc_nonneg; positivity)
  obtain ⟨γ₀, hγ₀, G₀⟩ := a.exists_isBoxSmall_and_mul_le L M hcz (5 * C₂₄ * (M : ℝ) ^ 7) hcz
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL1)
  obtain ⟨γb, hγb, Gb⟩ := a.exists_ballThreshold (L := L) hp₀ (by omega) (θ := 1 / 4) (D := K.B₃ * (4 * (L : ℝ) ^ 2)) (T := 2 * 1) (by norm_num) (by positivity) hB0 (by norm_num)
  obtain ⟨γh, hγh, Gh⟩ := Hhalf aStar haS haa₃ a M hp₀
  obtain ⟨CΛ, hCΛ⟩ : ∃ x : ℝ, x = 15 * Real.sqrt N * (100 * M + 2) ^ 2 := ⟨_, rfl⟩
  have hCΛ0 : 0 < CΛ := by
    have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    rw [hCΛ]
    positivity
  obtain ⟨γf, hγf, Gf⟩ := a.exists_outerTestNumbers hp₀ hp₁ hq₁ hL1 M (Cα := Cα) (CA := 81 * (2 ^ 27 * N) ^ 2) (T := 2 * 1) hlp.2.1.le hlp.2.2.1 hB₃ hCΛ0 (by positivity)
    (lt_min (lt_min hlp.1 K.a₁v_pos) (half_pos (regAvgSmallConst_pos G hr.pos K.L_pos))) (by norm_num)
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ (min γ₆ (min γ₇ (min γ₈ (min γ₉ (min γ₀ (min γb (min γh γf))))))))))), by simp only [gt_iff_lt, lt_min_iff]; exact ⟨hγ₁, hγ₂, hγ₃, hγ₄, hγ₅, hγ₆, hγ₇, hγ₈, hγ₉, hγ₀, hγb, hγh, hγf⟩, ?_⟩
  intro S ĝ hadm hSM hγ hL hSL κ hκK heMc hM₂ h𝔱 g heM₁ n ℓ P X hX hnum hκ hκβ hβ hPa hdep hδ' R V hreg₀ htp U hU Gj hF
  subst hSL hSM hPa
  cases hκK
  subst heMc
  simp only [le_min_iff] at hγ
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₀, gb, gh, gf⟩ := hγ
  have hS := (κ.minimiserSetting_of_sigma_eq hK rfl hM₂ g).1
  have hhn := hX.oldOrder_lt
  have hn := ℓ.ord_le
  have hdn : P.oldOrder n + P.depth = n := by have := hX.isActive.one_le_oldOrder; simp only [OperationParams.oldOrder] at this ⊢; omega
  have hreg := G₁ S ĝ hadm rfl rfl g₁ hL _ hS n ℓ P X hX hnum hdep (hδ' n le_rfl) V
  obtain ⟨Y, hY1, hYm, -, -, y₃, -, y₅, -, -, hexp, -⟩ := G₂ hadm rfl rfl g₂ P n hn hhn hdep (hδ' n le_rfl)
  obtain ⟨hYa, hYc⟩ := le_min_iff.1 hYm
  have hg0 := hadm.ref_pos hn
  obtain ⟨ε₁, hε₁⟩ : ∃ x, x = 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n := ⟨_, rfl⟩
  rw [← hε₁] at hreg₀ hreg y₅
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁]
    exact mul_nonneg (by positivity) (a.cascadeThreshold_pos S.L_pos hg0 (G₆ hadm g₆ n hn).2.2).le
  have hεε : ε₁ ≤ 2 * P.aStar := by
    have h1 : Y ≤ Y ^ 4 := le_self_pow₀ hY1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hg0.le
    linarith only [y₅, h2, hYa, haS]
  have hnear : ∀ k, P.oldOrder n + k ≤ n → (∀ l ≤ k, IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) l) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l)) ε₁) → _ :=
    fun k _ hr' l (hl : P.oldOrder n + l < n) (hlk : l < k) ↦ Hnear hS h𝔱 hX hL hl ((hr' l hlk.le).mono hεε) (Label.stageData_succ (hr := κ.hr) hl ▸ (hr' (l + 1) hlk).mono hεε) (Pl := (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams)
      (filter_subset _ _) (fun p hp ↦ (mem_filter.1 hp).2) 1 1
  -- the bound of the plaquettes of `U` outside the old region
  have hα : κ.minimiser.B₃ * ε₁ + 10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (S.M * S.R n / 4))) * (2 * (Cs * (κ.minimiser.B₃ * (2 * P.aStar))))) ≤ 2 * κ.minimiser.B₃ * ε₁ := by
    have e₀ : Real.exp (-(Q.δ₂ / 2 * (S.M * S.R n / 4 : ℝ))) ≤ ĝ n ^ 3 := by
      rw [show Q.δ₂ / 2 * (S.M * S.R n / 4 : ℝ) = Q.δ₂ / 8 * (S.M * S.R n) by ring]
      exact hexp
    have e₁ : a.cascadeThreshold S.L ĝ n ≤ ε₁ := by
      rw [hε₁]
      refine le_mul_of_one_le_left (a.cascadeThreshold_pos S.L_pos hg0 (G₆ hadm g₆ n hn).2.2).le ?_
      have : (1 : ℝ) ≤ S.L ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
      linarith only [this]
    have e₂ := (G₉ hadm g₉ n hn).trans e₁
    rw [div_mul_eq_mul_div, div_le_iff₀ hB₃] at e₂
    have e₃ := mul_le_mul_of_nonneg_left e₀ (by have := Q.Cc_nonneg; have := hsm₀.δ_nonneg; positivity : 0 ≤ 10 * Q.Cc * (2 * (Cs * (κ.minimiser.B₃ * (2 * P.aStar)))))
    linarith only [e₂, e₃]
  -- a large plaquette of a stage
  have hball : ∀ k, P.oldOrder n + k ≤ n → (∀ l < k, hX.cascadeFunction hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l) ≠ 0) → ∀ p ∈ plaquettesIn (ℓ.componentInterior X), ∀ l, P.oldOrder n ≤ l → l ≤ n →
      p.1 ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) k).Ω l → (∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 0, S.M * S.R (P.oldOrder n + 1) * S.L ^ (P.oldOrder n + 1) ≤ 2 * dinf p.1 y) →
      1 / 4 * S.ε l ≤ (S.spacing l / S.spacing 0) ^ 2 * plaqDev ((hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k)).extend 1) p →
      2 * 1 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤
        1 / (2 * g n ^ 2) * regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig + 0 := fun k hk hc p hp l hl hln hpl hfar hdev ↦ by
    have hreg' := hreg k hk hc hreg₀
    obtain ⟨τ, hτ0, hτ, hτ₁, hτ₂, hfin⟩ := Gb hadm rfl gb n hn
    have hE : κ.minimiser.B₃ * (4 * (S.L : ℝ) ^ 2) * a.cascadeThreshold S.L ĝ n = κ.minimiser.B₃ * ε₁ := by rw [hε₁]; ring
    rw [hE] at hτ₁ hτ₂ hfin
    have hε₁pos : 0 < ε₁ := by
      have := S.L_pos
      rw [hε₁]
      exact mul_pos (by positivity) (a.cascadeThreshold_pos S.L_pos hg0 (G₆ hadm g₆ n hn).2.2)
    have hUk : hX.stageMinimiser hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k) ∈ regularFields (hX.stageLocalSeq hL (κ.stageNumbers g) k) (ℓ.componentSupport X) κ.hG (κ.minimiser.B₃ * ε₁) := by
      have H := hS.minimiserHyp_stageLocalSeq hX hL k
      rw [hX.stageMinimiser_eq hL _ H.toMinimiserUniquenessHyp]
      exact (H.axialMinimiser_mem_constraintSet _ hε₁0 ((hεε.trans hsm.ε_le).trans hS.a₁v_eq.ge) (hreg' k le_rfl)).1
    have key := hX.ball_le_regionAction hL (κ.stageNumbers g) hB (by unfold OperationParams.oldOrder at hk; omega) hsM (mul_pos hB₃ hε₁pos) ((mul_le_mul_of_nonneg_left hεε hB₃.le).trans (by linarith only [haB])) hUk hln hp hpl hfar
      ((hτ l hln (by rw [← hdep]; omega)).trans hdev) hτ₁ hτ₂
    have hη := G₃ hadm rfl rfl g₃ P n hn hhn hdep (hδ' n le_rfl) k (by omega)
    rw [one_mul] at hη
    have hchain := hX.action_le_component hL hS h𝔱 hQ hs hacs hsm₀ hsm hU k hk (fun l hl ↦ (hreg' l hl).mono hεε) (hnear k hk hreg')
    rw [SupportField.action_eq_regionAction _ 1, ← filter_union_filter_not_eq (fun p ↦ p.1 ∈ ℓ.nearSites X P.toOperationParams) (plaquettesIn (ℓ.componentSupport X)), regionAction_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq] at hchain
    rw [show g n = S.coupling n from hnum.g_eq n le_rfl, add_zero]
    refine hfin _ _ (key.trans ?_) hη
    linarith only [hchain]
  -- a failed function of the cascade
  have hcasc : ∀ k, P.oldOrder n + k ≤ n → (∀ l < k, hX.cascadeFunction hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l) ≠ 0) → hX.cascadeFunction hL (κ.stageNumbers g) k (ℓ.stageData P.toOperationParams X κ.hr V k) < 1 →
      2 * 1 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤
        1 / (2 * g n ^ 2) * regionAction (fun _ ↦ 1) (plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (S.pi n ℓ.ord_le).unionSites X)) U.toConfig + 0 := fun k hk hc h ↦ by
    obtain ⟨p, hp, l, hl, hlk, hpl, hfar, hdev⟩ := hX.exists_plaqDev_of_cascadeFunction_lt_one hL (hnum.κs_eq ▸ S.κs_pos) hβ ((hreg k hk hc hreg₀ k le_rfl).mono ((hεε.trans hsm.ε_le).trans hS.a₁v_eq.ge)) hk (ε := S.ε) hnum.ε_eq (fun i hi ↦ (S.ε_pos i (hi.trans hn)).le) h
    exact hball k hk hc p hp l hl (hlk.trans hk) hpl hfar (by have := S.ε_pos l ((hlk.trans hk).trans hn); exact le_trans (by linarith only [this]) hdev)
  cases hF with
  | cascade h => exact hcasc 0 (by omega) (fun l hl ↦ absurd hl (Nat.not_lt_zero l)) h
  | stageFactor m hm hpass h =>
    have hc : ∀ l < m + 1, hX.cascadeFunction hL (κ.stageNumbers g) l (ℓ.stageData P.toOperationParams X κ.hr V l) ≠ 0 := fun l hl ↦ hpass.cascadeFunction_ne_zero hm.le (by omega)
    refine hcasc (m + 1) hm hc ?_
    have h1 := (hreg (m + 1) hm hc hreg₀ (m + 1) le_rfl).mono hεε
    rw [Label.stageData_succ hm] at h1 ⊢
    exact lt_of_eq_of_lt ((mul_one _).symm.trans (congrArg (hX.cascadeFunction hL (κ.stageNumbers g) (m + 1) (ℓ.stageNext P.toOperationParams X κ.hr (P.oldOrder n + m) hm (ℓ.stageData P.toOperationParams X κ.hr V m)) * ·) (ite_eq_left h1).symm)) h
  | stageTest m hm hpass hfac hcut h =>
    have hjn := hm.le
    have hreg' := hreg (m + 1) hm (fun l hl ↦ hpass.cascadeFunction_ne_zero hjn (by omega)) hreg₀
    have hεj := hnum.ε_eq _ hjn
    have hεj0 := S.ε_pos (P.oldOrder n + m) (hjn.trans hn)
    have hδ1 : P.δ' (P.oldOrder n + m) ≤ 1 := hδ' _ hjn ▸ (G₆ hadm g₆ _ (hjn.trans hn)).1
    have hηc : S.ε (P.oldOrder n + m) ≤ cc := by have := G₅ hadm g₅ _ (hjn.trans hn); rwa [one_mul] at this
    have hεc : ((S.L : ℝ) ^ 3) ^ (n - (P.oldOrder n + m)) * ε₁ ≤ cc := by
      have h1 : ((S.L : ℝ) ^ 3) ^ (n - (P.oldOrder n + m)) ≤ Y ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ (by exact_mod_cast S.L_pos) (by omega)).trans y₃) 3
      refine (mul_le_mul h1 y₅ hε₁0 (by positivity)).trans (le_of_eq_of_le ?_ hYc)
      ring
    rw [hεj, ENNReal.toReal_ofReal hεj0.le] at hcut
    have ht := fun z hz ↦ (κ.stageNumbers g).𝔱.norm_transport_sub_one_le_of_axialCutoff_ne_zero hεj0.le hcut (z := z) (CubeGrid.mem_pointsIn.2 hz)
    have hDU := (hX.isUnion_stageDomain hm).of_dvd (S.cells_side_dvd_pi (hm.trans_le hn))
    have hcoord : hX.stageDeviationTest hL (κ.stageNumbers g) m hm (ℓ.stageData P.toOperationParams X κ.hr V m) < 1 ∨ hX.stageCoordinateTest hL (κ.stageNumbers g) m hm (ℓ.stageData P.toOperationParams X κ.hr V m) = 0 :=
      h.imp_right fun h ↦ by
        rw [Label.IsSmallOld.stageCoordinateTest] at h ⊢
        split_ifs at h with h'
        · exact absurd h (lt_irrefl _)
        · exact ite_eq_right h'
    have key := hX.le_regionAction_add_of_failed hL hS h𝔱 hQ hs hacs hsm₀ hsm hcoer hcs.le hϱ hεj0.le hηc hε₁0 hεε hU hm hεc hreg' (hnear (m + 1) hm hreg') (fun z hz ↦ ht z ((hDU.centre_mem_iff_centre_parent_mem (S.toScales.cells_side_dvd_cells (hm.trans_le hn).le (hm.trans_le hn) (Nat.le_succ _)) z).1 hz)) (S.κs_pos.trans_eq hnum.κs_eq.symm) hδ1 hcoord
    rw [hδ' _ hjn] at key
    have hη := G₃ hadm rfl rfl g₃ P n hn hhn hdep (hδ' n le_rfl) (m + 1) (by omega)
    rw [one_mul] at hη
    have hfin := G₄ hadm rfl g₄ n hn _ hm (by rw [← hdep]; omega) _ _ _ ((κ.stageNumbers g).𝔱.gaugeFixingFunction_nonneg _ _ _ _) key hη
    rwa [hnum.g_eq _ hjn, show g n = S.coupling n from hnum.g_eq n le_rfl]
  | boxTest hpass h =>
    have hreg' := hreg P.depth hdn.le (fun l hl ↦ hpass.cascadeFunction_ne_zero hdn.le hl.le) hreg₀
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := Gf hadm rfl rfl gf P n hn hhn hdep (hδ' n le_rfl) ε₁ hε₁
    obtain ⟨f₂, f₆⟩ := le_min_iff.1 (f₂.trans (min_le_left _ _))
    have hεn := hnum.ε_eq n le_rfl
    have hεn0 := S.ε_pos n hn
    have hV := hX.plaqSmallOn_sdiff_treatedBox hL hS (G₀ hadm rfl rfl g₀ n hn).1.seven_le_R (S.κs_pos.trans_eq hnum.κs_eq.symm) (hnum.κs_eq.trans_le hκ) hεn0 hεn f₁ (hreg' P.depth le_rfl) htp
    have hdR : (S.M * S.R n / 2 : ℝ) + 22 * (S.L : ℝ) ^ κ.eMc ≤ S.M * S.R n := by
      have h1 : S.L ^ 2 * S.L ^ κ.eMc ≤ S.M * S.R n := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right S.L_pos (by have := S.eM₂_add_two_le; omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
      have h2 := Nat.mul_le_mul_right (S.L ^ κ.eMc) (Nat.pow_le_pow_left hL 2)
      have h3 : (28 ^ 2 * S.L ^ κ.eMc : ℝ) ≤ S.M * S.R n := by exact_mod_cast h2.trans h1
      have h4 : (0 : ℝ) ≤ (S.L : ℝ) ^ κ.eMc := by positivity
      linarith only [h3, h4]
    obtain ⟨p, hp, hdev⟩ := hX.exists_plaqDev_of_boxTestFactorAt_lt_one hL hlp hS h𝔱 (S.κs_pos.trans_eq hnum.κs_eq.symm) hCΛ hεn0 hεn hε₁0 f₂ f₆ (by positivity) hdR f₃ hV h
    have key := hX.le_regionAction_of_boxTestFactorAt_lt_one hL (g := g) (by positivity) hU (fun q hq ↦ (hX.plaqDev_le_of_mem_componentConfigs_of_mem_Ω hL hS h𝔱 hQ hs hacs hsm₀ hε₁0 hεε hreg₀ hU fun x hx ↦ ⟨Label.componentInterior_subset_wilsonInnerSites (hq x hx).1, (hq x hx).2⟩).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)))
      (f₄.trans (min_le_right _ _)) hp hdev.le
    rw [show g n = S.coupling n from hnum.g_eq n le_rfl, add_zero]
    exact f₅ _ key
  | boxFluctuation hpass h₁ h =>
    have hreg' := hreg P.depth hdn.le (fun l hl ↦ hpass.cascadeFunction_ne_zero hdn.le hl.le) hreg₀
    have hbox : ℓ.IsBoxTested P X (κ.stageNumbers g) (ℓ.stageData P.toOperationParams X κ.hr V P.depth n) := ⟨h₁, htp⟩
    -- the background of the box is defined
    have hdef : ℓ.IsBoxDefinedAt P X (κ.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (ℓ.stageData P.toOperationParams X κ.hr V P.depth n) := by
      obtain ⟨tr, htr⟩ := hS.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
      obtain ⟨hsmall, hϑ⟩ := G₀ hadm rfl rfl g₀ n hn
      have hden : ℓ.DenominatorHyp κ.minimiser κ.hr κ.hG κ.eMc a (ĝ S.k) S ĝ (κ.stageNumbers g) P X (ℓ.stageData P.toOperationParams X κ.hr V P.depth n) :=
        { hbox with isAdmissible := hadm, ref_le := le_rfl, κs_le := hκ, minimiserSetting := hS, κs_eq := hnum.κs_eq, g_eq := hnum.g_eq n le_rfl, ε_eq := hnum.ε_eq n le_rfl, isSmallOld := hX }
      obtain ⟨Ve, -, hz⟩ := Hba hden hL htr.symm hsmall hϑ
      specialize hz R
      have hbg := hz.boxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion (LatticeSymm.ofSignedPerm R)
      exact ⟨hbg, CubeTestParams.boxBackground_eq_of_mem_extensions hbg hz.outer_mem ▸ hz.isBoxPairCentreAt.isFreeDefined⟩
    rcases hX.boxFluctuationTest_eq_zero_or_eq_one hL R (ℓ.boxReferenceData P X (κ.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (ℓ.stageData P.toOperationParams X κ.hr V P.depth n)) (ℓ.stageData P.toOperationParams X κ.hr V P.depth) with h0 | h1
    · have hplaq : ∀ p : Site S.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * S.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) →
          (plaqDev U p : ℝ) ≤ 2 * κ.minimiser.B₃ * ε₁ * (S.spacing 0 / S.spacing (P.oldOrder n)) ^ 2 := fun p hp ↦ by
        refine (hX.plaqDev_le_of_mem_componentConfigs hL hS h𝔱 hQ hs hacs hsm₀ hε₁0 hεε hreg₀ hU hp).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
      have hη0 : 0 ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) * ĝ n ^ 2 := by
        refine mul_nonneg (Real.rpow_nonneg ?_ _) (sq_nonneg _)
        rw [Real.log_zpow]
        have := Real.log_nonpos hg0.le (G₆ hadm g₆ n hn).2.2.le
        push_cast
        linarith only [this]
      have hη := G₃ hadm rfl rfl g₃ P n hn hhn hdep (hδ' n le_rfl) P.depth le_rfl
      rw [one_mul] at hη
      have hchain := hX.action_le_component hL hS h𝔱 hQ hs hacs hsm₀ hsm hU P.depth hdn.le (fun l hl ↦ (hreg' l hl).mono hεε) (hnear P.depth hdn.le hreg')
      have key := G₇ S ĝ hadm rfl g₇ hL _ hS h𝔱 n ℓ P X hX hnum hκ rfl hdep hδ' R (100 * (S.L * S.M * S.R (P.oldOrder n + 1))) (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos S.L_pos (pow_pos S.L_pos _)) (pow_pos S.L_pos _))) le_rfl
        (fun i hi hhi hin ↦ hX.sidesLE_boxQ R hi hhi hin) _ (hε₁ ▸ hreg' P.depth le_rfl) hbox hdef h0 U (hε₁ ▸ hplaq) (fun i hi hi1 b hb hb₁ hb₂ ↦ hX.fieldAverage_eq_stageData_of_mem_boxNbhd hL hS hU hdn.le hi1 hb hb₁ hb₂) _ hη0 (hchain.trans (by linarith only [hη]))
      rw [hδ' n le_rfl] at key
      have hfin := G₈ hadm rfl rfl g₈ P n hn hhn hdep _ _ key le_rfl
      rwa [show g n = S.coupling n from hnum.g_eq n le_rfl, add_zero]
    · -- the test `χ_{h,1/2}`
      have hhalf : ℓ.boxHalfFactor P X (κ.stageNumbers g) R (ℓ.boxReferenceData P X (κ.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (ℓ.stageData P.toOperationParams X κ.hr V P.depth n)) (ℓ.stageData P.toOperationParams X κ.hr V P.depth) < 1 := by
        rw [Label.IsSmallOld.boxFluctuationFactor] at h
        split_ifs at h with h'
        · exact lt_of_eq_of_lt ((one_mul _).symm.trans (congrArg (· * _) h1.symm)) h
        · exact absurd hdef h'
      obtain ⟨p, hp, hdev⟩ := Gh S ĝ hadm rfl gh hL _ hS h𝔱 n ℓ P X hX hnum hκ rfl hdep (hδ' n le_rfl) R _ (hε₁ ▸ hreg' P.depth le_rfl) hbox hdef h1 hhalf
      have hp₁ := (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _)
      have hin : ℓ.boxHalfRegion P X ⊆ ℓ.componentInterior X := Label.boxHalfRegion_subset.trans ((Label.oldNbhd_mono (by norm_num : 2 ≤ 3)).trans hX.oldNbhd_oldOrder_three_subset_componentInterior)
      exact hball P.depth hdn.le (fun l hl ↦ hpass.cascadeFunction_ne_zero hdn.le hl.le) p (plaquettesIn_mono hin hp) (P.oldOrder n) le_rfl hhn.le
        (hX.mem_stageLocalSeq_Ω_of_mem_wilsonInnerSites hL _ hhn.le (Label.componentInterior_subset_wilsonInnerSites (hin hp₁)) (hX.boxHalfRegion_subset_Ω hp₁)) (mem_filter.1 hp₁).2 hdev

end CoreLean.WilsonLoop
