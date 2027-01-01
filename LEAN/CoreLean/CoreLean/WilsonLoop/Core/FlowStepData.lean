module

public import CoreLean.WilsonLoop.Core.FlowStepForms
public import CoreLean.WilsonLoop.Core.MinimiserDataGauge
public import CoreLean.WilsonLoop.Core.FlowStepCurve

/-!
# The curve of data of a step

The transformed data `𝖣_{s+σ}^{ῡ_σ}`, `υ_σ = e^{-iσn}`, along which a step of the flow is derived, are
near those of the centre and holomorphic in `σ` (Core, `lem:collar-flow`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.HasCollar.bc_mem`: the point of the block of a site of `Y'` is in `Y'`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_isMoveOn_dataAt_gauge`.
* `CoreLean.WilsonLoop.LocalisedSetting.differentiableAt_dataAt_gauge`.

## References

* Core `lem:collar-flow`, `lem:average-domain`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks SmallFieldBlocks RetainedVariational WalkLocal

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The point of the block of a site of a support is in the support** (Core, `def:support`): the blocks
in `Ω₁` lie in the support, and off `Ω₁` the block is the site. -/
theorem DomainSeq.HasCollar.bc_mem [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.HasCollar W) {x : Site S.size} (hx : x ∈ W) : bc D.toDomSeq x ∈ W := by
  rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | h1
  · have h : bc D.toDomSeq x = x := by
      refine bc_eq_self_of_inLat (S := D.toDomSeq) (y := x) ?_
      rw [h0]
      intro i
      obtain ⟨r, hr⟩ := ZMod.intCast_surjective (x i)
      exact ⟨r, by rw [pow_zero, Nat.cast_one, one_mul, hr]⟩
    rwa [h]
  · refine hW.Ω_one_subset (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff _ 1).2 ?_))
    rw [SmallFieldBlocks.sc_bc (S := D.toDomSeq) x]
    exact h1

/-- The minimiser at transformed data reads the transformation at the points of the blocks in the
support. -/
theorem DomainSeq.minimiserAt_gauge_congr [NeZero N] [NeZero R'] {D' : DomainSeq S e' he' R'}
    {hG : G.LieInput} {Y' : Finset (Site S.size)} (hY : D'.HasCollar Y') {Z : MinimiserCentre G S}
    {V : ComplexData N S} {υ υ' : Site S.size → (Mat)ˣ} (h : ∀ x ∈ Y', υ x = υ' x) :
    D'.minimiserAt hG Y' Z (V.gauge (D'.cellGauge υ)) =
      D'.minimiserAt hG Y' Z (V.gauge (D'.cellGauge υ')) := by
  refine DomainSeq.minimiserAt_congr fun i hi b _ hbY ↦ ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  rw [ComplexData.gauge_apply_of_le _ _ hi, ComplexData.gauge_apply_of_le _ _ hi]
  exact congrArg₂ (fun u v : (Mat)ˣ ↦ u * V i b.1 b.2 * v⁻¹) (h _ (hY.bc_mem h₁)) (h _ (hY.bc_mem h₂))

namespace LocalisedSetting

variable [NeZero N]

/-- **The transformed data of a step are near those of the centre** (Core, `lem:collar-flow`).  There are
`c > 0` and `K` which depend on `G`, `r_G` and `L` only, such that for a base with a constant `τ₀ ≤ q` and
sources with a constant `m`, for `|z| m ≤ q ≤ c` and a function `n` with values in `𝔤^c` and `|σ| ‖n‖ ≤ q`
on `Y'`, the averages of `e^{iza₀𝒜}W₀` are defined, and the data `𝖣_z^{ῡ}`, `υ = e^{-iσn}`, are within
`Kq` of those of the centre. -/
theorem exists_isMoveOn_dataAt_gauge [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {U : SupportField G 𝔖.X}
        {Z : MinimiserCentre G S} {t τ₀ δ m q : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ q → q ≤ c → ∀ {I : FlowArgument N S},
        IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config → τ₀ ≤ q →
        𝔖.IsFlowSource δ m U I.move I.exponent → ∀ {z : ℂ}, ‖z‖ * m ≤ q →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) (z • I.move) I.config) b) ∧
        ∀ {n : Site S.size → Mat} {σ : ℂ}, (∀ x ∈ 𝔖.Y, n x ∈ G.lieC ∧ ‖σ‖ * ‖n x‖ ≤ q) →
        ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) (K * q)
          ((I.dataAt z).gauge (𝔖.D'.cellGauge fun x ↦ expU (σ • (-Complex.I) • n x)) i) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨min c (1 / (64 * K)), 6 * K, by positivity, by linarith only [hK], ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν hRM hcol U Z t τ₀ δ m q hU ht htc hZ hq₀ hqc I hbase hτ₀ hsrc
    z hz
  rw [le_min_iff] at htc hqc
  have hKq : K * q ≤ 1 / 64 := by
    have h := hqc.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  obtain ⟨hdef, hmove⟩ := H hS hmT 𝔖 hRM hcol hU ht htc.1 hZ hq₀ hqc.1 hbase hτ₀ hsrc hz
  refine ⟨hdef, fun {n σ} hn i hi ↦ ?_⟩
  have hqK : q ≤ K * q := le_mul_of_one_le_left hq₀ hK
  classical
  -- the transformation, continued by `1`
  obtain ⟨υ, hυ⟩ : ∃ υ : Site S.size → (Mat)ˣ,
    υ = fun x ↦ if x ∈ 𝔖.Y then expU (σ • (-Complex.I) • n x) else 1 := ⟨_, rfl⟩
  have hυl (x : Site S.size) : ∃ l ∈ G.lieC, ‖l‖ ≤ K * q ∧ 𝔖.D'.cellGauge υ x = expU (Complex.I • l) := by
    change ∃ l ∈ G.lieC, ‖l‖ ≤ K * q ∧ υ (bc 𝔖.D'.toDomSeq x) = expU (Complex.I • l)
    rw [hυ]
    by_cases hx : bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y
    · refine ⟨(-σ) • n (bc 𝔖.D'.toDomSeq x), (G.lieCSubmodule hG).smul_mem _ (hn _ hx).1, ?_, ?_⟩
      · rw [norm_smul, norm_neg]; exact (hn _ hx).2.trans hqK
      · simp only [ite_eq_left hx]
        congr 1
        rw [smul_smul, smul_smul]
        congr 1
        ring
    · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; positivity, ?_⟩
      simp only [ite_eq_right hx, smul_zero, expU_zero]
  have key := GaugeGroup.IsMoveOn.gauge_data (h₀ := fun _ : Site S.size ↦ (1 : G.carrier)) hG hi hKq
    (hmove i hi) hυl
  have h₁ : Z.data.gauge (fun _ : Site S.size ↦ (1 : G.carrier)) = Z.data := Data.gauge_one Z.data
  rw [h₁] at key
  have h₂ : 6 * (K * q) = 6 * K * q := by ring
  rw [h₂] at key
  intro b hb
  obtain ⟨B, hB, hBn, hBe⟩ := key b hb
  refine ⟨B, hB, hBn, Eq.trans ?_ hBe⟩
  obtain ⟨h₃, h₄⟩ := Scales.mem_bondsWithin.1 (Finset.mem_inter.1 hb).2
  rw [ComplexData.gauge_apply_of_le _ _ hi, ComplexData.gauge_apply_of_le _ _ hi]
  have h₅ (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      expU (σ • (-Complex.I) • n (bc 𝔖.D'.toDomSeq x)) =
        𝔖.D'.cellGauge υ x * ((1 : G.carrier) : (Mat)ˣ) := by
    change _ = υ (bc 𝔖.D'.toDomSeq x) * ((1 : G.carrier) : (Mat)ˣ)
    rw [hυ]
    simp only [ite_eq_left (hcol.bc_mem hx), OneMemClass.coe_one, mul_one]
  exact congrArg₂ (fun u v : (Mat)ˣ ↦ u * I.dataAt z i b.1 b.2 * v⁻¹) (h₅ _ h₃) (h₅ _ h₄)

omit [NeZero N] in
/-- **The transformed data of a step are holomorphic** (Core, `lem:average-domain`(ii)) in the parameter
`σ`, where the average of `e^{i(s+σ)a₀𝒜}W₀` is defined. -/
theorem differentiableAt_dataAt_gauge (𝔖 : LocalisedSetting he R he' R') {I : FlowArgument N S}
    {s σ : ℂ} {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hdef : S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) ((s + σ) • I.move) I.config) b)
    (n : Site S.size → Mat) :
    DifferentiableAt ℂ (fun σ : ℂ ↦ (((I.dataAt (s + σ)).gauge
      (𝔖.D'.cellGauge fun x ↦ expU (σ • (-Complex.I) • n x))) i b.1 b.2 : Mat)) σ := by
  have hexp (X : Mat) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f σ) :
      AnalyticAt ℂ (fun σ : ℂ ↦ (expU (f σ • X) : Mat)) σ := by
    have h := analyticAt_expU (N := N) (f := fun σ : ℂ ↦ f σ • X) (e := σ)
      (hf.smul analyticAt_const) 1
    simpa only [one_smul] using h
  have hid : AnalyticAt ℂ (fun σ : ℂ ↦ s + σ) σ := analyticAt_const.add analyticAt_id
  have hav : AnalyticAt ℂ (fun σ : ℂ ↦
      (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) ((s + σ) • I.move) I.config) b.1 b.2 : Mat)) σ := by
    refine Scales.IsAverageDefined.analyticAt
      (U := fun σ : ℂ ↦ expMul (S.spacing 0 : ℂ) ((s + σ) • I.move) I.config) hdef fun c _ ↦ ?_
    have h : (fun σ : ℂ ↦ (expMul (S.spacing 0 : ℂ) ((s + σ) • I.move) I.config c.1 c.2 : Mat)) =
        fun σ : ℂ ↦ (expU ((s + σ) • ((Complex.I * (S.spacing 0 : ℂ)) • I.move c.1 c.2)) : Mat) *
          (I.config c.1 c.2 : Mat) := by
      funext σ
      rw [expMul, Units.val_mul, Pi.smul_apply, Pi.smul_apply, smul_comm]
    rw [h]
    exact (hexp _ _ hid).mul analyticAt_const
  have hinv (x : Site S.size) : AnalyticAt ℂ (fun σ : ℂ ↦
      (((expU (σ • (-Complex.I) • n x))⁻¹ : (Mat)ˣ) : Mat)) σ := by
    have h : (fun σ : ℂ ↦ (((expU (σ • (-Complex.I) • n x))⁻¹ : (Mat)ˣ) : Mat)) =
        fun σ : ℂ ↦ (expU (σ • -((-Complex.I) • n x)) : Mat) := by
      funext σ
      rw [expU_inv, smul_neg]
    rw [h]
    exact hexp _ _ analyticAt_id
  have key := ((hexp ((-Complex.I) • n (bc 𝔖.D'.toDomSeq ((S.cells i hi).centre b.2))) _
    analyticAt_id).mul ((hexp (Complex.I • I.exponent i b.1 b.2) _ hid).mul hav)).mul
      (hinv (bc 𝔖.D'.toDomSeq ((S.cells i hi).centre (b.2 + unit _ b.1))))
  refine key.differentiableAt.congr_of_eventuallyEq (.of_forall fun σ ↦ ?_)
  simp only [ComplexData.gauge_apply_of_le _ _ hi, Config.gauge, FlowArgument.dataAt,
    Scales.complexAverages_of_le _ hi, Units.val_mul]
  rfl

end LocalisedSetting

end CoreLean.WilsonLoop
