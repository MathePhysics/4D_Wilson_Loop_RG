module

public import CoreLean.WilsonLoop.Core.FlowDistance

/-!
# One step of the flow: the distance from the path of the data

At a state of the flow at the parameter `s`, whose transformation is one outside `Ω'₁`, let `𝒮_s` be the form with
`W_s = e^{ia₀𝒮_s}e^{isa₀𝒜}W₀`.  If `𝒮_s` is at most `φ` times the majorant `m(x) = (b/a)^β(x)(n^β_𝒜(x) + e'_E(x)) + η`
at every site `x ∈ Y'`, with the modulus `(r/b)^β` of the first differences, then after a step of the length `h ≤ h₀` the
field is at most `φ + hC(1 + φ)` times the majorant.  The constant `C` does not depend on `h`, `β`, and `η`, and the
number `h₀` depends on the setting, but not on the argument, on `β`, or on `η`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasModulusAt_distance_step`

## References

* Core `lem:collar-flow`, `eq:flow-majorant`, "(ii), the closeness".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Lattices LatticeKappa LatticePaths SmallFieldBlocks SequenceAverages SequenceIndex Transports WalkLocal
  RetainedVariational BlockFormDirichlet

/-- **One step of the distance from the path** (Core, `lem:collar-flow`, "(ii), the closeness"). -/
theorem exists_hasModulusAt_distance_step {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L)
    (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
        0 < ν.rate → ν.rate ≤ δ₀ → ∀ {ϑk Cm Cy cg : ℝ}, 0 < ϑk → 0 ≤ Cm → 0 ≤ Cy → 0 ≤ cg →
    ∃ ϑ Cs ϱ : ℝ, 0 < ϑ ∧ 0 ≤ Cs ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ m₀ : ℕ} {gd : CubeGrid S.size} {Y₀ : Finset (Site S.size)},
        m₀ ≤ S.k → 𝔖.IsRefinement M₁ m₀ gd Y₀ →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      (∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (3 * τ) ((1 + βd) / 2) τ) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N S.size →
          Site S.size → Matrix (Fin N) (Fin N) ℂ},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ {τ₀ : ℝ} {I : FlowArgument N S},
        𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I → ∀ {s h : ℝ}, 0 ≤ s → 0 < h → h ≤ h₀ → s + h ≤ 1 →
        ∀ {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
          𝔖.IsFlowState hG ν.rate βd Cy cg (U.extend 1).toConfig Z I s g →
          (∀ x ∈ 𝔖.Y, x ∉ 𝔖.D'.Ω 1 → g x = 1) →
        ∀ {β η φ : ℝ}, 0 < β → β ≤ βd → 0 < η → 0 < φ →
        (∀ x ∈ 𝔖.Y, HasModulusAt β (U.extend 1).toConfig
          (logForm (expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config) (𝔖.flowConfig hG Z I (s : ℂ) g))
          (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
          (φ * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
            𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x + η))) →
        ∀ x ∈ 𝔖.Y, HasModulusAt β (U.extend 1).toConfig
          (logForm (expMul (S.spacing 0 : ℂ) (((s : ℂ) + (h : ℂ)) • I.move) I.config)
            (𝔖.flowConfig hG Z I ((s : ℂ) + (h : ℂ))
              (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g)))
          (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
          ((φ + h * Cs * (1 + φ)) * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
            𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x + η)) := by
  obtain ⟨δ₁, hδ₁, hform⟩ := exists_isFormBoundAt_stepForm (N := N) hr hG hL C hβ hβ₁
  obtain ⟨δ₂, hδ₂, hclose⟩ := exists_hasModulusAt_stepForm_sub (N := N) hr hG hL C hβ hβ₁
  obtain ⟨n₁, hstep⟩ := exists_flowConfig_step (N := N) hr hG hL hodd C
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, n₁, ?_⟩
  intro K hK Kd hS hn₁ ν hν₀ hν₁ hνr hνb hνβ hδ hδ' ϑk Cm Cy cg hϑk hCm hCy hcg
  obtain ⟨ϱF, ϑF, C₀, hϑF, hC₀, hform⟩ := hform hK ν.rate hδ (hδ'.trans (min_le_left _ _))
  obtain ⟨ϱD, ϑD, CD, hϑD, hCD, hclose⟩ := hclose hK hν₀ hν₁ hνr hνb hνβ ν.rate hδ (hδ'.trans (min_le_right _ _))
  obtain ⟨ϱS, ϑS, Ks, hϑS, hKs, hstep⟩ := hstep hK hS hn₁ hν₀ hν₁ hνr hνb hϑk hCm hC₀
  obtain ⟨ϑB, Cτ, ϱB, hϑB, hCτ, hbase⟩ := exists_isBaseRep_of_isFlowState (N := N) hr hG hL hK hS
    hν₀ hν₁ hνr hνb hδ.le (by rw [hνβ]; exact hβ₁) hCy hcg
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₂ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL₀
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * (Cy + 2) + C₀ + 1 := ⟨_, rfl⟩
  have hC₁₀ : 0 ≤ C₁ := by rw [hC₁]; linarith only [hCy, hC₀]
  obtain ⟨cM, CM, hcM, hCM, hrec⟩ := exists_hasModulusAt_step (N := N) (G := G) (L := L) (by omega) (δ := ν.rate)
    (C₁ := C₁) (K := 2 * (L : ℝ) ^ 2 * CD) hδ.le hC₁₀ (by positivity)
  -- the threshold
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = min (min (min ϑk ϑF) (min ϑS ϑD)) (min cM (1 / 1024)) := ⟨_, rfl⟩
  have hp₀ : 0 < p := by rw [hp]; positivity
  have hpl := hp.le
  simp only [le_min_iff] at hpl
  obtain ⟨⟨⟨p₁, p₂⟩, p₃, p₄⟩, p₅, p₆⟩ := hpl
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * Cτ + cg + C₀ + 2 * (Cy + 2) + 1 := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; linarith only [hCτ, hcg, hCy, hC₀]
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min ϑB (p / Q) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; exact lt_min hϑB (by positivity)
  have hϑB' : ϑ ≤ ϑB := by rw [hϑ]; exact min_le_left _ _
  have hQϑ : Q * ϑ ≤ p := by rw [← le_div_iff₀' hQ₀, hϑ]; exact min_le_right _ _
  have hle {a : ℝ} (ha : a ≤ Q) : a * ϑ ≤ p := (mul_le_mul_of_nonneg_right ha hϑ₀.le).trans hQϑ
  have r₁ : ϑ ≤ p := by
    have := hle (a := 1) (by rw [hQ]; linarith only [hCτ, hcg, hCy, hC₀]); linarith only [this]
  have r₂ : 2 * Cτ * ϑ ≤ p := hle (by rw [hQ]; linarith only [hcg, hCy, hC₀])
  have r₃ : cg * ϑ ≤ p := hle (by rw [hQ]; linarith only [hCτ, hCy, hC₀])
  have r₄ : (C₀ + 1) * ϑ ≤ p := hle (by rw [hQ]; linarith only [hCτ, hcg, hCy])
  have r₅ : 2 * (Cy + 2) * ϑ ≤ p := hle (by rw [hQ]; linarith only [hCτ, hcg, hC₀])
  have r₆ : Cτ * ϑ ≤ p := by
    have h₁ : 0 ≤ Cτ * ϑ := mul_nonneg (zero_le_one.trans hCτ) hϑ₀.le
    linarith only [r₂, h₁]
  refine ⟨ϑ, CM, max (8 * |Real.log L| / ν.rate) (max (max ϱF ϱD) (max ϱS ϱB)), hϑ₀, hCM, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hsize hϱ he₁ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t ht htϑ U hU
    hops Z hZ 𝔨 h𝔨
  obtain rfl := hSL
  subst hνβ
  have hϱL := (le_max_left _ (max (max ϱF ϱD) (max ϱS ϱB))).trans hϱ
  replace hϱ := (le_max_right (8 * |Real.log S.L| / ν.rate) (max (max ϱF ϱD) (max ϱS ϱB))).trans hϱ
  have hϱF := ((le_max_left ϱF ϱD).trans (le_max_left _ (max ϱS ϱB))).trans hϱ
  have hϱD := ((le_max_right ϱF ϱD).trans (le_max_left _ (max ϱS ϱB))).trans hϱ
  have hϱS := ((le_max_left ϱS ϱB).trans (le_max_right (max ϱF ϱD) _)).trans hϱ
  have hϱB := ((le_max_right ϱS ϱB).trans (le_max_right (max ϱF ϱD) _)).trans hϱ
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hLe' : S.L ≤ S.L ^ e' := by
    refine le_trans ?_ hsize
    have h₁ : 0 < K.R₂ * K.M₁ := Nat.mul_pos (by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega)
      K.M₁_pos
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ h₁
  have hRM₁ : S.L ≤ R * S.L ^ e :=
    (hLe'.trans (Nat.pow_le_pow_right S.L_pos hee')).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X := fun x hx z hz ↦
    hr'.mem_X 0 x hx (by rw [𝔖.D.Ω_zero]; exact Finset.mem_univ x) z (by
      rw [pow_zero, mul_one]; exact hz.trans (hL.trans hLe'))
  have hXn : ∀ x ∈ 𝔖.Y, ∀ y, d1 x y ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 → y ∈ 𝔖.X := fun x hx y hy ↦ by
    refine hr'.mem_X (𝔖.D.toDomSeq.sc x) x hx (𝔖.D.toDomSeq.mem_sc x) y
      ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans (hy.trans ?_)))
    have h₁ : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
    have h₂ : 1 ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.one_le_pow _ _ S.L_pos
    have h₃ := Nat.mul_le_mul_right (S.L ^ 𝔖.D.toDomSeq.sc x) (hL.trans hLe')
    omega
  have hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y →
      𝔖.D'.toDomSeq.sc x = 0 := fun x _ p hp hpY ↦ sc_eq_zero_of_notMem hcol hRM hp hpY
  have hUg : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have hs₀ := S.spacing_pos 0
  have hYX {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.Y) : b ∈ bondsIn 𝔖.X :=
    mem_bondsIn.2 ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb).1, 𝔖.Y_subset_X (mem_bondsIn.1 hb).2⟩
  have hmemX {z : Site S.size} (hz : z ∈ 𝔖.Y) (μ : Fin 4) (y : Site S.size)
      (hy : d1 z y ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1) : (μ, y) ∈ bondsIn 𝔖.X := by
    have h₁ : y ∈ 𝔖.X := hXn z hz y (hy.trans (Nat.le_succ _))
    have h₂ : y + unit S.size μ ∈ 𝔖.X := hXn z hz _ (by
      have h₃ := Transports.d1_triangle z y (y + unit S.size μ)
      have h₄ := WalkLocal.d1_add_unit_le y μ
      omega)
    exact mem_bondsIn.2 ⟨h₁, h₂⟩
  -- the numbers which depend on the setting
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, ∀ x y : Site S.size, 𝔖.D'.siteDist x y ≤ d₀ := by
    obtain ⟨d₀, h⟩ := (Set.finite_range
      fun q : Site S.size × Site S.size ↦ 𝔖.D'.siteDist q.1 q.2).bddAbove
    exact ⟨d₀, fun x y ↦ h ⟨(x, y), rfl⟩⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = Real.exp (ν.rate * d₀) := ⟨_, rfl⟩
  have hΓ₀ : 0 < Γ := by rw [hΓ]; exact Real.exp_pos _
  obtain ⟨P, hP₀, hP⟩ : ∃ P : ℝ, 0 < P ∧ ∀ z : Site S.size, 𝔖.D.spacingAt z / S.spacing 0 ≤ P := by
    obtain ⟨P, h⟩ := (Set.finite_range fun z : Site S.size ↦ 𝔖.D.spacingAt z / S.spacing 0).bddAbove
    exact ⟨max P 1, lt_max_of_lt_right one_pos, fun z ↦ (h ⟨z, rfl⟩).trans (le_max_left _ _)⟩
  have hPM (z : Site S.size) : (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z ≤ P := by
    have h₁ : 𝔖.D'.spacingAt z = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z * S.spacing 0 := S.spacing_eq_pow_mul _
    refine le_trans ?_ (hP z)
    rw [le_div_iff₀ hs₀, ← h₁]
    exact 𝔖.spacingAt_le z
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = Ks + 64 * (C₀ + 1) := ⟨_, rfl⟩
  have hK₁₀ : 0 < K₁ := by rw [hK₁]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Ks * ϑ + 4 * P ^ 3 * K₁ * ϑ + 4 * P ^ 3 * K₁ * ϑ * (Γ * P) + 1 := ⟨_, rfl⟩
  have hB₁ : 0 ≤ Ks * ϑ := by positivity
  have hB₂ : 0 ≤ 4 * P ^ 3 * K₁ * ϑ := by positivity
  have hB₃ : 0 ≤ 4 * P ^ 3 * K₁ * ϑ * (Γ * P) := by positivity
  have hB₀ : 0 < B := by rw [hB]; linarith only [hB₁, hB₂, hB₃]
  refine ⟨1 / B, by positivity, ?_⟩
  intro τ₀ I hI s h hs hh hhB hsh g hst hg₁ β η φ hβ₀ hβd hη hφ hind x hx
  have hhB' : h * B ≤ 1 := by rwa [← le_div_iff₀ hB₀]
  rw [hB] at hhB'
  have b₁ := mul_nonneg hh.le hB₁
  have b₂ := mul_nonneg hh.le hB₂
  have b₃ := mul_nonneg hh.le hB₃
  have hh₁ : h * (Ks * ϑ) ≤ 1 := by linarith only [hhB', b₁, b₂, b₃, hh]
  have hh₂ : h * (4 * P ^ 3 * K₁ * ϑ) ≤ 1 := by linarith only [hhB', b₁, b₂, b₃, hh]
  have hh₃ : h * (4 * P ^ 3 * K₁ * ϑ * (Γ * P)) ≤ 1 := by linarith only [hhB', b₁, b₂, b₃, hh]
  clear hhB' b₁ b₂ b₃ hB₁ hB₂ hB₃ hB hB₀ hhB
  have hs₁ : s ≤ 1 := by linarith only [hsh, hh]
  have hh₄ : h ≤ 1 := by linarith only [hsh, hs]
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs]; exact hs₁
  have hhn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hsrc := hI.isFlowSource
  obtain ⟨nb, hnb⟩ : ∃ nb : Site S.size → ℝ, nb = fun x ↦
    𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x + 𝔖.dataNorm ν.rate I.exponent x :=
    ⟨_, rfl⟩
  have hnb' (x : Site S.size) : 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x = nb x := by rw [hnb]
  have hn (x : Site S.size) (hx : x ∈ 𝔖.Y) : nb x ≤ ϑ := by rw [hnb]; exact hsrc.norm_le x hx
  have hn₀ (x : Site S.size) : 0 ≤ nb x := by
    rw [hnb]; exact add_nonneg weightedUnitNorm_nonneg dataNorm_nonneg
  have hmove₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖I.move b.1 b.2‖ ≤ ϑ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hs₀.le).trans (hI.norm_le b hb)
  have hHu (z : Site S.size) (hz : z ∈ 𝔖.Y) :
      unitNorm (U.extend 1).toConfig I.move (𝔖.D.spacingAt z) z ≤ nb z := by
    have h₁ := unitNorm_le_weightedUnitNorm (δ := ν.rate) (U := (U.extend 1).toConfig) (A := I.move) hz
    have h₂ : 0 ≤ 𝔖.dataNorm ν.rate I.exponent z := dataNorm_nonneg
    rw [← hnb' z]
    linarith only [h₁, h₂]
  have hgrow (x z : Site S.size) : nb z ≤ Γ * nb x := by
    have h₁ := exp_mul_sourceNorm_le (𝔖 := 𝔖) hδ.le (U.extend 1).toConfig I.move I.exponent x z
    rw [hnb' z, hnb' x] at h₁
    have h₂ : Real.exp (ν.rate * 𝔖.D'.siteDist x z) ≤ Γ := by
      rw [hΓ]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hd₀ x z) hδ.le)
    have h₃ : nb z = Real.exp (ν.rate * 𝔖.D'.siteDist x z) *
        (Real.exp (-ν.rate * 𝔖.D'.siteDist x z) * nb z) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h₃]
    exact mul_le_mul h₂ h₁ (mul_nonneg (Real.exp_pos _).le (hn₀ z)) hΓ₀.le
  -- the configuration at the parameter `s`
  obtain ⟨hW, hA₂, hAd, hbcg⟩ := hbase 𝔖 rfl hR' hsize hϱB hRM₁ hX hsupp ht (htϑ.trans hϑB') hU hZ
    hϑ₀.le hϑB' hI hs hs₁ hst
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Cτ * (t + ϑ) := ⟨_, rfl⟩
  rw [← hτ] at hW
  have hτ₀ : 0 ≤ τ := by rw [hτ]; exact mul_nonneg (zero_le_one.trans hCτ) (add_nonneg ht hϑ₀.le)
  have hτp : τ ≤ p := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add htϑ (le_refl ϑ)) (zero_le_one.trans hCτ)
    rw [hτ]; linarith only [h₁, r₂]
  have hopsW := hops hτ₀ (hτp.trans p₁) hW
  have hsrcp {c : ℝ} (hc : p ≤ c) : 𝔖.IsFlowSource ν.rate c U I.move I.exponent :=
    ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero, fun z hz ↦ (hsrc.norm_le z hz).trans (r₁.trans hc)⟩
  have hgp {c : ℝ} (hc : p ≤ c) (z : Site S.size) (hz : z ∈ 𝔖.Y) (hbc : bc 𝔖.D'.toDomSeq z = z) :
      ‖(g z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ c * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) := by
    refine (hbcg z hz hbc).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (r₃.trans hc)
      (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)
  -- the form of the step
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Form1 N S.size,
    Δ = 𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  have hΔu (z : Site S.size) (hz : z ∈ 𝔖.Y) :
      unitNorm (U.extend 1).toConfig Δ (𝔖.D.spacingAt z) z ≤ C₀ * nb z := by
    rw [hΔ, hnb]
    exact (hform 𝔖 rfl hee' hR hR' hsize hϱF he₁ hm₀ hr' hsupp ht (htϑ.trans (r₁.trans p₂)) hU hZ
      (I := I) (hsrcp p₂) hsn hτ₀ (hτp.trans p₂) hW hopsW
      (fun w hw μ ↦ (hA₂ w hw μ).trans (r₆.trans p₂)) (hgp p₂) z hz).1
  have hΔmove (b : Fin 4 × Site S.size) (hb : b ∉ bondsIn 𝔖.Y) : Δ b.1 b.2 = I.move b.1 b.2 := by
    rw [hΔ]; exact flowForm_apply_of_notMem hb
  -- the configurations and the distance at `s`
  obtain ⟨W, hWdef⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨Γs, hΓs⟩ : ∃ Γs : Config N S.size,
    Γs = expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Form1 N S.size, D = logForm Γs W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Form1 N S.size, y = logForm I.config W := ⟨_, rfl⟩
  have hCyϑ : (Cy + 1) * ϑ ≤ 1 / 2048 := by linarith only [r₅, p₆, hϑ₀]
  have hϑs : ϑ ≤ 1 / 2048 := by
    have h₁ := mul_nonneg hCy hϑ₀.le
    linarith only [hCyϑ, h₁]
  have hsH (b : Fin 4 × Site S.size) : ((s : ℂ) • I.move) b.1 b.2 = (s : ℂ) • I.move b.1 b.2 := rfl
  have hsHn (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖((s : ℂ) • I.move) b.1 b.2‖ ≤ ϑ := by
    rw [hsH, norm_smul]
    have h₁ := mul_le_mul_of_nonneg_right hsn (mul_nonneg hs₀.le (norm_nonneg (I.move b.1 b.2)))
    linarith only [h₁, hmove₀ b hb]
  have hy₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖y b.1 b.2‖ ≤ (Cy + 1) * ϑ := by
    rw [hy, hWdef]
    exact hst.mul_norm_form_le hG hCy hϑ₀.le (hϑs.trans (by norm_num)) hs hs₁
      (fun x hx ↦ hsrc.norm_le x hx) hmove₀ b hb
  have hDy (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      D b.1 b.2 = movedForm (S.spacing 0) y (-((s : ℂ) • I.move)) b.1 b.2 ∧
      W b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • D b.1 b.2) * Γs b.1 b.2 := by
    rw [hD, hΓs]
    refine logForm_path_eq (V := I.config) (W := W) (y := y) (K := (s : ℂ) • I.move) (μ := b.1) (x := b.2)
      ((hy₀ b hb).trans (hCyϑ.trans (by norm_num))) ((hsHn b hb).trans (hϑs.trans (by norm_num))) ?_
    rw [hy, hWdef]
    exact hst.eq_expMul b hb
  have hDn (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖D b.1 b.2‖ ≤ 1 / 1024 := by
    rw [(hDy b hb).1]
    have h₁ := mul_norm_movedForm_le (S := S) (A := y) (A' := -((s : ℂ) • I.move)) (μ := b.1) (x := b.2)
      (le_refl (S.spacing 0)) (hy₀ b hb) (η' := ϑ)
      (by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact hsHn b hb)
      (hCyϑ.trans (by norm_num)) (hϑs.trans (by norm_num))
    linarith only [h₁, r₅, p₆]
  have hDu (z : Site S.size) (hz : z ∈ 𝔖.Y) :
      unitNorm (U.extend 1).toConfig D (𝔖.D.spacingAt z) z ≤ C₁ * ϑ := by
    have hz₀ : d1 z z ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1 := by rw [d1_self]; exact Nat.zero_le _
    have hz₁ (i : Fin 4) : d1 z (z + unit S.size i) ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1 :=
      (WalkLocal.d1_add_unit_le z i).trans (Nat.le_add_left 1 _)
    rw [unitNorm_congr_star (c := D) (c' := movedForm (S.spacing 0) y (-((s : ℂ) • I.move)))
      (fun μ ↦ (hDy (μ, z) (hmemX hz μ z hz₀)).1)
      (fun μ i ↦ (hDy (μ, z + unit S.size i) (hmemX hz μ _ (hz₁ i))).1)]
    have haz := (𝔖.D.spacingAt_pos z).le
    have h₁ : unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt z) z ≤ Cy * ϑ := by
      have h₂ := (hst.isFormBoundAt z hz).1
      rw [← hWdef, ← hy, hnb' z] at h₂
      exact h₂.trans (mul_le_mul (mul_le_of_le_one_right hCy hs₁) (hn z hz) (hn₀ z) hCy)
    have h₂ : unitNorm (U.extend 1).toConfig (-((s : ℂ) • I.move)) (𝔖.D.spacingAt z) z ≤ ϑ := by
      rw [← neg_smul]
      refine (unitNorm_smul_le haz _).trans ?_
      rw [norm_neg]
      exact (mul_le_of_le_one_left (unitNorm_nonneg haz) hsn).trans ((hHu z hz).trans (hn z hz))
    have h₃ := unitNorm_movedForm_le (a := 𝔖.D.spacingAt z) (x := z) (A := y) (A' := -((s : ℂ) • I.move)) hUg
      (S.spacing_monotone (Nat.zero_le _) : S.spacing 0 ≤ 𝔖.D.spacingAt z)
      (h₁.trans (by linarith only [hCyϑ, hϑ₀])) (h₂.trans (hϑs.trans (by norm_num)))
    have h₄ := mul_nonneg hC₀ hϑ₀.le
    rw [hC₁]
    linarith only [h₁, h₂, h₃, h₄, hϑ₀]
  have hWΓ (b : Fin 4 × Site S.size) (hb : b ∉ bondsIn 𝔖.Y) : W b.1 b.2 = Γs b.1 b.2 := by
    rw [hWdef, hΓs]; exact ite_eq_right hb
  have hD0 (b : Fin 4 × Site S.size) (_ : b ∈ bondsIn 𝔖.X) (hb : b ∉ bondsIn 𝔖.Y) : D b.1 b.2 = 0 := by
    rw [hD]; exact logForm_self_apply (hWΓ b hb)
  -- the majorant
  obtain ⟨m, hm⟩ : ∃ m : Site S.size → ℝ, m = fun z ↦ (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ β *
    𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent z + η := ⟨_, rfl⟩
  have hm' (z : Site S.size) : (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ β *
    𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent z + η = m z := by rw [hm]
  simp only [hm'] at hind ⊢
  rw [← hΓs, ← hWdef, ← hD] at hind
  have hqx : 0 < 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := div_pos (𝔖.D'.spacingAt_pos x) (𝔖.D.spacingAt_pos x)
  have hqx₁ : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x ≤ 1 := (div_le_one (𝔖.D.spacingAt_pos x)).2 (𝔖.spacingAt_le x)
  have hℓ₀ : 0 ≤ 𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x := linkSource_nonneg
  have hqℓ : (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
      𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x ≤ m x := by
    rw [← hm' x]; exact le_add_of_nonneg_right hη.le
  have hmx : 0 < m x := by
    rw [← hm' x]; exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg hqx.le β) hℓ₀) hη
  have hβ₁' : β ≤ 1 := hβd.trans hβ₁.le
  have hnm : nb x ≤ P * m x := by
    have h₁ : nb x ≤ 𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x := by
      rw [← hnb' x]; exact weightedUnitNorm_add_dataNorm_le_linkSource hδ.le
    have h₂ : 1 ≤ P * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β := by
      have h₃ : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x ≤ (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β := by
        have h₄ := Real.rpow_le_rpow_of_exponent_ge hqx hqx₁ hβ₁'
        rwa [Real.rpow_one] at h₄
      have h₅ : 1 ≤ P * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) := by
        rw [← mul_div_assoc, le_div_iff₀ (𝔖.D.spacingAt_pos x), one_mul]
        have h₆ := (div_le_iff₀ hs₀).1 (hP x)
        exact h₆.trans (mul_le_mul_of_nonneg_left (S.spacing_monotone (Nat.zero_le _)) hP₀.le)
      exact h₅.trans (mul_le_mul_of_nonneg_left h₃ hP₀.le)
    have h₃ := mul_le_mul_of_nonneg_right h₂ hℓ₀
    have h₄ := mul_le_mul_of_nonneg_left hqℓ hP₀.le
    linarith only [h₁, h₃, h₄]
  -- the step equation with the number `m₁`
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = min ϑ (Γ * (P * m x)) := ⟨_, rfl⟩
  have hm₁₀ : 0 < m₁ := by rw [hm₁]; exact lt_min hϑ₀ (by positivity)
  have hm₁ϑ : m₁ ≤ ϑ := by rw [hm₁]; exact min_le_left _ _
  have hm₁x : m₁ ≤ Γ * (P * m x) := by rw [hm₁]; exact min_le_right _ _
  have hnm₁ (z : Site S.size) (hz : z ∈ 𝔖.Y) : nb z ≤ m₁ := by
    rw [hm₁]; exact le_min (hn z hz) ((hgrow x z).trans (mul_le_mul_of_nonneg_left hnm hΓ₀.le))
  have hhm : Ks * (h * m₁) ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hm₁ϑ (by positivity : 0 ≤ Ks * h)
    linarith only [h₁, hh₁]
  have hΔb (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) :
      S.spacing 0 * ‖Δ b.1 b.2‖ ≤ C₀ * m₁ ∧ S.spacing 0 * ‖I.move b.1 b.2‖ ≤ m₁ := by
    have hz := (mem_bondsIn.1 hb).1
    have h₀ : S.spacing 0 ≤ 𝔖.D.spacingAt b.2 := S.spacing_monotone (Nat.zero_le _)
    have h₁ {c : Form1 N S.size} {q : ℝ} (hc : unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt b.2) b.2 ≤ q) :
        S.spacing 0 * ‖c b.1 b.2‖ ≤ q :=
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans
        ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos b.2).le b.1).trans hc)
    exact ⟨h₁ ((hΔu b.2 hz).trans (mul_le_mul_of_nonneg_left (hnm₁ b.2 hz) hC₀)),
      h₁ ((hHu b.2 hz).trans (hnm₁ b.2 hz))⟩
  obtain ⟨X, -, hX₂, hX₃, hX₄⟩ := (hstep 𝔖 rfl hR' hsize hϱS he₁ hsupp hr'.mem_X ht (htϑ.trans (r₁.trans p₃)) hU hZ
    h𝔨 (m := m₁) (I := I) hm₁₀ hI.isFlowBase.isBaseRep (hI.le.trans (r₁.trans p₃)) (δ := ν.rate)
    ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero, fun z hz ↦ (hnb' z).trans_le (hnm₁ z hz)⟩
    (s := (s : ℂ)) ((mul_le_of_le_one_left hm₁₀.le hsn).trans (hm₁ϑ.trans (r₁.trans p₃))) hst.gauge_mem hAd hτ₀
    (hτp.trans p₃) hW hopsW (fun z hz μ ↦ by
      rw [← hΔ]
      exact (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans
        ((hΔu z hz).trans (mul_le_mul_of_nonneg_left (hnm₁ z hz) hC₀)))).2.2 (h := (h : ℂ)) (by rw [hhn]; exact hhm)
  rw [hhn, ← hΔ] at hX₃
  rw [← hΔ] at hX₄
  rw [← hWdef] at hX₂
  obtain ⟨W', hW'⟩ : ∃ W' : Config N S.size, W' = 𝔖.flowConfig hG Z I ((s : ℂ) + (h : ℂ))
    (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g) := ⟨_, rfl⟩
  rw [← hW'] at hX₂ ⊢
  -- the values of the fields of the step
  have hhH (b : Fin 4 × Site S.size) : ((h : ℂ) • I.move) b.1 b.2 = (h : ℂ) • I.move b.1 b.2 := rfl
  have hhHn (b : Fin 4 × Site S.size) :
      S.spacing 0 * ‖((h : ℂ) • I.move) b.1 b.2‖ = h * (S.spacing 0 * ‖I.move b.1 b.2‖) := by
    rw [hhH, norm_smul, hhn]; ring
  have hhH₁ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖((h : ℂ) • I.move) b.1 b.2‖ ≤ ϑ := by
    rw [hhHn]; exact (mul_le_of_le_one_left (by positivity) hh₄).trans (hmove₀ b hb)
  have hXv (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) :
      S.spacing 0 * ‖X b.1 b.2‖ ≤ h * ((C₀ + 1) * m₁) := by
    have h₂ := norm_le_norm_sub_add (X b.1 b.2) ((h : ℂ) • Δ b.1 b.2)
    rw [norm_smul, hhn] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ hs₀.le
    have h₄ := mul_le_mul_of_nonneg_left (hΔb b hb).1 hh.le
    have h₅ := mul_le_mul_of_nonneg_right hhm (by positivity : 0 ≤ h * m₁)
    linarith only [h₃, h₄, h₅, hX₃ b hb]
  have hXn₁ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖X b.1 b.2‖ ≤ 1 / 1024 := by
    by_cases hbY : b ∈ bondsIn 𝔖.Y
    · have h₁ : h * ((C₀ + 1) * m₁) ≤ (C₀ + 1) * m₁ := mul_le_of_le_one_left (by positivity) hh₄
      have h₂ := mul_le_mul_of_nonneg_left hm₁ϑ (by positivity : 0 ≤ C₀ + 1)
      linarith only [hXv b hbY, h₁, h₂, r₄, p₆]
    · rw [hX₄ b hbY, hΔmove b hbY, ← hhH]
      linarith only [hhH₁ b hb, hϑs]
  obtain ⟨Zf, hZf⟩ : ∃ Zf : Form1 N S.size, Zf = movedForm (S.spacing 0) X (-((h : ℂ) • I.move)) := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Form1 N S.size, Bf = Δ - I.move := ⟨_, rfl⟩
  have hBv (b : Fin 4 × Site S.size) : Bf b.1 b.2 = Δ b.1 b.2 - I.move b.1 b.2 := by rw [hBf]; rfl
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = K₁ * (h * m₁) ^ 2 := ⟨_, rfl⟩
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  have hZ0 (b : Fin 4 × Site S.size) (hb : b ∉ bondsIn 𝔖.Y) : Zf b.1 b.2 = 0 := by
    have h₁ : X b.1 b.2 = ((h : ℂ) • I.move) b.1 b.2 := by rw [hX₄ b hb, hΔmove b hb]; rfl
    rw [hZf, movedForm_apply, h₁, ← movedForm_apply]
    exact movedForm_neg_self
  have hZv (b : Fin 4 × Site S.size) (_ : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖Zf b.1 b.2 - (h : ℂ) • Bf b.1 b.2‖ ≤ ε := by
    by_cases hbY : b ∈ bondsIn 𝔖.Y
    · have hneg : S.spacing 0 * ‖(-((h : ℂ) • I.move)) b.1 b.2‖ ≤ h * m₁ := by
        rw [Pi.neg_apply, Pi.neg_apply, norm_neg, hhHn]
        exact mul_le_mul_of_nonneg_left (hΔb b hbY).2 hh.le
      have hneg' : S.spacing 0 * ‖(-((h : ℂ) • I.move)) b.1 b.2‖ ≤ 1 / 8 := by
        rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
        exact (hhH₁ b (hYX hbY)).trans (hϑs.trans (by norm_num))
      have h₁ := norm_movedForm_sub_sub_le hs₀ X (-((h : ℂ) • I.move)) (μ := b.1) (x := b.2)
        ((hXn₁ b (hYX hbY)).trans (by norm_num)) hneg'
      rw [← hZf] at h₁
      have h₂ : Zf b.1 b.2 - (h : ℂ) • Bf b.1 b.2 =
          (Zf b.1 b.2 - (-((h : ℂ) • I.move)) b.1 b.2 - X b.1 b.2) + (X b.1 b.2 - (h : ℂ) • Δ b.1 b.2) := by
        rw [hBv, Pi.neg_apply, Pi.neg_apply, hhH, smul_sub]; abel
      have h₃ := mul_le_mul_of_nonneg_left (norm_add_le
        (Zf b.1 b.2 - (-((h : ℂ) • I.move)) b.1 b.2 - X b.1 b.2) (X b.1 b.2 - (h : ℂ) • Δ b.1 b.2)) hs₀.le
      rw [← h₂] at h₃
      have h₄ := mul_le_mul_of_nonneg_left h₁ hs₀.le
      have h₅ := mul_le_mul hneg (hXv b hbY) (by positivity) (by positivity)
      have h₆ := hX₃ b hbY
      rw [hε, hK₁]
      linarith only [h₃, h₄, h₅, h₆]
    · rw [hZ0 b hbY, hBv, hΔmove b hbY, sub_self, smul_zero, sub_self, norm_zero, mul_zero]
      exact hε₀
  -- the error in the lattice unit
  have hεP (z : Site S.size) : 4 * (𝔖.D.spacingAt z / S.spacing 0) ^ 2 * (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z * ε ≤
      4 * P ^ 3 * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε₀
    have h₁ : 0 ≤ 𝔖.D.spacingAt z / S.spacing 0 := div_nonneg (𝔖.D.spacingAt_pos z).le hs₀.le
    have h₂ := mul_le_mul (pow_le_pow_left₀ h₁ (hP z) 2) (hPM z) (by positivity) (by positivity)
    linarith only [h₂]
  have hε₁ : 4 * P ^ 3 * ε ≤ h * ϑ := by
    have h₁ := mul_le_mul hm₁ϑ hm₁ϑ hm₁₀.le hϑ₀.le
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * P ^ 3 * K₁ * h ^ 2)
    have h₃ := mul_le_mul_of_nonneg_right hh₂ (by positivity : 0 ≤ h * ϑ)
    rw [hε]
    linarith only [h₂, h₃]
  have hε₂ : 4 * P ^ 3 * ε ≤ h * m x := by
    have h₁ := mul_le_mul hm₁ϑ hm₁x hm₁₀.le hϑ₀.le
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * P ^ 3 * K₁ * h ^ 2)
    have h₃ := mul_le_mul_of_nonneg_right hh₃ (by positivity : 0 ≤ h * m x)
    rw [hε]
    linarith only [h₂, h₃]
  -- `δ_s - 𝒜`
  have hBu (z : Site S.size) (hz : z ∈ 𝔖.Y) :
      unitNorm (U.extend 1).toConfig Bf (𝔖.D.spacingAt z) z ≤ C₁ * ϑ := by
    have h₁ : Bf = Δ + (-1 : ℂ) • I.move := by rw [hBf, neg_one_smul, sub_eq_add_neg]
    have haz := (𝔖.D.spacingAt_pos z).le
    have h₂ := unitNorm_add_le (U := (U.extend 1).toConfig) (c := Δ) (c' := (-1 : ℂ) • I.move) (x := z) haz
    have h₃ := unitNorm_smul_le (U := (U.extend 1).toConfig) (c := I.move) (x := z) haz (-1 : ℂ)
    rw [norm_neg, norm_one, one_mul] at h₃
    rw [h₁, hC₁]
    have h₄ := mul_le_mul_of_nonneg_left (hn z hz) hC₀
    have h₅ := mul_nonneg hCy hϑ₀.le
    linarith only [h₂, h₃, h₄, h₅, hΔu z hz, hHu z hz, hn z hz, hϑ₀]
  -- the growth of the majorant
  have hlog₀ : 8 * Real.log S.L ≤ ν.rate * (S.L : ℝ) ^ e' := by
    have h₁ := (div_le_iff₀' hδ).1 hϱL
    have h₂ := le_abs_self (Real.log S.L)
    linarith only [h₁, h₂]
  have hlog' : 8 * Real.log S.L ≤ ν.rate * (R' * (S.L : ℝ) ^ e') := by
    have h₁ : (1 : ℝ) ≤ R' := by exact_mod_cast (by omega : 1 ≤ R')
    exact hlog₀.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₁) hδ.le)
  have hlog : 8 * Real.log S.L ≤ ν.rate * (R * (S.L : ℝ) ^ e) := by
    have h₁ : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    have h₂ : (S.L : ℝ) ^ e' ≤ (S.L : ℝ) ^ e := pow_le_pow_right₀ hL₀ hee'
    exact hlog₀.trans (mul_le_mul_of_nonneg_left (h₂.trans (le_mul_of_one_le_left (by positivity) h₁)) hδ.le)
  have hmgrow (z : Site S.size) : m z ≤ (S.L : ℝ) ^ 2 * Real.exp (ν.rate * 𝔖.D'.siteDist x z) * m x := by
    rw [← hm' z, ← hm' x]
    exact 𝔖.majorant_le_mul_exp hδ.le hβ₀.le hβ₁' hη.le hlog hlog' (U.extend 1).toConfig I.move I.exponent x z
  -- the forms over the reference field
  have hΓcut := 𝔖.logForm_expMul_move (q := 1 / 256) hI.isFlowBase.isBaseRep hsrc le_rfl
    (hI.le.trans (hϑs.trans (by norm_num))) (s := (s : ℂ))
    ((mul_le_of_le_one_left hϑ₀.le hsn).trans (hϑs.trans (by norm_num)))
  rw [← hΓs] at hΓcut
  have hAD (z : Site S.size) (hz : z ∈ 𝔖.Y) (μ : Fin 4) :
      ‖logForm (U.extend 1).toConfig W μ z - logForm (U.extend 1).toConfig Γs μ z‖ ≤ 2 * ‖D μ z‖ := by
    by_cases hb : (μ, z) ∈ bondsIn 𝔖.Y
    · obtain ⟨A₂, hA₂def⟩ : ∃ A₂ : Form1 N S.size, A₂ = logForm (U.extend 1).toConfig Γs := ⟨_, rfl⟩
      rw [← hA₂def] at hΓcut ⊢
      have h₁ : Γs μ z = expU ((Complex.I * (S.spacing 0 : ℂ)) • A₂ μ z) * (U.extend 1).toConfig μ z :=
        (hΓcut.1 (μ, z) hb).symm.trans (𝔖.cutConfig_eq_expMul _ _ (μ, z) hb)
      have h₂ : S.spacing 0 * ‖A₂ μ z‖ ≤ 1 / 64 := by
        have h₃ := (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _) : S.spacing 0 ≤ 𝔖.D'.spacingAt z)
          (norm_nonneg (A₂ μ z))).trans (hΓcut.2 z hz μ).2
        linarith only [h₃]
      have h₃ := hDn (μ, z) (hYX hb)
      have h₄ : W μ z = expU ((Complex.I * (S.spacing 0 : ℂ)) • movedForm (S.spacing 0) D A₂ μ z) *
          (U.extend 1).toConfig μ z := by
        rw [expU_movedForm (by linarith only [h₃]) (by linarith only [h₂]), mul_assoc, ← h₁]
        exact (hDy (μ, z) (hYX hb)).2
      have h₅ := norm_movedForm_sub_sub_le hs₀ D A₂ (μ := μ) (x := z) (h₃.trans (by norm_num))
        (h₂.trans (by norm_num))
      have h₆ : S.spacing 0 * ‖movedForm (S.spacing 0) D A₂ μ z‖ < Real.log 2 := by
        have h₇ := norm_le_norm_sub_add (movedForm (S.spacing 0) D A₂ μ z - A₂ μ z) (D μ z)
        have h₈ := norm_le_norm_sub_add (movedForm (S.spacing 0) D A₂ μ z) (A₂ μ z)
        have h₉ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (D μ z))
        have h₁₀ : ‖movedForm (S.spacing 0) D A₂ μ z‖ ≤ 2 * ‖D μ z‖ + ‖A₂ μ z‖ := by
          linarith only [h₅, h₇, h₈, h₉]
        have h₁₁ := mul_le_mul_of_nonneg_left h₁₀ hs₀.le
        linarith only [h₁₁, h₂, h₃, Real.log_two_gt_d9]
      rw [logForm_eq_of_eq_expU_mul h₄ h₆]
      have h₇ := norm_le_norm_sub_add (movedForm (S.spacing 0) D A₂ μ z - A₂ μ z) (D μ z)
      have h₈ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (D μ z))
      linarith only [h₅, h₇, h₈]
    · have h₁ : logForm (U.extend 1).toConfig W μ z = logForm (U.extend 1).toConfig Γs μ z := by
        unfold logForm
        rw [show W μ z = Γs μ z from hWΓ (μ, z) hb]
      rw [h₁, sub_self, norm_zero]
      positivity
  have hBm : HasModulusAt β (U.extend 1).toConfig Bf (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
      (2 * (S.L : ℝ) ^ 2 * CD * (m x + φ * m x)) := by
    have h₁ := hclose 𝔖 rfl hee' hR hR' hsize hϱD he₁ hm₀ hr' hsupp ht (htϑ.trans (r₁.trans p₄)) hU hZ
      hI.isFlowBase.isBaseRep (hI.le.trans (r₁.trans p₄)) (hsrcp p₄) hsn (g := g) hτ₀ (hτp.trans p₄) hW hopsW
      (fun w hw μ ↦ (hA₂ w hw μ).trans (r₆.trans p₄))
      (fun z hz hbc ↦ ⟨hst.gauge_mem z hz, hgp p₄ z hz hbc, fun h₀ ↦ hg₁ z hz fun hz₁ ↦ by
        have h₂ : 1 ≤ 𝔖.D'.toDomSeq.sc z := (𝔖.D'.toDomSeq.mem_iff z 1).1 hz₁
        omega⟩) x hx β hβ₀ hβd (2 * (φ * ((S.L : ℝ) ^ 2 * m x))) (by positivity) (fun z hz μ ↦ by
        rw [← hWdef, ← hΓs]
        have h₂ := mul_le_mul_of_nonneg_left (hAD z hz μ) (𝔖.D.spacingAt_pos z).le
        have h₃ := (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans (hind z hz).1
        have h₄ := mul_le_mul_of_nonneg_left (hmgrow z) hφ.le
        linarith only [h₂, h₃, h₄])
    rw [← hΔ, ← hBf] at h₁
    refine h₁.mono ?_
    have h₂ := mul_le_mul_of_nonneg_left hqℓ hCD
    have h₃ := mul_le_mul_of_nonneg_right hL₂ (mul_nonneg hCD hmx.le)
    have h₄ : 0 ≤ CD * m x := mul_nonneg hCD hmx.le
    unfold linkSource at h₂
    linarith only [h₂, h₃, h₄]
  -- the modulus of the move
  have hHi (z : Site S.size) (γ : List (Bond S.size)) (hγ : IsShortest x z γ)
      (hd : d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) :
      𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig I.move x z γ ≤
        m x * ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β := by
    rcases Nat.eq_zero_or_pos (d1 x z) with h₀ | h₀
    · rw [gradIncrement_of_d1_eq_zero hγ h₀, mul_zero]
      positivity
    have hne : x ≠ z := fun h ↦ by rw [h, d1_self] at h₀; exact absurd h₀ (lt_irrefl 0)
    have hd' : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x := hd.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x))
    have h₁ := gradIncrement_le_unitHolder (𝔖 := 𝔖) (β := β) (U := (U.extend 1).toConfig) (c := I.move)
      (𝔖.mem_X_of_d1_le hx hd') hne hd' hγ
    have h₂ : 𝔖.unitHolder β (U.extend 1).toConfig I.move x ≤
        𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x := by
      have h₃ := add_unitHolder_le_holderUnitNorm (𝔖 := 𝔖) (δ := ν.rate) (β := β) (U := (U.extend 1).toConfig)
        (A := I.move) (x := x) (𝔖.Y_subset_plusSites hx)
      rw [𝔖.D'.siteDist_self x, mul_zero, Real.exp_zero, mul_one] at h₃
      have h₄ : 0 ≤ unitNorm (U.extend 1).toConfig I.move (𝔖.D.spacingAt x) x :=
        unitNorm_nonneg (𝔖.D.spacingAt_pos x).le
      have h₅ : 0 ≤ 𝔖.dataNorm (ν.rate / 2) I.exponent x := dataNorm_nonneg
      unfold linkSource
      linarith only [h₃, h₄, h₅]
    have h₃ : ((d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x) ^ β = (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
        ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β := by
      rw [← Real.mul_rpow hqx.le (by positivity)]
      congr 1
      have h₄ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
      have h₅ : 𝔖.D.spacingAt x = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
      have h₆ : (0 : ℝ) < S.L := by linarith only [hL₀]
      rw [h₄, h₅]
      push_cast
      field_simp
    rw [h₃] at h₁
    refine h₁.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hqx.le β)
    linarith only [h₄, hqℓ]
  -- the step
  have hfin := hrec 𝔖 rfl hRM₁ hRM hXn hsc hX hUg hϑ₀ (r₁.trans p₅) hh hh₄ hβ₀ hβ₁' hmx
    (by positivity : 0 < φ * m x) hε₀ (H := I.move) (D := D) (B := Bf) (Z := Zf)
    (D' := logForm (expMul (S.spacing 0 : ℂ) (((s : ℂ) + (h : ℂ)) • I.move) I.config) W')
    (fun z hz ↦ by
      have h₁ : 0 ≤ 𝔖.dataNorm ν.rate I.exponent z := dataNorm_nonneg
      have h₂ := hn z hz
      rw [← hnb' z] at h₂
      linarith only [h₁, h₂]) hDu hD0 hBu hZv (fun b _ hb ↦ hZ0 b hb) x hx
    (fun z hz ↦ (hεP z).trans hε₁) ((hεP x).trans hε₂) hHi (hind x hx) hBm
    (fun μ w hw ↦ by
      have hb : (μ, w) ∈ bondsIn 𝔖.X := hmemX hx μ w hw
      rw [hZf]
      refine logForm_path_step (hXn₁ (μ, w) hb) (hDn (μ, w) hb) ((hhH₁ (μ, w) hb).trans (hϑs.trans (by norm_num)))
        ?_ (hX₂ (μ, w) hb)
      rw [← hΓs]
      exact (hDy (μ, w) hb).2)
  exact hfin.mono (le_of_eq (by ring))

end CoreLean.WilsonLoop.LocalisedSetting

end

end
