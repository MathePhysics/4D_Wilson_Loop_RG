module

public import CoreLean.WilsonLoop.Core.FlowStateForm
public import CoreLean.WilsonLoop.Core.FlowStepEquation

/-!
# The bounds of the flow after one step

If the bounds of the flow hold at a parameter `s`, then they hold at `s + h` for the transformation after
the step of length `h`, where `h` is at most a number which depends on the setting (Core,
`lem:collar-flow`, the continuity argument).  The field `𝔶` and the transformation `θ` change in the
step by at most `C_y h n̄` and `c h (b/a) n̄`, so that the bounds grow linearly in the parameter.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isFlowState_step`.

## References

* Core `lem:collar-flow`, `eq:flow-equation`, `eq:flow-gauge-equation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks Lattices LatticeKappa LatticePaths SmallFieldBlocks SequenceAverages SequenceIndex
  RetainedVariational WalkLocal BlockFormDirichlet

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A multiple of a form satisfies the conditions with the multiple of the constant. -/
theorem IsFormBoundAt.smul [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {βd : ℝ}
    {U : Config N S.size} {c : Form1 N S.size} {x x' : Site S.size} {τ : ℝ}
    (h : 𝔖.IsFormBoundAt βd U c x x' τ) (z : ℂ) :
    𝔖.IsFormBoundAt βd U (z • c) x x' (‖z‖ * τ) := by
  refine ⟨(unitNorm_smul_le (𝔖.D.spacingAt_pos x).le z).trans
    (mul_le_mul_of_nonneg_left h.1 (norm_nonneg z)), fun w hw γ hγ hd ↦ ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (h.2 w hw γ hγ hd) (norm_nonneg z)
  rw [gradIncrement_smul_eq]
  linarith only [h₁]

/-- The two units are constant on the blocks of the localised sequence. -/
theorem spacingAt_bc [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (x : Site S.size) :
    𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x) = 𝔖.D.spacingAt x ∧
      𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) = 𝔖.D'.spacingAt x ∧
      bc 𝔖.D'.toDomSeq (bc 𝔖.D'.toDomSeq x) = bc 𝔖.D'.toDomSeq x := by
  have h₁ := 𝔖.D.sc_centre_cubeOf (x := x) (𝔖.sc_le x)
  have h₂ := 𝔖.D'.sc_centre_cubeOf (x := x) le_rfl
  have h₃ := 𝔖.D'.bc_centre_cubeOf (x := x) le_rfl
  have h₄ := 𝔖.D'.bc_toDomSeq_eq_centre_cubeOf x
  refine ⟨?_, ?_, ?_⟩
  · rw [h₄]; exact congrArg S.spacing h₁
  · rw [h₄]; exact congrArg S.spacing h₂
  · exact (congrArg (bc 𝔖.D'.toDomSeq) h₄).trans h₃

/-- The product of three factors near `1`. -/
private theorem norm_mul_mul_sub_one_le {u v w : Mat} {A T B : ℝ} [NeZero N] (hu : ‖u - 1‖ ≤ A)
    (hv : ‖v - 1‖ ≤ T) (hw : ‖w - 1‖ ≤ B) (hT : T ≤ 1 / 10) (hB : B ≤ 1 / 10) :
    ‖u * v * w - 1‖ ≤ T + 5 / 4 * (A + B) := by
  have hA₀ := (norm_nonneg _).trans hu
  have hT₀ := (norm_nonneg _).trans hv
  have hB₀ := (norm_nonneg _).trans hw
  have h₁ : ‖v‖ ≤ 1 + T := RetainedSmallField.norm_le_one_add_of_sub hv
  have h₂ : ‖w‖ ≤ 1 + B := RetainedSmallField.norm_le_one_add_of_sub hw
  have e : u * v * w - 1 = (u - 1) * v * w + (v - 1) * w + (w - 1) := by noncomm_ring
  have h₃ : ‖(u - 1) * v * w‖ ≤ A * (1 + T) * (1 + B) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hu h₁ (norm_nonneg _) hA₀)) h₂ (norm_nonneg _) (by positivity))
  have h₄ : ‖(v - 1) * w‖ ≤ T * (1 + B) :=
    (norm_mul_le _ _).trans (mul_le_mul hv h₂ (norm_nonneg _) hT₀)
  have h₅ : A * (1 + T) * (1 + B) ≤ A * (1 + 1 / 10) * (1 + 1 / 10) := by gcongr
  have h₆ : T * B ≤ 1 / 10 * B := mul_le_mul_of_nonneg_right hT hB₀
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [h₃, h₄, h₅, h₆, hw, hA₀, hB₀]

/-- `e^X` is within `2‖X‖` of `1`. -/
private theorem norm_expU_sub_one_le_two [NeZero N] {X : Mat} (hX : ‖X‖ ≤ 1) : ‖(expU X : Mat) - 1‖ ≤ 2 * ‖X‖ := by
  rw [expU_val]
  exact RetainedSmallField.norm_exp_sub_one_le_two hX

variable [NeZero N]

/-- **The bounds of the flow after one step** (Core, `lem:collar-flow`, the continuity argument).  For the
constants `C` of the operators there are a rate `δ₀` and, for a rate `ν.rate ≤ δ₀`, numbers `ϑ > 0`, `C_y`, `c`
and `ϱ` with the following property.  In a localised setting with a refinement, at a reference field with a
constant at most `ϑ`, its centre, and a gauge function `𝔨` of the derivative of the minimiser, there is
`h₀ > 0` such that for `0 < h ≤ h₀` and `0 ≤ s`, `s + h ≤ 1`, and every argument with the bound `ϑ`, the bounds of
the flow at `s` imply the bounds at `s + h` for the transformation after the step. -/
theorem exists_isFlowState_step [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L)
    (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
        0 < ν.rate → ν.rate ≤ δ₀ → ∀ {ϑk Cm : ℝ}, 0 < ϑk → 0 ≤ Cm →
    ∃ ϑ Cy c ϱ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑk ∧ 0 ≤ Cy ∧ 0 ≤ c ∧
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
      ∀ {𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ {τ₀ : ℝ} {I : FlowArgument N S},
        𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I → ∀ {s h : ℝ}, 0 ≤ s → 0 < h → h ≤ h₀ → s + h ≤ 1 →
        ∀ {g : Site S.size → (Mat)ˣ},
          𝔖.IsFlowState hG ν.rate βd Cy c (U.extend 1).toConfig Z I s g →
          𝔖.IsFlowState hG ν.rate βd Cy c (U.extend 1).toConfig Z I (s + h)
            (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g) := by
  obtain ⟨δ₀, hδ₀, hform⟩ := exists_isFormBoundAt_stepForm (N := N) hr hG hL C hβ hβ₁
  obtain ⟨n₁, hstep⟩ := exists_flowConfig_step (N := N) hr hG hL hodd C
  obtain ⟨cΛ, CΛ, hcΛ, hCΛ, hΛ⟩ := exists_moveGaugeDeriv_bounds (N := N) G hG hL
  refine ⟨δ₀, hδ₀, n₁, ?_⟩
  intro K hK Kd hS hn₁ ν hν₀ hν₁ hνr hνb hνβ hδ hδ' ϑk Cm hϑk hCm
  obtain ⟨ϱF, ϑF, C₀, hϑF, hC₀, hform⟩ := hform hK ν.rate hδ hδ'
  obtain ⟨ϱS, ϑS, Ks, hϑS, hKs, hstep⟩ := hstep hK hS hn₁ hν₀ hν₁ hνr hνb hϑk hCm hC₀
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = nearFactor L ν.rate := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by rw [hF]; exact one_le_nearFactor (by omega) hδ.le
  have hF₀ : 0 < F := zero_lt_one.trans_le hF₁
  -- the constants of the bounds
  obtain ⟨Cy, hCy⟩ : ∃ Cy : ℝ, Cy = 11000 * (F * (C₀ + 1)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 15 * (Cm * C₀ + CΛ) := ⟨_, rfl⟩
  have hCy₀ : 0 ≤ Cy := by rw [hCy]; positivity
  have hc₀ : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨ϑB, Cτ, ϱB, hϑB, hCτ, hbase⟩ := exists_isBaseRep_of_isFlowState (N := N) hr hG hL hK hS
    hν₀ hν₁ hνr hνb hδ.le (by rw [hνβ]; exact hβ₁) hCy₀ hc₀
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = min (min ϑk (min ϑF ϑS)) (min cΛ (1 / 256)) := ⟨_, rfl⟩
  have hp₀ : 0 < p := by
    rw [hp]; exact lt_min (lt_min hϑk (lt_min hϑF hϑS)) (lt_min hcΛ (by norm_num))
  have p₁ : p ≤ ϑk := by rw [hp]; exact (min_le_left _ _).trans (min_le_left _ _)
  have p₂ : p ≤ ϑF := by
    rw [hp]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p₃ : p ≤ ϑS := by
    rw [hp]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have p₄ : p ≤ cΛ := by rw [hp]; exact (min_le_right _ _).trans (min_le_left _ _)
  have p₅ : p ≤ 1 / 256 := by rw [hp]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * Cτ + 10 * c + F * (C₀ + 1) + 3 * (L : ℝ) ^ 2 * (Cy + 1) + Cy + 1 :=
    ⟨_, rfl⟩
  have q₁ : 0 ≤ F * (C₀ + 1) := by positivity
  have q₂ : 0 ≤ 3 * (L : ℝ) ^ 2 * (Cy + 1) := by positivity
  have hQ₀ : 0 < Q := by rw [hQ]; linarith only [hCτ, hc₀, q₁, q₂, hCy₀]
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min ϑB (p / Q) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; exact lt_min hϑB (by positivity)
  have hϑB' : ϑ ≤ ϑB := by rw [hϑ]; exact min_le_left _ _
  have hQϑ : Q * ϑ ≤ p := by
    rw [← le_div_iff₀' hQ₀, hϑ]; exact min_le_right _ _
  have hle {a : ℝ} (ha : a ≤ Q) : a * ϑ ≤ p := (mul_le_mul_of_nonneg_right ha hϑ₀.le).trans hQϑ
  have r₁ : ϑ ≤ p := by
    have := hle (a := 1) (by rw [hQ]; linarith only [hCτ, hc₀, q₁, q₂, hCy₀]); linarith only [this]
  have r₂ : 2 * Cτ * ϑ ≤ p := hle (by rw [hQ]; linarith only [hc₀, q₁, q₂, hCy₀])
  have r₃ : 10 * c * ϑ ≤ p := hle (by rw [hQ]; linarith only [hCτ, q₁, q₂, hCy₀])
  have r₄ : F * (C₀ + 1) * ϑ ≤ p := hle (by rw [hQ]; linarith only [hCτ, hc₀, q₂, hCy₀])
  have r₅ : 3 * (L : ℝ) ^ 2 * (Cy + 1) * ϑ ≤ p :=
    hle (by rw [hQ]; linarith only [hCτ, hc₀, q₁, hCy₀])
  have r₆ : (Cy + 1) * ϑ ≤ p := hle (by rw [hQ]; linarith only [hCτ, hc₀, q₁, q₂])
  have r₇ : (C₀ + 1) * ϑ ≤ p := by
    have h₁ := mul_le_mul_of_nonneg_left hF₁ (by linarith only [hC₀] : 0 ≤ C₀ + 1)
    exact hle (by rw [hQ]; linarith only [h₁, hCτ, hc₀, q₂, hCy₀])
  refine ⟨ϑ, Cy, c, max ϱF (max ϱS ϱB), hϑ₀, r₁.trans p₁, hCy₀, hc₀, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hsize hϱ he₁ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t ht htϑ U hU
    hops Z hZ 𝔨 h𝔨
  obtain rfl := hSL
  subst hνβ
  have hϱF := (le_max_left ϱF (max ϱS ϱB)).trans hϱ
  have hϱS := ((le_max_left ϱS ϱB).trans (le_max_right ϱF _)).trans hϱ
  have hϱB := ((le_max_right ϱS ϱB).trans (le_max_right ϱF _)).trans hϱ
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
    hr'.mem_X 0 x hx (by rw [𝔖.D.Ω_zero]; exact mem_univ x) z (by
      rw [pow_zero, mul_one]; exact hz.trans (hL.trans hLe'))
  have hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y →
      𝔖.D'.toDomSeq.sc x = 0 := fun x _ p hp hpY ↦ sc_eq_zero_of_notMem hcol hRM hp hpY
  have hUg : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have hs₀ := S.spacing_pos 0
  have hYX {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.Y) : b ∈ bondsIn 𝔖.X :=
    mem_bondsIn.2 ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb).1, 𝔖.Y_subset_X (mem_bondsIn.1 hb).2⟩
  -- the numbers which depend on the setting
  obtain ⟨Cl, hCl, hcrude⟩ := 𝔖.exists_isFormBoundAt_of_values (N := N) (G := G) hβ₁ hX hsc
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, ∀ x y : Site S.size, 𝔖.D'.siteDist x y ≤ d₀ := by
    obtain ⟨d₀, h⟩ := (Set.finite_range
      fun q : Site S.size × Site S.size ↦ 𝔖.D'.siteDist q.1 q.2).bddAbove
    exact ⟨d₀, fun x y ↦ h ⟨(x, y), rfl⟩⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = Real.exp (ν.rate * d₀) := ⟨_, rfl⟩
  have hΓ₀ : 0 < Γ := by rw [hΓ]; exact Real.exp_pos _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Ks * ϑ + Cl * (Ks * ϑ * Γ) + 1 := ⟨_, rfl⟩
  have hB₁ : 0 ≤ Ks * ϑ := by positivity
  have hB₂ : 0 ≤ Cl * (Ks * ϑ * Γ) := by positivity
  have hB₀ : 0 < B := by rw [hB]; linarith only [hB₁, hB₂]
  refine ⟨1 / B, by positivity, ?_⟩
  intro τ₀ I hI s h hs hh hhB hsh g hst
  have hhB' : h * B ≤ 1 := by rwa [← le_div_iff₀ hB₀]
  have hh₁ : h * (Ks * ϑ) ≤ 1 := by
    rw [hB] at hhB'
    linarith only [hhB', mul_nonneg hh.le hB₁, mul_nonneg hh.le hB₂, hh]
  have hh₂ : h * (Cl * (Ks * ϑ * Γ)) ≤ 1 := by
    rw [hB] at hhB'
    linarith only [hhB', mul_nonneg hh.le hB₁, mul_nonneg hh.le hB₂, hh]
  have hs₁ : s ≤ 1 := by linarith only [hsh, hh]
  have hh₃ : h ≤ 1 := by linarith only [hsh, hs]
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
  -- the form of the step
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Form1 N S.size,
    Δ = 𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  have hΔb (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig Δ x x (C₀ * nb x) := by
    rw [hΔ, hnb]
    refine hform 𝔖 rfl hee' hR hR' hsize hϱF he₁ hm₀ hr' hsupp ht (htϑ.trans (r₁.trans p₂)) hU hZ
      (I := I) ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero,
        fun z hz ↦ (hsrc.norm_le z hz).trans (r₁.trans p₂)⟩ hsn hτ₀ (hτp.trans p₂) hW hopsW
      (fun z hz μ ↦ (hA₂ z hz μ).trans ?_) (fun z hz hbc ↦ (hbcg z hz hbc).trans ?_) x hx
    · linarith only [r₂, p₂, mul_nonneg (zero_le_one.trans hCτ) hϑ₀.le]
    · rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)
      linarith only [r₃, p₂, mul_nonneg hc₀ hϑ₀.le]
  have hΔa (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D.spacingAt x * ‖Δ μ x‖ ≤ C₀ * nb x :=
    (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hΔb x hx).1
  have hΔmove (b : Fin 4 × Site S.size) (hb : b ∉ bondsIn 𝔖.Y) : Δ b.1 b.2 = I.move b.1 b.2 := by
    rw [hΔ]; exact flowForm_apply_of_notMem hb
  -- the growth of the sources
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
  -- the step equation
  have hstep' {m : ℝ} (hm : 0 < m) (hmϑ : m ≤ ϑ) (hnm : ∀ z ∈ 𝔖.Y, nb z ≤ m) :=
    hstep 𝔖 rfl hR' hsize hϱS he₁ hsupp hr'.mem_X ht (htϑ.trans (r₁.trans p₃)) hU hZ h𝔨 (m := m)
      (I := I) hm hI.isFlowBase.isBaseRep (hI.le.trans (r₁.trans p₃)) (δ := ν.rate)
      ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero,
        fun z hz ↦ (hnb' z).trans_le (hnm z hz)⟩ (s := (s : ℂ))
      ((mul_le_of_le_one_left hm.le hsn).trans (hmϑ.trans (r₁.trans p₃))) hst.gauge_mem hAd hτ₀
      (hτp.trans p₃) hW hopsW
      (fun x hx μ ↦ by
        rw [← hΔ]
        exact (hΔa x hx μ).trans (mul_le_mul_of_nonneg_left (hnm x hx) hC₀))
  obtain ⟨W, hWdef⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : Config N S.size, W' = 𝔖.flowConfig hG Z I ((s : ℂ) + (h : ℂ))
    (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : Form1 N S.size, X = logForm W W' := ⟨_, rfl⟩
  have hXm {m : ℝ} (hm : 0 < m) (hmϑ : m ≤ ϑ) (hnm : ∀ z ∈ 𝔖.Y, nb z ≤ m) :
      (∀ b ∈ bondsIn 𝔖.X, X b.1 b.2 ∈ G.lieC ∧ S.spacing 0 * ‖X b.1 b.2‖ ≤ p ∧
        W' b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • X b.1 b.2) * W b.1 b.2) ∧
      (∀ b ∈ bondsIn 𝔖.Y, S.spacing 0 * ‖X b.1 b.2 - (h : ℂ) • Δ b.1 b.2‖ ≤ Ks * (h * m) ^ 2) ∧
      ∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → X b.1 b.2 = (h : ℂ) • Δ b.1 b.2 := by
    have hhm : Ks * (h * m) ≤ 1 := by
      have h₁ := mul_le_mul_of_nonneg_left hmϑ (by positivity : 0 ≤ Ks * h)
      linarith only [h₁, hh₁]
    obtain ⟨X₁, k₁, k₂, k₃, k₄⟩ := (hstep' hm hmϑ hnm).2.2 (h := (h : ℂ)) (by rw [hhn]; exact hhm)
    rw [hhn, ← hΔ] at k₃
    rw [← hΔ] at k₄
    rw [← hWdef, ← hW'] at k₂
    have hsmall (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖X₁ b.1 b.2‖ ≤ p := by
      by_cases hbY : b ∈ bondsIn 𝔖.Y
      · have hx := (mem_bondsIn.1 hbY).1
        have h₁ : S.spacing 0 * ‖Δ b.1 b.2‖ ≤ C₀ * ϑ :=
          (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
            ((hΔa b.2 hx b.1).trans (mul_le_mul_of_nonneg_left (hn b.2 hx) hC₀))
        have h₂ := norm_le_norm_sub_add (X₁ b.1 b.2) ((h : ℂ) • Δ b.1 b.2)
        rw [norm_smul, hhn] at h₂
        have h₃ := mul_le_mul_of_nonneg_left h₂ hs₀.le
        have h₄ : h * (S.spacing 0 * ‖Δ b.1 b.2‖) ≤ S.spacing 0 * ‖Δ b.1 b.2‖ :=
          mul_le_of_le_one_left (by positivity) hh₃
        have h₅ : Ks * (h * m) ^ 2 ≤ h * m := by
          have h₆ := mul_le_mul_of_nonneg_right hhm (by positivity : 0 ≤ h * m)
          linarith only [h₆]
        have h₇ : h * m ≤ ϑ := (mul_le_of_le_one_left hm.le hh₃).trans hmϑ
        linarith only [h₁, h₃, h₄, h₅, h₇, k₃ b hbY, r₇]
      · rw [k₄ b hbY, hΔmove b hbY, norm_smul, hhn]
        have h₁ : h * (S.spacing 0 * ‖I.move b.1 b.2‖) ≤ S.spacing 0 * ‖I.move b.1 b.2‖ :=
          mul_le_of_le_one_left (by positivity) hh₃
        linarith only [h₁, hmove₀ b hb, r₁]
    have hXX₁ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : X b.1 b.2 = X₁ b.1 b.2 := by
      rw [hXdef]
      exact logForm_eq_of_eq_expU_mul (k₂ b hb)
        ((hsmall b hb).trans_lt (by linarith only [p₅, Real.log_two_gt_d9]))
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb hbY ↦ ?_⟩
    · rw [hXX₁ b hb]
      exact ⟨k₁ b hb, hsmall b hb, k₂ b hb⟩
    · rw [hXX₁ b (hYX hb)]; exact k₃ b hb
    · rw [hXX₁ b hb]; exact k₄ b hbY
  obtain ⟨hX₁, -, hX₃⟩ := hXm hϑ₀ le_rfl hn
  -- the error of the step at a site
  have herr (x : Site S.size) (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) :
      S.spacing 0 * ‖X b.1 b.2 - (h : ℂ) • Δ b.1 b.2‖ ≤ Ks * h ^ 2 * ϑ * (Γ * nb x) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Ks * h ^ 2 * ϑ := ⟨_, rfl⟩
    have hD₀ : 0 ≤ D := by rw [hD]; positivity
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min ϑ (Γ * nb x + η / (D + 1)) := ⟨_, rfl⟩
    have hη' : 0 < η / (D + 1) := by positivity
    have hm₀ : 0 < m := by
      rw [hm]; exact lt_min hϑ₀ (add_pos_of_nonneg_of_pos (mul_nonneg hΓ₀.le (hn₀ x)) hη')
    have hmϑ : m ≤ ϑ := by rw [hm]; exact min_le_left _ _
    have hm₂ : m ≤ Γ * nb x + η / (D + 1) := by rw [hm]; exact min_le_right _ _
    have h₁ := (hXm hm₀ hmϑ fun z hz ↦ by
      rw [hm]
      exact le_min (hn z hz) ((hgrow x z).trans (le_add_of_nonneg_right hη'.le))).2.1 b hb
    have h₂ : Ks * (h * m) ^ 2 ≤ D * m := by
      have h₃ := mul_le_mul_of_nonneg_left hmϑ (by positivity : 0 ≤ Ks * h ^ 2 * m)
      rw [hD]; linarith only [h₃]
    have h₃ : D * m ≤ D * (Γ * nb x) + D * (η / (D + 1)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hm₂ hD₀
    have h₄ : D * (η / (D + 1)) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hη]
    rw [← hD]
    linarith only [h₁, h₂, h₃, h₄]
  have hXb (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig X x x (h * (C₀ + 1) * nb x) := by
    have hnx := hn₀ x
    have h₁ := hcrude hUg (c := X - (h : ℂ) • Δ) (q := Ks * h ^ 2 * ϑ * (Γ * nb x)) (by positivity)
      (fun b hb ↦ by
        change S.spacing 0 * ‖X b.1 b.2 - (h : ℂ) • Δ b.1 b.2‖ ≤ _
        by_cases hbY : b ∈ bondsIn 𝔖.Y
        · exact herr x b hbY
        · rw [hX₃ b hb hbY, sub_self, norm_zero, mul_zero]
          positivity) x hx
    have h₂ := h₁.add ((hΔb x hx).smul (h : ℂ))
    rw [sub_add_cancel, hhn] at h₂
    refine h₂.mono ?_
    have h₃ := mul_le_mul_of_nonneg_right hh₂ (by positivity : 0 ≤ h * nb x)
    linarith only [h₃]
  -- the field after the step
  obtain ⟨y, hy⟩ : ∃ y : Form1 N S.size, y = logForm I.config W := ⟨_, rfl⟩
  have hϑ₁ : ϑ ≤ 1 / 256 := r₁.trans p₅
  have hy₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖y b.1 b.2‖ ≤ (Cy + 1) * ϑ := by
    rw [hy, hWdef]
    exact hst.mul_norm_form_le hG hCy₀ hϑ₀.le (hϑ₁.trans (by norm_num)) hs hs₁
      (fun x hx ↦ hsrc.norm_le x hx) hmove₀ b hb
  have hyl (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : y b.1 b.2 ∈ G.lieC ∧
      W b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • y b.1 b.2) * I.config b.1 b.2 := by
    rw [hy, hWdef]; exact ⟨hst.form_mem b hb, hst.eq_expMul b hb⟩
  have hyb (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig y x x (Cy * s * nb x) := by
    rw [hy, hWdef, hnb]; exact hst.isFormBoundAt x hx
  have hys (x : Site S.size) (hx : x ∈ 𝔖.Y) : Cy * s * nb x ≤ (Cy + 1) * ϑ := by
    have h₁ : Cy * s * nb x ≤ Cy * ϑ :=
      mul_le_mul (mul_le_of_le_one_right hCy₀ hs₁) (hn x hx) (hn₀ x) hCy₀
    linarith only [h₁, hϑ₀]
  have hac : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le]
  have hy' (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      logForm I.config W' b.1 b.2 = movedForm (S.spacing 0) X y b.1 b.2 ∧
      W' b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • movedForm (S.spacing 0) X y b.1 b.2) *
        I.config b.1 b.2 ∧ movedForm (S.spacing 0) X y b.1 b.2 ∈ G.lieC := by
    obtain ⟨hl, hsm, he⟩ := hX₁ b hb
    have h₁ := hsm.trans p₅
    have h₂ := (hy₀ b hb).trans (r₆.trans p₅)
    have h₃ : W' b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) •
        movedForm (S.spacing 0) X y b.1 b.2) * I.config b.1 b.2 := by
      rw [expU_movedForm (h₁.trans_lt (by norm_num)) (h₂.trans_lt (by norm_num)), he, (hyl b hb).2,
        mul_assoc]
    have h₄ := mul_norm_movedForm_le (S := S) (x := b.2) (μ := b.1) le_rfl h₁ h₂ le_rfl le_rfl
    refine ⟨logForm_eq_of_eq_expU_mul h₃ (by linarith only [h₄, Real.log_two_gt_d9]), h₃, ?_⟩
    refine (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ hl)
      ((G.lieCSubmodule hG).smul_mem _ (hyl b hb).1) ?_ ?_)
    · rw [norm_smul, hac]; exact h₁.trans_lt (by norm_num)
    · rw [norm_smul, hac]; exact h₂.trans_lt (by norm_num)
  have hy'b (x : Site S.size) (hx : x ∈ 𝔖.Y) : 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig
      (logForm I.config W') x x (Cy * (s + h) * nb x) := by
    have hnx := hn₀ x
    have h₁ := isFormBoundAt_movedForm_flow (𝔖 := 𝔖) (δ := ν.rate) (βd := ν.βd) hδ.le hβ₁ hRM₁
      (by omega) hX hsc hUg (y := X) (Y := y) (A := I.move) (E := I.exponent) (s := (h : ℂ))
      (C := h * (C₀ + 1)) (by rw [hhn]; exact le_mul_of_one_le_right hh.le (by linarith only [hC₀]))
      (fun b hb hbY ↦ (hX₃ b hb hbY).trans (congrArg ((h : ℂ) • ·) (hΔmove b hbY)))
      (fun z hz ↦ by rw [hnb' z]; exact hXb z hz) hx
      (by
        rw [hnb' x, ← hF]
        have h₂ : h * (C₀ + 1) * nb x ≤ (C₀ + 1) * ϑ :=
          mul_le_mul (mul_le_of_le_one_left (by linarith only [hC₀]) hh₃) (hn x hx) hnx
            (by linarith only [hC₀])
        have h₃ := mul_le_mul_of_nonneg_left h₂ hF₀.le
        linarith only [h₃, r₄, p₅])
      ((hyb x hx).mono ((hys x hx).trans (r₆.trans (p₅.trans (by norm_num)))))
      (fun q hq ↦ (unitNorm_near_le_of_values (𝔖 := 𝔖) hRM₁ hX hsc hUg (c := y)
        (q := (Cy + 1) * ϑ) (by positivity) (fun z hz ↦ (hyb z hz).1.trans (hys z hz)) hy₀ hx
        hq).trans (by linarith only [r₅, p₅]))
    rw [hnb' x, ← hF] at h₁
    have h₂ := h₁.add (hyb x hx)
    rw [sub_add_cancel] at h₂
    refine (isFormBoundAt_congr_form hX hsc (fun b hb ↦ (hy' b hb).1.symm) hx h₂).mono (le_of_eq ?_)
    rw [hCy]; ring
  -- the transformation
  obtain ⟨κ, hκ⟩ : ∃ κ : Site S.size → Mat, κ = 𝔨 (I.dataAt s) g (Form1.restrictOn (· ∈ 𝔖.Y)
    (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g)) := ⟨_, rfl⟩
  obtain ⟨hκl, hκb, -⟩ := hstep' hϑ₀ le_rfl hn
  rw [← hκ] at hκl hκb
  rw [← hΔ] at hκb
  obtain ⟨v, hv⟩ : ∃ v : Site S.size → Mat,
    v = 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  have hgauge (x : Site S.size) : 𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g x =
      expU ((h : ℂ) • (-Complex.I) • κ x) * g x *
        expU ((h : ℂ) • (-Complex.I) • v (bc 𝔖.D'.toDomSeq x)) := by
    rw [hκ, hv]; rfl
  have hvb (x : Site S.size) (hx : x ∈ 𝔖.Y) {m : ℝ} (hm : 0 ≤ m)
      (hxm : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq x → nb z ≤ m) :
      v (bc 𝔖.D'.toDomSeq x) ∈ G.lieC ∧ ‖v (bc 𝔖.D'.toDomSeq x)‖ ≤
        3 * CΛ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * m) := by
    have hwY := hcol.bc_mem hx
    have hρ : 0 ≤ 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x :=
      div_nonneg (𝔖.D'.spacingAt_pos x).le (𝔖.D.spacingAt_pos x).le
    obtain ⟨k₁, k₂, -⟩ := hΛ 𝔖 rfl hRM hcol he₁ ht (htϑ.trans (r₁.trans p₄)) hU
      (A := logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (K := I.move)
      (fun b hb ↦ hW.form_mem b (hYX hb)) (fun b hb ↦ hsrc.move_mem b (hYX hb))
      (fun z hz μ ↦ (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le z) (norm_nonneg _)).trans
        ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans
          ((hW.unitNorm_le z hz).trans (hτp.trans p₄))))
      (m := 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * m) (mul_nonneg hρ hm) (bc 𝔖.D'.toDomSeq x) hwY
      (fun z hz hzx μ ↦ by
        rw [(𝔖.spacingAt_bc x).2.2] at hzx
        have h₁ : 𝔖.D.spacingAt z * ‖I.move μ z‖ ≤ m := by
          refine (mul_norm_le_unitNorm (U := (U.extend 1).toConfig) (𝔖.D.spacingAt_pos z).le μ).trans ?_
          refine ((unitNorm_le_weightedUnitNorm (δ := ν.rate) hz).trans ?_).trans (hxm z hz hzx)
          rw [← hnb' z]; exact le_add_of_nonneg_right dataNorm_nonneg
        have e₁ : 𝔖.D.spacingAt z = 𝔖.D.spacingAt x := by
          rw [← (𝔖.spacingAt_bc z).1, hzx, (𝔖.spacingAt_bc x).1]
        have e₂ : 𝔖.D'.spacingAt z = 𝔖.D'.spacingAt x := by
          rw [← (𝔖.spacingAt_bc z).2.1, hzx, (𝔖.spacingAt_bc x).2.1]
        rw [e₁] at h₁
        rw [e₂]
        have h₂ := mul_le_mul_of_nonneg_left h₁ hρ
        have h₃ : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * (𝔖.D.spacingAt x * ‖I.move μ z‖) =
            𝔖.D'.spacingAt x * ‖I.move μ z‖ := by
          have := (𝔖.D.spacingAt_pos x).ne'
          field_simp
        rwa [h₃] at h₂)
    rw [hv]
    unfold stepPoint
    refine ⟨GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hst.gauge_mem _ hwY))
      ((G.lieCSubmodule hG).neg_mem k₁), ((hAd _ hwY _).2).trans ?_⟩
    rw [norm_neg]
    linarith only [k₂]
  have hexpm {Y : Mat} (hY : Y ∈ G.lieC) :
      expU ((h : ℂ) • (-Complex.I) • Y) ∈ G.complexified := by
    have h₁ : (h : ℂ) • (-Complex.I) • Y = Complex.I • ((-(h : ℂ)) • Y) := by module
    rw [h₁]
    exact expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem _ hY)
  have hcast : ((s + h : ℝ) : ℂ) = (s : ℂ) + (h : ℂ) := Complex.ofReal_add s h
  have hWs : 𝔖.flowConfig hG Z I ((s + h : ℝ) : ℂ)
      (𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g) = W' := by rw [hcast, hW']
  refine ⟨?_, ?_, ?_, fun x hx ↦ ?_, fun x hx m hxm ↦ ?_⟩
  · rw [hWs]
    intro b hb
    change W' b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • logForm I.config W' b.1 b.2) *
      I.config b.1 b.2
    rw [(hy' b hb).1]; exact (hy' b hb).2.1
  · rw [hWs]
    intro b hb
    rw [(hy' b hb).1]; exact (hy' b hb).2.2
  · rw [hWs]
    intro x hx
    rw [hnb' x]; exact hy'b x hx
  · rw [hgauge x]
    exact G.complexified.mul_mem (G.complexified.mul_mem (hexpm (hκl x)) (hst.gauge_mem x hx))
      (hexpm (hvb x hx hϑ₀.le fun z hz _ ↦ hn z hz).1)
  · rw [(𝔖.spacingAt_bc x).1, (𝔖.spacingAt_bc x).2.1]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
    have ha := 𝔖.D.spacingAt_pos x
    have hρ₀ : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (𝔖.D'.spacingAt_pos x).le ha.le
    have hρ₁ : ρ ≤ 1 := by rw [hρ]; exact (div_le_one ha).2 (𝔖.spacingAt_le x)
    have hxm' (z : Site S.size) (hz : z ∈ 𝔖.Y)
        (hzx : bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq x) : nb z ≤ m := by
      rw [← hnb' z]; exact hxm z hz hzx
    have hm₀ : 0 ≤ m := (hn₀ x).trans (hxm' x hx rfl)
    -- the bound for the smaller of `m` and `ϑ`
    obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = min m ϑ := ⟨_, rfl⟩
    have hm₁₀ : 0 ≤ m₁ := by rw [hm₁]; exact le_min hm₀ hϑ₀.le
    have hm₁m : m₁ ≤ m := by rw [hm₁]; exact min_le_left _ _
    have hm₁ϑ : m₁ ≤ ϑ := by rw [hm₁]; exact min_le_right _ _
    have hxm₁ (z : Site S.size) (hz : z ∈ 𝔖.Y)
        (hzx : bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq x) : nb z ≤ m₁ := by
      rw [hm₁]; exact le_min (hxm' z hz hzx) (hn z hz)
    have hρm : 0 ≤ ρ * m₁ := mul_nonneg hρ₀ hm₁₀
    have hρϑ : ρ * m₁ ≤ ϑ := (mul_le_of_le_one_left hm₁₀ hρ₁).trans hm₁ϑ
    have h₁ : ‖κ x‖ ≤ Cm * C₀ * (ρ * m₁) := by
      have h₂ := hκb x hx (C₀ * m₁ / 𝔖.D.spacingAt x) (by positivity) fun b hb hbx ↦ by
        have hbY := (mem_bondsIn.1 hb).1
        have e₁ : 𝔖.D.spacingAt b.2 = 𝔖.D.spacingAt x := by
          rw [← (𝔖.spacingAt_bc b.2).1, hbx, (𝔖.spacingAt_bc x).1]
        rw [le_div_iff₀' ha, ← e₁]
        exact (hΔa b.2 hbY b.1).trans (mul_le_mul_of_nonneg_left (hxm₁ b.2 hbY hbx) hC₀)
      refine h₂.trans_eq ?_
      rw [hρ]; ring
    have h₂ := (hvb x hx hm₁₀ hxm₁).2
    rw [← hρ] at h₂
    have hθ := hst.norm_gauge_sub_one_le x hx m₁ fun z hz hzx ↦ by rw [hnb' z]; exact hxm₁ z hz hzx
    rw [(𝔖.spacingAt_bc x).1, (𝔖.spacingAt_bc x).2.1, ← hρ] at hθ
    have hnI (Y : Mat) : ‖(h : ℂ) • (-Complex.I) • Y‖ = h * ‖Y‖ := by
      rw [norm_smul, norm_smul, hhn, norm_neg, Complex.norm_I, one_mul]
    have hcϑ : c * (ρ * m₁) ≤ 1 / 10 := by
      have h₃ := mul_le_mul_of_nonneg_left hρϑ hc₀
      linarith only [h₃, r₃, p₅]
    have hCm : 0 ≤ Cm * C₀ * (ρ * m₁) := by positivity
    have hCΛm : 0 ≤ CΛ * (ρ * m₁) := by positivity
    have hsum : 15 * (Cm * C₀ * (ρ * m₁) + CΛ * (ρ * m₁)) ≤ 1 / 10 := by
      rw [hc] at hcϑ; linarith only [hcϑ]
    have hκh : h * ‖κ x‖ ≤ h * (Cm * C₀ * (ρ * m₁)) := mul_le_mul_of_nonneg_left h₁ hh.le
    have hvh : h * ‖v (bc 𝔖.D'.toDomSeq x)‖ ≤ h * (3 * CΛ * (ρ * m₁)) :=
      mul_le_mul_of_nonneg_left h₂ hh.le
    have hκ₁ : h * (Cm * C₀ * (ρ * m₁)) ≤ Cm * C₀ * (ρ * m₁) := mul_le_of_le_one_left hCm hh₃
    have hv₁ : h * (CΛ * (ρ * m₁)) ≤ CΛ * (ρ * m₁) := mul_le_of_le_one_left hCΛm hh₃
    have hu : ‖(expU ((h : ℂ) • (-Complex.I) • κ x) : Mat) - 1‖ ≤ 2 * (h * (Cm * C₀ * (ρ * m₁))) := by
      refine (norm_expU_sub_one_le_two ?_).trans ?_
      · rw [hnI]; linarith only [hκh, hκ₁, hsum, hCΛm]
      · rw [hnI]; linarith only [hκh]
    have hAdv : ‖Ad (I.gauge x) ((h : ℂ) • (-Complex.I) • v (bc 𝔖.D'.toDomSeq x))‖ ≤
        6 * (h * (CΛ * (ρ * m₁))) := by
      refine (hI.isFlowBase.norm_Ad_le x hx _).1.trans ?_
      rw [hnI]; linarith only [hvh]
    have hw : ‖(expU (Ad (I.gauge x) ((h : ℂ) • (-Complex.I) • v (bc 𝔖.D'.toDomSeq x))) : Mat) - 1‖ ≤
        12 * (h * (CΛ * (ρ * m₁))) := by
      refine (norm_expU_sub_one_le_two ?_).trans ?_
      · linarith only [hAdv, hv₁, hsum, hCm]
      · linarith only [hAdv]
    have hT : c * s * ρ * m₁ ≤ 1 / 10 := by
      have h₃ := mul_le_mul_of_nonneg_right hs₁ (mul_nonneg hc₀ hρm)
      linarith only [h₃, hcϑ]
    have hfac : 𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (h : ℂ) (s : ℂ) g x * (I.gauge x)⁻¹ =
        expU ((h : ℂ) • (-Complex.I) • κ x) * (g x * (I.gauge x)⁻¹) *
          expU (Ad (I.gauge x) ((h : ℂ) • (-Complex.I) • v (bc 𝔖.D'.toDomSeq x))) := by
      rw [hgauge x, RelativeAverage.expU_Ad]
      group
    rw [hfac]
    have h₃ := norm_mul_mul_sub_one_le hu hθ hw hT (by linarith only [hv₁, hsum, hCm])
    rw [← hρ]
    refine h₃.trans ?_
    have h₄ : c * s * ρ * m₁ + 5 / 4 * (2 * (h * (Cm * C₀ * (ρ * m₁))) + 12 * (h * (CΛ * (ρ * m₁)))) ≤
        c * (s + h) * (ρ * m₁) := by
      rw [hc]
      linarith only [mul_nonneg hh.le hCm]
    refine h₄.trans ?_
    have h₅ : ρ * m₁ ≤ ρ * m := mul_le_mul_of_nonneg_left hm₁m hρ₀
    have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ c * (s + h))
    linarith only [h₆]

end CoreLean.WilsonLoop.LocalisedSetting
