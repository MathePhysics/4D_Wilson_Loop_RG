module

public import CoreLean.WilsonLoop.Core.OldRegionLabelData
public import CoreLean.WilsonLoop.Core.OldRegionWeight
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexReal

/-!
# The action near the old region at the averages `e^{i𝔠}V` — `prop:wilson-local-complex`, Step A

For a small and old component the action of `c^{(0)}_X` on the plaquettes in `W_h^{∼3}`, with the
coupling function `g''(·)⁻²` as the weight, is compared at the averages `e^{i𝔠}V` and at `V`, with
the same real fields `B'`, `B_j` and `F`.  This is Step A of the proof of
`prop:wilson-local-complex` of the Core, for the actions of `c^{(0)}_X`.  The weight is
`g_n⁻² + e`: for the constant part the plaquettes of the real configuration outside `W_h^{∼1}`
(Step 0) are a factor of the first order, and for `e` the bound of `lem:treated-coupling` suffices.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le`.

## References

* Core, `prop:wilson-local-complex` (Steps 0, 1, A), `lem:treated-coupling`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The action with a weight `γ + e`. -/
private theorem plaquetteActionOn_eq_mul_add {m : ℕ} [NeZero m] (Y : Finset (Site m))
    (w : Site m × Fin 4 × Fin 4 → ℝ) (γ : ℝ) (U : Config N m) :
    plaquetteActionOn Y w U =
      γ * plaquetteActionOn Y 1 U + plaquetteActionOn Y (fun p ↦ w p - γ) U := by
  simp only [plaquetteActionOn, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  push_cast [Pi.one_apply]
  ring

/-- The sum of the two parts of Step A: `T = L M R_{h+1}`, `s` is the size of the real fields and
`e₂`, `e₃` are the two decays. -/
private theorem stepA_sum_le {C₂ C₃ C₀ T β s τ σ E e₂ e₃ γ w₁ S : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₀ : 1 ≤ C₀) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (h₂ : e₂ ≤ E)
    (h₃ : e₃ ≤ E) (hE : 0 ≤ E) (hγ : 0 ≤ γ) (hw₁ : 0 ≤ w₁) (hS : 0 ≤ S) :
    γ * (C₂ * T ^ 4 * ((β + C₀ * s + τ) * τ + e₂ * σ)) + C₃ * τ * (w₁ * T ^ 4 + e₃ * S) ≤
      (C₂ * C₀ + C₃) * (T ^ 4 * (γ * ((β + s + τ) * τ + E * σ) + w₁ * τ) + E * τ * S) := by
  have hT : 0 ≤ T ^ 4 := by positivity
  have h1 : (β + C₀ * s + τ) * τ + e₂ * σ ≤ C₀ * ((β + s + τ) * τ + E * σ) := by
    have a1 : e₂ * σ ≤ C₀ * (E * σ) :=
      (mul_le_mul_of_nonneg_right h₂ hσ).trans (le_mul_of_one_le_left (by positivity) hC₀)
    have a2 : β + C₀ * s + τ ≤ C₀ * (β + s + τ) := by nlinarith
    have a3 := mul_le_mul_of_nonneg_right a2 hτ
    linarith
  have h2 : γ * (C₂ * T ^ 4 * ((β + C₀ * s + τ) * τ + e₂ * σ)) ≤
      C₂ * C₀ * (T ^ 4 * (γ * ((β + s + τ) * τ + E * σ))) := by
    calc _ ≤ γ * (C₂ * T ^ 4 * (C₀ * ((β + s + τ) * τ + E * σ))) := by gcongr
      _ = _ := by ring
  have h3 : C₃ * τ * (w₁ * T ^ 4 + e₃ * S) ≤ C₃ * (T ^ 4 * (w₁ * τ) + E * τ * S) := by
    calc _ ≤ C₃ * τ * (w₁ * T ^ 4 + E * S) := by gcongr
      _ = _ := by ring
  have hX : 0 ≤ T ^ 4 * (γ * ((β + s + τ) * τ + E * σ)) := by positivity
  have hY : 0 ≤ T ^ 4 * (w₁ * τ) + E * τ * S := by positivity
  have h4 := mul_nonneg hC₃ hX
  have h5 := mul_nonneg (mul_nonneg hC₂ (zero_le_one.trans hC₀)) hY
  linarith

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

omit [CompactSpace G.carrier] [NeZero N] in
/-- The size of the real fields increases with `ε`. -/
theorem Label.labelDataSize_mono_eps {C : CubeSystem} {P : ROperationParams} {n : ℕ}
    {δ ε ε' : ℝ} (h : ε ≤ ε') : labelDataSize C P n δ ε ≤ labelDataSize C P n δ ε' := by
  unfold labelDataSize
  gcongr

omit [CompactSpace G.carrier] [NeZero N] in
/-- The size of the real fields is nonnegative. -/
theorem Label.labelDataSize_nonneg {C : CubeSystem} {P : ROperationParams} {n : ℕ}
    {δ ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ labelDataSize C P n δ ε := by
  have h₁ := (P.δ'_pos n).le
  have h₂ := P.aStar_pos
  have h₃ : 0 ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  unfold labelDataSize
  positivity

omit [CompactSpace G.carrier] [NeZero N] in
/-- `a_h/a_n = L^{-N}` for the old order `h = n - N`. -/
theorem Label.IsSmallOld.spacing_oldOrder_div {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    C.spacing (P.oldOrder n) / C.spacing n = ((C.L : ℝ) ^ P.depth)⁻¹ := by
  have h : ((P.oldOrder n : ℕ) : ℤ) - n = -(P.depth : ℤ) := by
    have := hX.isActive.depth_lt
    unfold OperationParams.oldOrder
    omega
  rw [Scales.spacing_div_spacing, h, zpow_neg, zpow_natCast]

/-- **The action near the old region at the averages `e^{i𝔠}V`** (Core, `prop:wilson-local-complex`,
Step A, for the actions of `c^{(0)}_X`).  There are `C₁ ≥ 1` and `ϱ`, depending on the numbers `K`
and `Kd` only.  For the constants of the box at a block size `M_c ≥ ϱ` and numbers `Kd'`, `Q` with
`lem:two-minimisers`(ii), there are `K_⋄ ≥ 1`, `a₀ > 0`, `δ > 0` and `C₀ ≥ 0`, and for every
`a_⋆ ≤ a₀` numbers `c₁₀'', c_X, c > 0`, chosen before the lattice, the label and the fields, with
the following property.  Let `r_⋄` satisfy `eq:box-general-smallness` with `c₁₀''` and
`K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c`, let the plaquettes of `V` in `X` be at most `ε ≤ r_⋄`, let `(B', gB)`
be a real point with `‖(B', gB)‖_∞ < r_⋄` and the bounds of `lem:label-data-real`, of a size
(`labelDataSize`) of at most `c_X`, let the test `f_{h,1/2}(F)` be at most `β ≤ c`, and let
`‖𝔠‖_∞ ≤ ρ < r_⋄`.  Let `w` be a weight which differs from a constant `γ ≥ 0` by at most `w₁` at the
plaquettes based outside `W_h` and by at most `w_j` at those based in the layer `j ≤ h` of `W_h`.
Then the change of the action with the weight `w` on the plaquettes in `W_h^{∼3}` is, with
`T = L M R_{h+1}`, at most

`C₀ (T⁴ (γ ((β + s + τ) τ + e^{-δT} σ) + w₁ τ) + e^{-δT} τ ∑_{j ≤ h} N_j λ_j w_j)`,

with the bound `τ` of Step 1 at the layer `h` (`labelRowBound` at `θ = L^{-N}`), that `σ` at the
layer `n` (`θ = 1`), and the size `s` of the fields for `L^{-N}ε` in the place of `ε`. So `β + s` is
a `β_h` of the Core.

The term `γ T⁴ e^{-δT} σ` has the bound `b_+` of the rows at the layer `n`, without the factor
`L^{-N}`. The Core has `ω b_+` there, with `b_+` at the layer `h`. With the factor `e^{-δT}` it is
still one of the exponentially small terms `ω'` of `η_c`. -/
theorem HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc a₀ δ C₀ : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ {ε rd : ℝ}, 0 < ε → ε ≤ rd → (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀'' →
      (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀'' → Label.labelDataSize C P n δ rd ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {x : hX.OrderCoordinates hL hG}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {W : Data G C.toScales},
      hX.IsRealFields hL 𝔫 ε V F x.1.toField B →
      hX.IsRealPoint hL 𝔫 Kd (2 * a) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex Z x B
        W → ‖x‖ < rd →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ c → ℓ.boxHalfTest P X 𝔫 F ≤ ENNReal.ofReal β →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, 0 < ρ → ρ < rd → ‖𝔠‖ ≤ ρ →
      ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {γ w₁ : ℝ} {wl : ℕ → ℝ}, 0 ≤ γ → 0 ≤ w₁ →
      (∀ j, 0 ≤ wl j) →
      (∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3), p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
        |w p - γ| ≤ w₁) →
      (∀ j ≤ P.oldOrder n, ∀ p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3),
        p.1 ∈ ℓ.oldLayer P.toOperationParams X j → |w p - γ| ≤ wl j) →
      ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) w
            (hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
              (𝔠, x)) -
          plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) w
            (hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
              (0, x))‖ ≤
        C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
            (γ * ((β + Label.labelDataSize C P n δ (((C.L : ℝ) ^ P.depth)⁻¹ * ε) +
                labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ ((C.L : ℝ) ^ P.depth)⁻¹) *
              labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ ((C.L : ℝ) ^ P.depth)⁻¹ +
              Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
                labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ 1) +
              w₁ * labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ ((C.L : ℝ) ^ P.depth)⁻¹) +
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
            labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ ((C.L : ℝ) ^ P.depth)⁻¹ *
              ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P.toOperationParams X j) : ℝ) *
                oldLayerDecay C.L (P.oldOrder n) j * wl j) := by
  obtain ⟨C₁, ϱ₁, hC₁, H₁⟩ := hS.exists_isFirstStageMove hK
  obtain ⟨δ₂, C₂, ϱ₂, c₂, hδ₂, hC₂, hc₂, H₂⟩ := hS.exists_norm_plaquetteActionOn_oldNbhd_sub_le hK
  obtain ⟨δ₃, C₃, ϱ₃, c₃, hδ₃, hC₃, hc₃, H₃⟩ :=
    hS.exists_norm_plaquetteActionOn_oldNbhd_weight_sub_le hK
  refine ⟨C₁, max ϱ₁ (max ϱ₂ ϱ₃), hC₁, fun {eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄} hMc hϱ hc hb hc₁₀' hc₁₄
    hC₂₄ hbox Kd' Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hϱ₃⟩ := hϱ
  obtain ⟨Kc, a₁, δ₁, hKc, ha₁, hδ₁, H₁⟩ := H₁ hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨a₄, δ₄, C₄, ha₄, hδ₄, hC₄, H₄⟩ :=
    hS.exists_plaqDev_realLabelConfig_le hL28 hK hMc hc hb hQ
  obtain ⟨c₅, hc₅, -, H₅⟩ := hS.exists_lastStageData_pairReference_eq hL28 hK hMc hc hb
  have hδ : 0 < min (min δ₁ δ₂) (min δ₃ δ₄) := by positivity
  refine ⟨Kc, min (min a₁ a₄) (min (c₂ / 2) (c₃ / 2)), min (min δ₁ δ₂) (min δ₃ δ₄), C₂ * C₄ + C₃,
    hKc, by positivity, hδ, by positivity, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa₄⟩, haa₂, haa₃⟩ := haa
  obtain ⟨c₁, cX₁, c, hc₁, hc₁', hc₁'', hcX₁, hc₀, H₁⟩ := H₁ a ha haa₁
  obtain ⟨c₆, cX₄, hc₆, -, hcX₄, H₄⟩ := H₄ a ha haa₄
  have hC₄₀ : 0 < C₄ := by linarith
  refine ⟨min c₁ (min c₅ c₆), min (min cX₁ cX₄) (c₂ / (2 * C₄)),
    min (min c (c₂ / 2)) (min (c₂ / (2 * C₁)) (c₃ / (2 * C₁))), by positivity,
    (min_le_left _ _).trans hc₁', (min_le_left _ _).trans hc₁'', by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε rd hε hεrd h16 h5 hsize hsm R V F Z x B W hF hpt hx β hβ hβc
    hhalf 𝔠 ρ hρ hρrd h𝔠 w γ w₁ wl hγ hw₁ hwl hζ₁ hζ₂
  have hrd := hε.trans_le hεrd
  simp only [le_min_iff] at hsize hsm hβc
  obtain ⟨⟨hsize₁, hsize₄⟩, hsize₂⟩ := hsize
  obtain ⟨⟨hsm₁, -⟩, hsm₂, hsm₃⟩ := hsm
  have hmin : min c₁ (min c₅ c₆) ≤ min c₁ (min c₅ c₆) := le_rfl
  simp only [le_min_iff] at hmin
  obtain ⟨hm₁, hm₅, hm₆⟩ := hmin
  set δ := min (min δ₁ δ₂) (min δ₃ δ₄) with hδdef
  have hδle : δ ≤ min (min δ₁ δ₂) (min δ₃ δ₄) := le_rfl
  simp only [le_min_iff] at hδle
  obtain ⟨⟨hδl₁, hδl₂⟩, hδl₃, hδl₄⟩ := hδle
  have hF' : hX.IsRealFields hL 𝔫 rd V F x.1.toField B :=
    { hF with plaqSmallOn := hF.plaqSmallOn.mono hεrd }
  obtain ⟨hconf, hmove⟩ := H₁ hL h𝔫 h𝔱 hX hPa hrd (h16.trans (by linarith))
    (h5.trans (by linarith)) ((Label.labelDataSize_antitone hδl₁).trans hsize₁) hsm₁ hF' hpt hx
  obtain ⟨t, hmove⟩ := hmove hρ hρrd h𝔠
  -- the plaquettes of the real configuration
  obtain ⟨W', hW', H₄⟩ := H₄ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    ((mul_le_mul_of_nonneg_left hεrd (by positivity)).trans (h16.trans (by linarith)))
    ((mul_le_mul_of_nonneg_left hεrd (by positivity)).trans (h5.trans (by linarith)))
    (((Label.labelDataSize_antitone hδl₄).trans (Label.labelDataSize_mono_eps hεrd)).trans hsize₄)
    R V F _ B hF
  obtain rfl : W' = W := Data.toComplex_injective ((hW'.trans (H₅ hL h𝔫 h𝔱 hX hε hεrd
    (h16.trans (by linarith)) (h5.trans (by linarith)) hF.plaqSmallOn R _ _)).trans
      hpt.data_eq.symm)
  have hplaq := (H₄ (P.δ' n) P.δ' (P.δ'_pos n).le le_rfl (fun i hi b hb ↦ (hF.box i hi b hb).2)
    hF.norm_coord_le (fun _ _ _ ↦ le_rfl) 0 (P.oldOrder_le n)).1 β hβ hhalf
  have hθ₀ : (0 : ℝ) < ((C.L : ℝ) ^ P.depth)⁻¹ := by
    have : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    positivity
  have hθ₁ : ((C.L : ℝ) ^ P.depth)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hsz : β + C₄ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε + P.δ' n +
      P.aStar * Real.exp (-(δ₄ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
        ∑ j ∈ Ico (P.oldOrder n + 0) n, P.δ' j) =
      β + C₄ * Label.labelDataSize C P n δ₄ (((C.L : ℝ) ^ P.depth)⁻¹ * ε) := by
    rw [Label.labelDataSize, mul_assoc, add_zero]
  rw [hsz] at hplaq
  set s := Label.labelDataSize C P n δ (((C.L : ℝ) ^ P.depth)⁻¹ * ε)
  have hs₀ : 0 ≤ s := Label.labelDataSize_nonneg (by positivity)
  have hs₄ : β + C₄ * Label.labelDataSize C P n δ₄ (((C.L : ℝ) ^ P.depth)⁻¹ * ε) ≤ β + C₄ * s := by
    gcongr
    exact Label.labelDataSize_antitone hδl₄
  have hsc : s ≤ c₂ / (2 * C₄) := (Label.labelDataSize_mono_eps
    ((mul_le_of_le_one_left hε.le hθ₁).trans hεrd)).trans hsize₂
  -- the numbers of the move
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  set θ := ((C.L : ℝ) ^ P.depth)⁻¹
  set τ := labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ θ with hτ
  set σ := labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ 1 with hσ
  have hτ₀ : 0 ≤ τ := labelRowBound_nonneg (by linarith) (by linarith) (by linarith) hrd.le hρ.le
    (norm_nonneg _) hθ₀.le
  have hσ₀ : 0 ≤ σ := labelRowBound_nonneg (by linarith) (by linarith) (by linarith) hrd.le hρ.le
    (norm_nonneg _) zero_le_one
  have hτb := labelRowBound_le (C := C) (P := P.toOperationParams) (by linarith : 0 ≤ C₁)
    (by linarith : 0 ≤ C₂₄) hKc hrd hρ.le hρrd.le hx.le hθ₁
  rw [le_div_iff₀ (by positivity)] at hsm₂ hsm₃ hsc
  have hsn := C.spacing_pos n
  have hτe : C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) / C.spacing n * C.spacing (P.oldOrder n) +
      labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ 0 = τ := by
    rw [hτ, labelRowBound_eq_add (θ := θ), div_mul_eq_mul_div, mul_div_assoc,
      hX.spacing_oldOrder_div]
  have hσe : C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) / C.spacing n * C.spacing n +
      labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ 0 = σ := by
    rw [hσ, labelRowBound_eq_add (θ := 1), mul_one, div_mul_cancel₀ _ hsn.ne']
  have h2a : 0 ≤ 2 * a := by linarith
  have key₂ := H₂ hMc hϱ₂ h𝔫 h𝔱 h2a (by linarith) hpt.isRegularCentre hmove
    (by positivity : 0 ≤ β + C₄ * s) (by linarith)
    (fun p hp ↦ (hplaq p hp).trans (mul_le_mul_of_nonneg_right hs₄ (by positivity)))
    (by rw [hτe]; linarith)
  have key₃ := H₃ hMc hϱ₃ h𝔫 h𝔱 h2a (by linarith) hpt.isRegularCentre hmove
    (by rw [hτe]; linarith) hw₁ hwl hζ₁ hζ₂
  rw [hτe] at key₂ key₃
  rw [hσe] at key₂
  -- the configuration at the real averages
  have hact (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
      plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
          (hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
            (0, x)) =
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
          ((hX.localMinimiser hL 𝔫 0 (hX.realLabelData hL 𝔫 W' B 0)).extend 1).toConfig := by
    refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) fun b hb ↦ ?_
    have hbX := bondsIn_mono (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)) hb
    rw [Config.gauge_one, hconf b hbX, SupportField.toConfig_extend_of_mem _ hbX]
    rfl
  have hfam : hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V)
      F.toComplex 0 (𝔠, x) = hX.complexLocalMinimiser hL 𝔫 0 (hX.stageCentre hL 𝔫 Z 0)
        (hX.labelDataFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
          (𝔠, x)) := rfl
  rw [← hact, ← hfam, ← hT] at key₂ key₃
  rw [← hT]
  have hT₀ : 0 ≤ T := hT ▸ by positivity
  have hexp {δ' : ℝ} (h : δ ≤ δ') : Real.exp (-(δ' * T)) ≤ Real.exp (-(δ * T)) := by gcongr
  rw [plaquetteActionOn_eq_mul_add _ w γ, plaquetteActionOn_eq_mul_add _ w γ, add_sub_add_comm,
    ← mul_sub]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ key₃) (stepA_sum_le hC₂ hC₃ hC₄ hβ hs₀
    hτ₀ hσ₀ (hexp hδl₂) (hexp hδl₃) (Real.exp_nonneg _) hγ hw₁
    (sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (oldLayerDecay_nonneg _ _ _))
      (hwl j))))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left key₂ hγ

end CoreLean.WilsonLoop
