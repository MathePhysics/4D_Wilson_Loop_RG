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
`g_n⁻² + e`: for the constant part the plaquettes of the real configuration at the distance of at
least `½ M R_{h+1} a_{h+1}` from `W_h` (Step 0) are a factor of the first order, and for `e` the
bound of `lem:treated-coupling` suffices.  The plaquettes which are not in `W⁺` cancel.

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

/-- The sum of the two parts of Step A: `T = L M R_{h+1}`, `s` is the size of the real fields, `e₃`
the decay, and `c₈ T⁴` the bound of the sum `S₁` over the layers. -/
private theorem stepA_sum_le {C₃ C₀ c₈ T β s τ E e₃ γ w₁ S₁ S : ℝ} (hC₃ : 0 ≤ C₃) (hC₀ : 1 ≤ C₀)
    (hc₈ : 0 ≤ c₈) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (he₃ : 0 ≤ e₃) (h₃ : e₃ ≤ E)
    (hsm : β + C₀ * s + τ + e₃ ≤ 3) (hγ : 0 ≤ γ) (hw₁ : 0 ≤ w₁) (hS₁ : S₁ ≤ c₈ * T ^ 4)
    (hS : 0 ≤ S) :
    γ * (C₃ * τ * (1 * T ^ 4 * (β + C₀ * s + τ + e₃) + e₃ * S₁)) +
        C₃ * τ * (w₁ * T ^ 4 * (β + C₀ * s + τ + e₃) + e₃ * S) ≤
      C₃ * (C₀ + c₈ + 3) * τ * (T ^ 4 * (γ * (β + s + τ + E) + w₁) + E * S) := by
  have hT : 0 ≤ T ^ 4 := by positivity
  have hE : 0 ≤ E := he₃.trans h₃
  obtain ⟨q, hq⟩ : ∃ q, q = β + s + τ + E := ⟨_, rfl⟩
  have hqE : E ≤ q := by linarith
  have a₁ : β + C₀ * s + τ + e₃ ≤ C₀ * q := by
    have h1 : 0 ≤ (C₀ - 1) * (β + τ + E) := mul_nonneg (by linarith) (by positivity)
    rw [hq]
    linarith
  have a₂ : e₃ * S₁ ≤ q * (c₈ * T ^ 4) := (mul_le_mul_of_nonneg_left hS₁ he₃).trans
    (mul_le_mul_of_nonneg_right (h₃.trans hqE) (by positivity))
  have b₁ : γ * (1 * T ^ 4 * (β + C₀ * s + τ + e₃) + e₃ * S₁) ≤
      γ * (T ^ 4 * (C₀ * q) + q * (c₈ * T ^ 4)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ a₂) hγ
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left a₁ hT
  have b₂ : w₁ * T ^ 4 * (β + C₀ * s + τ + e₃) + e₃ * S ≤ w₁ * T ^ 4 * 3 + E * S :=
    add_le_add (mul_le_mul_of_nonneg_left hsm (by positivity)) (mul_le_mul_of_nonneg_right h₃ hS)
  have hq₀ : 0 ≤ q := hE.trans hqE
  have c₁ : 0 ≤ γ * (T ^ 4 * q) := by positivity
  have c₂ : 0 ≤ (C₀ + c₈) * (w₁ * T ^ 4) := mul_nonneg (by linarith) (by positivity)
  have c₃ : 0 ≤ (C₀ + c₈ + 2) * (E * S) := mul_nonneg (by linarith) (by positivity)
  have key : γ * (T ^ 4 * (C₀ * q) + q * (c₈ * T ^ 4)) + (w₁ * T ^ 4 * 3 + E * S) ≤
      (C₀ + c₈ + 3) * (T ^ 4 * (γ * q + w₁) + E * S) := by linarith
  have h := mul_le_mul_of_nonneg_left ((add_le_add b₁ b₂).trans key) (mul_nonneg hC₃ hτ)
  rw [← hq]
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

`C₀ τ (T⁴ (γ (β + s + τ + e^{-δT}) + w₁) + e^{-δT} ∑_{j ≤ h} N_j λ_j w_j)`,

with the bound `τ` of Step 1 at the layer `h` (`labelRowBound` at `θ = L^{-N}`) and the size `s` of
the fields for `L^{-N}ε` in the place of `ε`.  So `β + s` is a `β_h` of the Core, and `τ` its `b_+`.
-/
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
        C₀ * labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ ((C.L : ℝ) ^ P.depth)⁻¹ *
          ((C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
            (γ * (β + Label.labelDataSize C P n δ (((C.L : ℝ) ^ P.depth)⁻¹ * ε) +
                labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ ((C.L : ℝ) ^ P.depth)⁻¹ +
              Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) + w₁) +
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
              ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P.toOperationParams X j) : ℝ) *
                oldLayerDecay C.L (P.oldOrder n) j * wl j) := by
  obtain ⟨C₁, ϱ₁, hC₁, H₁⟩ := hS.exists_isFirstStageMove hK
  obtain ⟨δ₃, C₃, ϱ₃, c₃, hδ₃, hC₃, hc₃, H₃⟩ :=
    hS.exists_norm_plaquetteActionOn_oldNbhd_weight_sub_le hK
  refine ⟨C₁, max ϱ₁ ϱ₃, hC₁, fun {eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄} hMc hϱ hc hb hc₁₀' hc₁₄
    hC₂₄ hbox Kd' Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₃⟩ := hϱ
  obtain ⟨Kc, a₁, δ₁, hKc, ha₁, hδ₁, H₁⟩ := H₁ hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨a₄, δ₄, C₄, ha₄, hδ₄, hC₄, H₄⟩ :=
    hS.exists_plaqDev_realLabelConfig_le hL28 hK hMc hc hb hQ
  obtain ⟨c₅, hc₅, -, H₅⟩ := hS.exists_lastStageData_pairReference_eq hL28 hK hMc hc hb
  have hδ : 0 < min δ₁ (min δ₃ δ₄) := by positivity
  have hCd' := Kd.Cd'_pos
  have ha₁v := K.a₁v_pos
  have hr₀ := hr.pos
  obtain ⟨c₂, hc₂e⟩ : ∃ c₂, c₂ = min c₃ 1 := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by rw [hc₂e]; positivity
  have hc₂₃ : c₂ ≤ c₃ := hc₂e ▸ min_le_left _ _
  have hc₂₁ : c₂ ≤ 1 := hc₂e ▸ min_le_right _ _
  obtain ⟨c₈, hc₈e⟩ : ∃ c₈ : ℝ, c₈ = 16 * 100 ^ 4 * (L : ℝ) ^ 8 := ⟨_, rfl⟩
  have hc₈ : 0 ≤ c₈ := by rw [hc₈e]; positivity
  refine ⟨Kc, min (min a₁ a₄) (min (c₃ / 2) (min (1 / 64) (min (r / 2) (K.a₁v / (2 * Kd.Cd'))))),
    min δ₁ (min δ₃ δ₄), C₃ * (C₄ + c₈ + 3), hKc, by positivity, hδ, by positivity,
    fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa₄⟩, haa₃, haa₅, haa₆, haa₇⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₇
  obtain ⟨c₁, cX₁, c, hc₁, hc₁', hc₁'', hcX₁, hc₀, H₁⟩ := H₁ a ha haa₁
  obtain ⟨c₆, cX₄, hc₆, -, hcX₄, H₄⟩ := H₄ a ha haa₄
  have hC₄₀ : 0 < C₄ := by linarith
  refine ⟨min c₁ (min c₅ c₆), min (min cX₁ cX₄) (c₂ / (2 * C₄)),
    min (min c (c₂ / 2)) (c₂ / (2 * C₁)), by positivity,
    (min_le_left _ _).trans hc₁', (min_le_left _ _).trans hc₁'', by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε rd hε hεrd h16 h5 hsize hsm R V F Z x B W hF hpt hx β hβ hβc
    hhalf 𝔠 ρ hρ hρrd h𝔠 w γ w₁ wl hγ hw₁ hwl hζ₁ hζ₂
  have hrd := hε.trans_le hεrd
  simp only [le_min_iff] at hsize hsm hβc
  obtain ⟨⟨hsize₁, hsize₄⟩, hsize₂⟩ := hsize
  obtain ⟨⟨hsm₁, -⟩, hsm₂⟩ := hsm
  have hmin : min c₁ (min c₅ c₆) ≤ min c₁ (min c₅ c₆) := le_rfl
  simp only [le_min_iff] at hmin
  obtain ⟨hm₁, hm₅, hm₆⟩ := hmin
  set δ := min δ₁ (min δ₃ δ₄) with hδdef
  have hδle : δ ≤ min δ₁ (min δ₃ δ₄) := le_rfl
  simp only [le_min_iff] at hδle
  obtain ⟨hδl₁, hδl₃, hδl₄⟩ := hδle
  have hF' : hX.IsRealFields hL 𝔫 rd V F x.1.toField B :=
    { hF with plaqSmallOn := hF.plaqSmallOn.mono hεrd }
  obtain ⟨hdata₀, hconf, hmove⟩ := H₁ hL h𝔫 h𝔱 hX hPa hrd (h16.trans (by linarith))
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
  have hτ₀ : 0 ≤ τ := labelRowBound_nonneg (by linarith) (by linarith) (by linarith) hrd.le hρ.le
    (norm_nonneg _) hθ₀.le
  have hτb := labelRowBound_le (C := C) (P := P.toOperationParams) (by linarith : 0 ≤ C₁)
    (by linarith : 0 ≤ C₂₄) hKc hrd hρ.le hρrd.le hx.le hθ₁
  rw [le_div_iff₀ (by positivity)] at hsm₂ hsc
  have hsn := C.spacing_pos n
  have hτe : C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) / C.spacing n * C.spacing (P.oldOrder n) +
      labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ 0 = τ := by
    rw [hτ, labelRowBound_eq_add (θ := θ), div_mul_eq_mul_div, mul_div_assoc,
      hX.spacing_oldOrder_div]
  have h2a : 0 ≤ 2 * a := by linarith
  have hτc : τ ≤ c₂ := by linarith
  have hεc : β + C₄ * s ≤ c₂ := by linarith
  have key {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₁ : ℝ} {wl : ℕ → ℝ} (hw₁ : 0 ≤ w₁)
      (hwl : ∀ j, 0 ≤ wl j) := H₃ hMc hϱ₃ h𝔫 h𝔱 h2a (by linarith) hpt.isRegularCentre hmove
    (by rw [hτe]; linarith) (by positivity : 0 ≤ β + C₄ * s) (by linarith)
    (fun p hp ↦ (hplaq p hp).trans (mul_le_mul_of_nonneg_right hs₄ (by positivity)))
    (ζ := ζ) (w₁ := w₁) (w := wl) hw₁ hwl
  -- the plaquettes off `W⁺` cancel, and in `W⁺` the configuration at the real averages has values
  -- in `G`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus := ⟨_, rfl⟩
  have hYX : Y ⊆ ℓ.componentSupport X := hY ▸ inter_subset_inter
    (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)) subset_rfl
  have hfam₀ : hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V)
      F.toComplex 0 (0, x) =
        hX.pairMinimiser hL 𝔫 Z 0 (hX.realLabelData hL 𝔫 W' B 0).toComplex := by
    rw [← hdata₀]
    rfl
  have hoff (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
      plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
          (hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
            (𝔠, x)) -
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
          (hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
            (0, x)) =
      plaquetteActionOn Y ζ (hX.complexLocalMinimiser hL 𝔫 0 (hX.stageCentre hL 𝔫 Z 0)
          (hX.labelDataFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
            (𝔠, x))) -
        plaquetteActionOn Y ζ
          ((hX.localMinimiser hL 𝔫 0 (hX.realLabelData hL 𝔫 W' B 0)).extend 1).toConfig := by
    have h := hS.plaquetteActionOn_oldNbhd_sub_eq hMc h𝔫 h2a (by linarith) (by linarith)
      (by linarith) hpt.isRegularCentre hmove ζ
    rw [← hY, ← hfam₀] at h
    refine h.trans (congrArg (_ - ·) (plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1)
      fun b hb ↦ ?_))
    rw [Config.gauge_one, hconf b (bondsIn_mono hYX hb),
      SupportField.toConfig_extend_of_mem _ (bondsIn_mono hYX hb)]
    rfl
  have key₂ := key (ζ := 1) zero_le_one (fun _ ↦ zero_le_one)
    (fun p _ _ ↦ by rw [Pi.one_apply, abs_one]) fun j _ p _ _ ↦ by rw [Pi.one_apply, abs_one]
  have key₃ := key hw₁ hwl hζ₁ hζ₂
  rw [hτe, ← hY, ← hoff, ← hT] at key₂ key₃
  rw [← hT]
  have hT₀ : 0 ≤ T := hT ▸ by positivity
  have hexp : Real.exp (-(δ₃ * T)) ≤ Real.exp (-(δ * T)) := by gcongr
  have hexp₁ : Real.exp (-(δ₃ * T)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hcount := hX.sum_card_oldLayerPoints_mul_decay_le
  rw [h𝔫.L_eq, ← hc₈e, ← h𝔫.L_eq, ← hT] at hcount
  rw [plaquetteActionOn_eq_mul_add _ w γ, plaquetteActionOn_eq_mul_add _ w γ, add_sub_add_comm,
    ← mul_sub]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ key₃) (stepA_sum_le hC₃ hC₄ hc₈ hβ hs₀
    hτ₀ (Real.exp_nonneg _) hexp (by linarith) hγ hw₁ hcount
    (sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (oldLayerDecay_nonneg _ _ _))
      (hwl j))))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ]
  simp only [mul_one] at key₂
  exact mul_le_mul_of_nonneg_left (key₂.trans_eq (by ring)) hγ

end CoreLean.WilsonLoop
