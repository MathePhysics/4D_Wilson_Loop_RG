module

public import CoreLean.WilsonLoop.Core.LumpedActionCollar
public import CoreLean.WilsonLoop.Core.LumpedActionWeights
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexStationary

/-!
# The first order of the lumped action away from the old region

In Step B, (B1) of the proof of `prop:wilson-local-complex` of the Core the first order in the
fields `x = (B', (g_jB_j)_j)` of the action with the weight `g''(·)⁻²χ'_hχ_in` is written as

`g_n⁻² ∑_{p ⊆ X} f'_p - g_n⁻² ∑_{p ⊆ Y_h} f'_p - g_n⁻² ∑_p (1 - χ_in(p)) f'_p`
`+ ∑_p e(p)χ'_h(p)χ_in(p) f'_p`

for the directions `B_j` and those `B'` away from `W_h^{∼2}`, and directly for the directions `B'`
near `W_h^{∼2}`.  The Core has no factor `χ_in`: the plaquettes with `χ_in = 0`, in the outer
collar of `X`, are estimated by `HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le`.
Here the parts (i) and (iii)–(v) are put together: what remains is the first order
of the action on all the plaquettes of `X` in the directions `B'` away from `W_h^{∼2}`, which is
part (ii).

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_mul_le`:
  the weight `γχ'_hη` with any factor `|η| ≤ 1`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_le`: the
  weight `γχ'_h` of the Core, with the count of all the sites of `X`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_inner_le`:
  the weight `γχ'_hχ_in`, with a count which is bounded in `n`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)).
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The first order of the action away from the old region** (Core, `prop:wilson-local-complex`,
Step B, (B1), the sum of (i) and (iii)–(v)), with a factor `η` of the weight.  The constants and the
setting are those of `HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_weight_le`.  Let
`g ≥ 0`, and let `γ` be a function of the sites with `|γ - g| ≤ w₁` on `X ∖ W_h`.  Let `|η| ≤ 1` on
the plaquettes of `X`, and let `𝒯` contain the base points of those with `η ≠ 0` which are not in
`Y_h`.  Let `B'_1` vanish at the bonds of `𝐁_0` at a distance of more than `½σ` from `W_h^{∼2}`, and
`B'_2` at those within less than `½σ`.  At every average `e^{i𝔠}V` with `‖𝔠‖_∞ ≤ ρ_c`, the
derivative at `0` of the action with the weight `γχ'_hη` in the direction
`(B'_1 + B'_2, (g_jB_j)_j)` is at most the sum of

* `g |∑_{p ⊆ X} f'_p|` for the direction `(B'_2, 0)`;
* `C₀g𝒩ˢe^{-δT}‖B'_1‖`, with `𝒩ˢ` the number of the sites of `𝒯` in the units of their layers;
* `C₀gT⁴(M⁷L^{-2N}ε₀ + C₂₄M⁷ρ_cL^{-N} + e^{-δT})‖(B'_2, (g_jB_j)_j)‖`;
* that of the action with the weight `gχ'_h(1 - η)` in the direction `(B'_2, (g_jB_j)_j)`;
* `(2S/r_⋄)‖(B'_1 + B'_2, (g_jB_j)_j)‖`, with the number `S` for `w₁` and the sites of `𝒯`.

In the Core `γ = g''(·)⁻²`, `g = g_n⁻²` and `w₁ = (N + 1)β_max`; the first term is estimated in part
(ii) of (B1).  The Core has `η = 1`
(`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_le`); for `η = χ_in` see
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_inner_le`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_mul_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc CX C₀ a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε → hX.IsRealFields hL 𝔫 ε₀ V F 0 (fun _ _ ↦ 0) →
      Label.labelDataSize C P n δ ε ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ < rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      ∀ {γ : Site C.size → ℝ} {g w₁ : ℝ}, 0 ≤ g → 0 ≤ w₁ →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x - g| ≤ w₁) →
      ∀ {η : Site C.size × Fin 4 × Fin 4 → ℝ} {T : Finset (Site C.size)},
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |η p| ≤ 1) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) → η p ≠ 0 → p.1 ∈ T) →
      ∀ {B₁ B₂ : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₁.toField i b ≠ 0 →
        ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₂.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ∀ (B : (j : Finset.Ico (P.oldOrder n) n) →
        (ℓ.stageCoordinateSets P.toOperationParams X j (Finset.mem_Ico.mp j.2).2).starBonds →
          LieSpace hG)
        {A : ℓ.ComplexStageCoordinates P.toOperationParams X hG},
      A = (fun j b ↦ LieSpace.toLieC hG (B j b)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex (ℓ.farWeight P.toOperationParams X γ * η) (𝔠, x)) 0
            (B₁ + B₂, A)‖ ≤
        g * ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex 1 (𝔠, x)) 0 (B₂, 0)‖ +
        C₀ * g * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * ‖B₁‖ +
        C₀ * g * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
          ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε₀ +
            C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) *
              ‖((B₂, A) : hX.OrderCoordinates hL hG)‖ +
        ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex (ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * (1 - η)) (𝔠, x)) 0
            (B₂, A)‖ +
        2 * hX.lumpedActionBoundOn hL 𝔫 T
          Kd.B₆ C₂₄ Kc CX δ ε rd w₁ / rd * ‖((B₁ + B₂, A) : hX.OrderCoordinates hL hG)‖ := by
  obtain ⟨ϱ, H₁⟩ := hS.exists_norm_fderiv_lumpedAction_weight_le hL28 hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨Kc₁, CX, C₀, a₁, δ, hKc₁, hCX, hC₀, ha₁, hδ, H₁⟩ :=
    H₁ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨Kc₂, a₂, hKc₂, ha₂, H₂⟩ :=
    hS.exists_hasFDerivAt_lumpedAction_stage hMc hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₃, a₃, hKc₃, ha₃, H₃⟩ := hS.exists_analyticOnNhd_lumpedAction hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨max Kc₁ (max Kc₂ Kc₃), CX, C₀, min a₁ (min (a₂ / 2) (a₃ / 2)), δ,
    hKc₁.trans (le_max_left _ _), hCX, hC₀, by positivity, hδ, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₁, haa₂, haa₃⟩ := haa
  obtain ⟨d₁, cX, c₁, hd₁, hd₁', hd₁'', hcX, hc₁, H₁⟩ := H₁ a ha haa₁
  obtain ⟨c₂, hc₂, H₂⟩ := H₂ a ha (by linarith)
  obtain ⟨c₃, hc₃, H₃⟩ := H₃ a ha (by linarith)
  have hC₂₄₀ : 0 < C₂₄ := by linarith
  refine ⟨d₁, min cX (min c₂ c₃ / C₂₄), min c₁ (min c₂ c₃), hd₁, hd₁', hd₁'', by positivity,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε ε₀ hε₀ hεε hF hsize hsm ρ hρ hρrd 𝔠 h𝔠
    γ g w₁ hg hw₁ hγ η T hη hT B₁ B₂ hB₁ hB₂ B A hA
  simp only [le_min_iff] at hsm
  obtain ⟨hsm₁, hsm₂, hsm₃⟩ := hsm
  obtain ⟨hsize, hsM⟩ := le_min_iff.1 hsize
  have hM₇ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ min c₂ c₃ := by
    rw [mul_assoc, ← le_div_iff₀' hC₂₄₀]
    exact (Label.le_of_labelDataSize_le hZ.pos.le hsM).1
  have hZ' := hZ.mono hd₁''
  have hκ {K' c' : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ max Kc₁ (max Kc₂ Kc₃))
      (h : max Kc₁ (max Kc₂ Kc₃) ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c') :
      K' ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c' := le_trans (by gcongr) h
  have hbd {γ' : Site C.size → ℝ} {w : ℝ} (hw : 0 ≤ w) := H₁ h𝔫 h𝔱 hPa hZ hrd hrdε hε₀ hεε hF hsize
    (hκ hKc₁ (le_max_left _ _) hsm₁) hρ hρrd h𝔠 (γ := γ') hw
  -- the derivatives of the action as functions of the weight
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Site C.size × Fin 4 × Fin 4 → ℝ) → hX.OrderCoordinates hL hG → ℂ,
    Φ = fun ζ x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex ζ
      (𝔠, x) := ⟨_, rfl⟩
  have hdiff (ζ) : DifferentiableAt ℂ (Φ ζ) 0 := by
    rw [hΦ]
    exact (H₃ hL h𝔫 h𝔱 hX hrd hrdε hZ'.pow_sixteen hZ'.pow_five
      (hM₇.trans (min_le_right _ _))
      (hκ hKc₃ ((le_max_right _ _).trans (le_max_right _ _)) hsm₃) hZ'.plaqSmallOn hZ'.data_eq
      hZ'.coord_eq hZ'.isRegularCentre ζ (𝔠, 0)
      ⟨mem_ball_zero_iff.2 (h𝔠.trans_lt hρrd), mem_ball_self hrd⟩).differentiableAt.comp 0
        ((differentiableAt_const 𝔠).prodMk differentiableAt_id)
  have hsub (ζ ζ') : fderiv ℂ (Φ (ζ - ζ')) 0 = fderiv ℂ (Φ ζ) 0 - fderiv ℂ (Φ ζ') 0 := by
    rw [← fderiv_sub (hdiff ζ) (hdiff ζ')]
    simp only [hΦ, hX.lumpedAction_sub_weight]
    rfl
  have hconst : fderiv ℂ (Φ fun _ ↦ g) 0 = (g : ℂ) • fderiv ℂ (Φ 1) 0 := by
    rw [← fderiv_const_smul (hdiff 1), show (fun _ ↦ g) = g • (1 : Site C.size × Fin 4 × Fin 4 → ℝ)
      from funext fun _ ↦ (mul_one g).symm]
    simp only [hΦ, hX.lumpedAction_smul_weight]
    rfl
  -- (i)
  have hone : fderiv ℂ (Φ 1) 0 (0, A) = 0 := by
    have h := H₂ hL h𝔫 h𝔱 hX hrd hrdε hZ'.pow_sixteen hZ'.pow_five
      (hM₇.trans (min_le_left _ _)) hZ'.plaqSmallOn hZ'.data_eq
      hZ'.coord_eq hZ'.isRegularCentre
      (hκ hKc₂ ((le_max_left _ _).trans (le_max_right _ _)) hsm₂) (h𝔠.trans hρrd.le)
      (norm_zero.trans_le hrd.le : ‖(0 : hX.BoxCoordinates hL hG)‖ ≤ rd)
    have h' := (hdiff 1).hasFDerivAt.comp (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG)
      (hasFDerivAt_prodMk_right (0 : hX.BoxCoordinates hL hG) 0)
    rw [hΦ] at h' ⊢
    exact congrArg (· A) (h'.unique h)
  have hγ' : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
      |g - γ x| ≤ w₁ := fun x hx hxW ↦ (abs_sub_comm _ _).trans_le (hγ x hx hxW)
  have h₃ := (hbd (γ' := fun _ ↦ g) hg).1 (fun _ _ _ ↦ (abs_of_nonneg hg).le) hη hT hB₁
  have h₄ := (hbd (γ' := fun _ ↦ g) hg).2.1 (fun _ _ ↦ (abs_of_nonneg hg).le) hB₂ B
    (x := (B₂, A)) (by rw [hA])
  have h₅ := (hbd (γ' := fun x ↦ g - γ x) hw₁).2.2 hγ' hη hT
  -- the sum
  have hfar₁ : ℓ.farWeight P.toOperationParams X γ * η =
      ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * η -
        ℓ.farWeight P.toOperationParams X (fun x ↦ g - γ x) * η := by
    funext p
    simp only [Label.farWeight, Pi.sub_apply, Pi.mul_apply]
    split_ifs <;> ring
  have hfar₂ : ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * η =
      (fun _ ↦ g) - ℓ.nearWeight P.toOperationParams X (fun _ ↦ g) -
        ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * (1 - η) := by
    funext p
    simp only [Label.farWeight, Label.nearWeight, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
    split_ifs <;> ring
  have hx : ((B₂, A) : hX.OrderCoordinates hL hG) = (B₂, 0) + (0, A) := by simp
  have hxx : ((B₁ + B₂, A) : hX.OrderCoordinates hL hG) = (B₁, 0) + (B₂, A) := by simp
  have hsum : fderiv ℂ (Φ (ℓ.farWeight P.toOperationParams X γ * η)) 0 (B₁ + B₂, A) =
      (g : ℂ) * fderiv ℂ (Φ 1) 0 (B₂, 0) +
        fderiv ℂ (Φ (ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * η)) 0 (B₁, 0) -
        fderiv ℂ (Φ (ℓ.nearWeight P.toOperationParams X fun _ ↦ g)) 0 (B₂, A) -
        fderiv ℂ (Φ (ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * (1 - η))) 0 (B₂, A) -
        fderiv ℂ (Φ (ℓ.farWeight P.toOperationParams X (fun x ↦ g - γ x) * η)) 0
          (B₁ + B₂, A) := by
    have h₆ : fderiv ℂ (Φ (ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * η)) 0 (B₂, A) =
        (g : ℂ) * fderiv ℂ (Φ 1) 0 (B₂, 0) -
          fderiv ℂ (Φ (ℓ.nearWeight P.toOperationParams X fun _ ↦ g)) 0 (B₂, A) -
          fderiv ℂ (Φ (ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * (1 - η))) 0 (B₂, A) := by
      rw [hfar₂, hsub, hsub, hconst, sub_apply, sub_apply, smul_apply, smul_eq_mul]
      nth_rewrite 1 [hx]
      rw [map_add, hone, add_zero]
    rw [hfar₁, hsub, sub_apply]
    nth_rewrite 1 [hxx]
    rw [map_add, h₆]
    ring
  rw [hΦ] at hsum
  rw [hsum]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add_left
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h₃)) h₄)) _))
      ((ContinuousLinearMap.le_of_opNorm_le _ h₅ _).trans ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg]
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hX.lumpedActionBoundOn_mono hL 𝔫 _ Kd.B₆_nonneg hC₂₄₀.le
        (zero_le_one.trans hKc₁) (le_max_left _ _) (zero_le_one.trans hCX) le_rfl hZ.pos.le
        hrd.le hw₁)
      zero_le_two) hrd.le) (norm_nonneg _)

/-- **The first order of the action away from the old region, on all the plaquettes of `X`** (Core,
`prop:wilson-local-complex`, Step B, (B1), the sum of (i) and (iii)–(v)): the case `η = 1`, `𝒯 = X`
of `HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_mul_le`, with the weight
`γχ'_h` of the Core.

The number `𝒩ˢ_X`, also in `S`, counts all the sites of `X` in the units of their layers and is at
least `(M L^n)³` (`Label.IsSmallOld.pow_three_le_scaledSiteCount`).  The estimate which is uniform
in `n` is `HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_inner_le`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc CX C₀ a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε → hX.IsRealFields hL 𝔫 ε₀ V F 0 (fun _ _ ↦ 0) →
      Label.labelDataSize C P n δ ε ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ < rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      ∀ {γ : Site C.size → ℝ} {g w₁ : ℝ}, 0 ≤ g → 0 ≤ w₁ →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x - g| ≤ w₁) →
      ∀ {B₁ B₂ : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₁.toField i b ≠ 0 →
        ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₂.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ∀ (B : (j : Finset.Ico (P.oldOrder n) n) →
        (ℓ.stageCoordinateSets P.toOperationParams X j (Finset.mem_Ico.mp j.2).2).starBonds →
          LieSpace hG)
        {A : ℓ.ComplexStageCoordinates P.toOperationParams X hG},
      A = (fun j b ↦ LieSpace.toLieC hG (B j b)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex (ℓ.farWeight P.toOperationParams X γ) (𝔠, x)) 0 (B₁ + B₂, A)‖ ≤
        g * ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex 1 (𝔠, x)) 0 (B₂, 0)‖ +
        C₀ * g * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount ((C.pi n ℓ.ord_le).unionSites X) *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * ‖B₁‖ +
        C₀ * g * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
          ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε₀ +
            C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) *
              ‖((B₂, A) : hX.OrderCoordinates hL hG)‖ +
        2 * hX.lumpedActionBoundOn hL 𝔫 ((C.pi n ℓ.ord_le).unionSites X) Kd.B₆ C₂₄ Kc CX δ ε rd w₁ /
          rd * ‖((B₁ + B₂, A) : hX.OrderCoordinates hL hG)‖ := by
  obtain ⟨ϱ, H⟩ := hS.exists_norm_fderiv_lumpedAction_farWeight_mul_le hL28 hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨Kc, CX, C₀, a₀, δ, hKc, hCX, hC₀, ha₀, hδ, H⟩ :=
    H hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, CX, C₀, a₀, δ, hKc, hCX, hC₀, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨d, cX, c, hd, hd', hd'', hcX, hc₀, H⟩ := H a ha haa
  refine ⟨d, cX, c, hd, hd', hd'', hcX, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε ε₀ hε₀ hεε hF hsize hsm ρ hρ hρrd 𝔠 h𝔠
    γ g w₁ hg hw₁ hγ B₁ B₂ hB₁ hB₂ B A hA
  have h := H h𝔫 h𝔱 hPa hZ hrd hrdε hε₀ hεε hF hsize hsm hρ hρrd h𝔠 hg hw₁ hγ (η := 1)
    (fun _ _ ↦ abs_one.le) (fun p hp _ _ ↦ (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..))
    hB₁ hB₂ B hA
  have h₀ : (fun x ↦ hX.lumpedAction (hG := hG) hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
      F.toComplex 0 (𝔠, x)) = fun _ ↦ 0 := funext fun _ ↦ by
    simpa using congrFun (hX.lumpedAction_smul_weight (hG := hG) hL 𝔫 Z V
      (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex 0 1) _
  rwa [mul_one, sub_self, mul_zero, h₀, fderiv_const_apply, zero_apply, norm_zero, add_zero] at h

/-- **The first order of the action away from the old region, on the inner plaquettes** (Core,
`prop:wilson-local-complex`, Step B, (B1), the sum of (i) and (iii)–(v)): the case `η = χ_in` of
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_mul_le`, with the weight
`γχ'_hχ_in`.  The number `𝒩ˢ`, also in `S`, counts the inner sites of `X` outside `W_h` in the units
of their layers, and is at most `2N(100T)⁴`
(`Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le`).  The plaquettes with `χ_in = 0`, in the outer
collar, give the summand

`C₀gK_⋄^{N+1}(1 + C₂₄M⁷)(LMR_n)⁴e^{-δMR_n}‖(B'_2, (g_jB_j)_j)‖`

(`HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le`). -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_inner_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc CX C₀ a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ CX ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε → hX.IsRealFields hL 𝔫 ε₀ V F 0 (fun _ _ ↦ 0) →
      Label.labelDataSize C P n δ ε ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ < rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      ∀ {γ : Site C.size → ℝ} {g w₁ : ℝ}, 0 ≤ g → 0 ≤ w₁ →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → |γ x - g| ≤ w₁) →
      ∀ {B₁ B₂ : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₁.toField i b ≠ 0 →
        ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₂.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ∀ (B : (j : Finset.Ico (P.oldOrder n) n) →
        (ℓ.stageCoordinateSets P.toOperationParams X j (Finset.mem_Ico.mp j.2).2).starBonds →
          LieSpace hG)
        {A : ℓ.ComplexStageCoordinates P.toOperationParams X hG},
      A = (fun j b ↦ LieSpace.toLieC hG (B j b)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex (ℓ.farWeight P.toOperationParams X γ * ℓ.wilsonInnerWeight X) (𝔠, x)) 0
            (B₁ + B₂, A)‖ ≤
        g * ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex 1 (𝔠, x)) 0 (B₂, 0)‖ +
        C₀ * g * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount
            (ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0) *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * ‖B₁‖ +
        C₀ * g * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 *
          ((C.M : ℝ) ^ 7 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 2 * ε₀ +
            C₂₄ * (C.M : ℝ) ^ 7 * ρ * ((C.L : ℝ) ^ P.depth)⁻¹ +
            Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) *
              ‖((B₂, A) : hX.OrderCoordinates hL hG)‖ +
        C₀ * g * (Kc ^ (P.depth + 1) * (1 + C₂₄ * (C.M : ℝ) ^ 7)) * (C.L * C.M * C.R n) ^ 4 *
          Real.exp (-(δ * (C.M * C.R n))) * ‖((B₂, A) : hX.OrderCoordinates hL hG)‖ +
        2 * hX.lumpedActionBoundOn hL 𝔫 (ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0)
          Kd.B₆ C₂₄ Kc CX δ ε rd w₁ / rd * ‖((B₁ + B₂, A) : hX.OrderCoordinates hL hG)‖ := by
  obtain ⟨ϱ, H₁⟩ := hS.exists_norm_fderiv_lumpedAction_farWeight_mul_le hL28 hK
  obtain ⟨C₂, δ₂, ϱ₂, hC₂, hδ₂, H₂⟩ := hS.exists_norm_lumpedAction_collar_sub_le hK
  refine ⟨max ϱ ϱ₂, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc₂, a₂, hKc₂, ha₂, H₂⟩ := H₂ hMc hϱ₂ hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₁, CX, C₁, a₁, δ₁, hKc₁, hCX, hC₁, ha₁, hδ₁, H₁⟩ :=
    H₁ hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨max Kc₁ Kc₂, CX, max C₁ C₂, min a₁ a₂, min δ₁ δ₂, hKc₁.trans (le_max_left _ _), hCX,
    hC₁.trans (le_max_left _ _), by positivity, by positivity, fun a ha haa ↦ ?_⟩
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨d₁, cX, c₁, hd₁, hd₁', hd₁'', hcX, hc₁, H₁⟩ := H₁ a ha haa₁
  obtain ⟨c₂, hc₂, H₂⟩ := H₂ a ha haa₂
  have hC₂₄₀ : 0 < C₂₄ := by linarith
  refine ⟨d₁, min cX (c₂ / C₂₄), min c₁ c₂, hd₁, hd₁', hd₁'', by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε ε₀ hε₀ hεε hF hsize hsm ρ hρ hρrd 𝔠 h𝔠
    γ g w₁ hg hw₁ hγ B₁ B₂ hB₁ hB₂ B A hA
  obtain ⟨hsm₁, hsm₂⟩ := le_min_iff.1 hsm
  obtain ⟨hsize, hsM⟩ := le_min_iff.1 hsize
  replace hsize := (Label.labelDataSize_antitone (min_le_left δ₁ δ₂)).trans hsize
  have hM₇ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₂ := by
    rw [mul_assoc, ← le_div_iff₀' hC₂₄₀]
    exact (Label.le_of_labelDataSize_le hZ.pos.le hsM).1
  have hκ {K' c' : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ max Kc₁ Kc₂)
      (h : max Kc₁ Kc₂ ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c') :
      K' ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c' := le_trans (by gcongr) h
  have h₁ := H₁ h𝔫 h𝔱 hPa hZ hrd hrdε hε₀ hεε hF hsize (hκ hKc₁ (le_max_left _ _) hsm₁) hρ hρrd h𝔠
    hg hw₁ hγ (η := ℓ.wilsonInnerWeight X)
    (fun p _ ↦ by unfold Label.wilsonInnerWeight; split_ifs <;> simp)
    (fun p hp h₃ h ↦ hX.fst_mem_of_wilsonInnerWeight_ne_zero hL hp h₃ h) hB₁ hB₂ B hA
  -- the outer collar
  have hζ (p) : |(ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * (1 - ℓ.wilsonInnerWeight X)) p| ≤
      g ∧ ((ℓ.farWeight P.toOperationParams X (fun _ ↦ g) * (1 - ℓ.wilsonInnerWeight X)) p ≠ 0 →
        ℓ.wilsonInnerWeight X p = 0) := by
    simp only [Label.farWeight, Label.wilsonInnerWeight, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    split_ifs <;> simp [abs_of_nonneg hg, hg]
  have h₂ := (H₂ h𝔫 h𝔱 (hZ.mono hd₁'') hrd hrdε hM₇ (hκ hKc₂ (le_max_right _ _) hsm₂)
    (h𝔠.trans_lt hρrd) hg (fun p _ ↦ (hζ p).1) fun p _ ↦ (hζ p).2).2
  have hNs := (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount_nonneg
    (ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0)
  have hC₀ : 0 ≤ max C₁ C₂ := hC₂.trans (le_max_right _ _)
  refine h₁.trans (add_le_add (add_le_add (add_le_add (add_le_add_right ?_ _) ?_)
    ((ContinuousLinearMap.le_of_opNorm_le _ h₂ _).trans ?_)) ?_)
  · gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  · have hC₂₄M : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ρ := by positivity
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  · have hKc₂' : 0 ≤ Kc₂ := by linarith
    have hKc' : 0 ≤ max Kc₁ Kc₂ := hKc₂'.trans (le_max_right _ _)
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact min_le_right _ _
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hX.lumpedActionBoundOn_mono hL 𝔫 _ Kd.B₆_nonneg hC₂₄₀.le
        (zero_le_one.trans hKc₁) (le_max_left _ _) (zero_le_one.trans hCX) (min_le_left _ _)
        hZ.pos.le hrd.le hw₁)
      zero_le_two) hrd.le) (norm_nonneg _)

end CoreLean.WilsonLoop
