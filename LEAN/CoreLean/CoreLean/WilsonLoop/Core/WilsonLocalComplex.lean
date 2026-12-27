module

public import CoreLean.WilsonLoop.Core.FarFieldFirstOrder
public import CoreLean.WilsonLoop.Core.FarPlaquetteSlice
public import CoreLean.WilsonLoop.Core.LumpedActionSlice
public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.OldRegionBoxAction
public import CoreLean.WilsonLoop.Core.WilsonComplexAbsorb
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The local Wilson part at a complex pair — `prop:wilson-local-complex`

The integral of a treated component is read at complex pairs, whose averages are `e^{i𝔠}V` with a
real field `V` and a small complex `𝔠`.  The local Wilson part of the component changes between the
averages `V` and `e^{i𝔠}V` by at most the number `η_c` (`wilsonComplexBound`) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).

The function is here, and of the proof the part (B0), the action away from the old region at
vanishing fields of the component, and the part (B1)(ii), the first order of the whole action in the
field `B'` of the box.  The proposition is in `CoreLean.WilsonLoop.Core.WilsonLocalComplexBound`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.localWilsonFamily`: the function `W^loc_X(e^{i𝔠}V; f)`.

## Main statements

In the namespace `CoreLean.WilsonLoop.HasSupportMovedMinimiser`:

* `exists_norm_lumpedAction_sub_pairBoxConfig_le`: the step (B0).
* `exists_norm_fderiv_lumpedAction_one_le`: the step (B1)(ii).

## Implementation notes

The Core uses the estimate on the real slice (`norm_le_of_real_bonds`) in (B0) and (B1)(ii) for the
sum over all the plaquettes of `X`.  The number of the sites of `X` in the units of their layers is
not bounded in the order `n` (`Label.IsSmallOld.exists_forall_lt_scaledSiteCount`), and it would
enter with the power ¾.  So in (B0) the slice is used for the term of one plaquette at a time, whose
bound on the real slice has the exponential of the weighted distance of this plaquette from the
bonds where the data differ.  In the outer collar this distance contains the gain of the layers,
which beats the number of the sites (`Label.IsSmallOld.sum_spacing_pow_mul_exp_boxHoleDist_le`).

In (B1)(ii) the slice is used for the derivative of the whole action.  Its bound on the polydisc is
`C T⁴N‖B'‖` and does not contain the number of the sites of `X`: the response of each plaquette
decays with its distance from the bonds of `𝐁_0`, whose number is at most `C T⁴N`
(`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_card`).

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-complex`, `cor:label-data-orders`,
  `lem:wilson-tail`, `lem:treated-coupling`, `prop:box-pair`, `prop:wilson-terms`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

/-! ### The function -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The function `W^loc_X(e^{i𝔠}V; f)`** (Core, `sec:component-complex`), for the corrected local
part `Label.localWilsonPartInner`: at the point `(𝔠, x)`, `x = (B', (g_jB_j)_j)`, it is the local
part at the configuration `c^{(0)}_X[e^{i𝔠}V; f]` and the background `U^r_0[e^{i𝔠}V]`. -/
def Label.IsSmallOld.localWilsonFamily {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hG : G.LieInput}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (R : SignedPerm (Fin 4))
    (c₉ B₈ rd : ℝ) (φ : ℕ → Site C.size → ℝ)
    (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (F : Data G C.toScales)
    (p : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG) : ℂ :=
  ℓ.localWilsonPartInner X 𝔫.g φ
    (hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0 p)
    (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ rd V (p.1.move V))

/-! ### The two steps away from the old region -/

variable [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The action away from the old region at vanishing fields** (Core,
`prop:wilson-local-complex`, Step B, (B0), the bracket `A(χ'_h, c_F) - A(χ'_h, U^♮_0)`).  The
constants are chosen in the order of the statement: `K_⋄`, `C₀`, `a₀`, `δ` before `a_⋆ ≤ a₀`, then
`c₁₀''`, `c_X`, `c`, all before the lattice, the label and the fields.  Let `Z` be the real centre
of the pair at vanishing fields, `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c`, and
`‖𝔠‖_∞ ≤ ¼r_⋄`.  On the plaquettes of `X` which are not in `W_h^{∼3}` the action of
`c^{(0)}_X[e^{i𝔠}V; 0, F]` and that of the background `U^r_0[e^{i𝔠}V]` of the box differ by at most
`C₀T⁴Ne^{-δT}`, `T = LMR_{h+1}`.

The Core bounds this difference by the real slice over all the sites of `X`, whose number in the
units of the layers is not bounded in `n`.  Here the slice is used for one plaquette at a time
(`exists_norm_actionTerm_pairMinimiser_sub_le_complex`), at the inner sites and in the outer collar
alike, and the exponential is summed over the plaquettes.  A plaquette in the outer collar has the
weighted distance `½T` from the old region too, and the gain of the layers in addition. -/
theorem HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc C₀ a₀ δ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → Label.labelDataSize C P n δ ε ≤ cX →
      labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd / 4 →
      ‖hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex
            (ℓ.farWeight P.toOperationParams X 1) (𝔠, 0) -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.farWeight P.toOperationParams X 1)
            (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V))‖ ≤
        wilsonFarBound C P.toOperationParams n C₀ δ := by
  obtain ⟨δ, C₁, ϱ, hδ, hC₁, H⟩ :=
    hS.exists_norm_actionTerm_pairMinimiser_sub_le_complex hL28 hK
  refine ⟨max ϱ (16 * Real.log L / (27 * δ)), ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := H hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨Kc, C₁ * (6 * (100 ^ 4 * (2 + (L : ℝ) ^ 8)) * (1 + 24 * (8 * L / δ) ^ 4)), c₀ / 2, δ / 4,
    hKc, by positivity, by positivity, by positivity, fun a ha hac ↦ ?_⟩
  obtain ⟨c₁₀'', c, he, he', he'', hc', H⟩ := H a ha (by linarith)
  refine ⟨c₁₀'', c, c, he, he', he'', hc', hc', ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε hF hsize hs 𝔠 h𝔠
  -- the two smallness conditions of the real fields
  have h₁ : 0 ≤ P.aStar * Real.exp (-(δ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1)))) :=
    mul_nonneg P.aStar_pos.le (Real.exp_pos _).le
  have h₂ : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have h₃ : 0 ≤ (C.M : ℝ) ^ 7 * ε := mul_nonneg (by positivity) hZ.pos.le
  have h₄ := (P.δ'_pos n).le
  unfold Label.labelDataSize at hsize
  obtain ⟨hact, hterm⟩ := H h𝔫 h𝔱 hPa hZ hrd hrdε hF (by linarith) (by linarith) hs h𝔠
  rw [hact, plaquetteActionOn, plaquetteActionOn, ← sum_sub_distrib]
  -- the far plaquettes
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = {p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) |
    ℓ.farWeight P.toOperationParams X 1 p ≠ 0} := ⟨_, rfl⟩
  have hsum := hX.sum_plaquettes_mul_exp_boxHoleDist_le hL 𝔫 (δ := δ) hδ (by
    rw [h𝔫.L_eq, h𝔫.eMc_eq]
    rw [div_le_iff₀ (by positivity)] at hϱ₂
    push_cast
    linarith) (Q := Q) (hQ ▸ filter_subset _ _) fun p hp ↦ by
      rw [hQ] at hp
      exact Label.plaqCorners_subset_of_farWeight_ne_zero (mem_plaquettesIn.1 (mem_filter.1 hp).1).1
        (mem_filter.1 hp).2 (mem_plaqCorners_self ..)
  calc _ ≤ ∑ p ∈ Q, C₁ * ((C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
        Real.exp (-(δ * hX.boxHoleDist hL 𝔫 p.1))) := by
        rw [hQ, sum_filter]
        refine norm_sum_le_of_le _ fun p hp ↦ ?_
        split_ifs with hfar
        · have hw : ℓ.farWeight P.toOperationParams X 1 p = 1 := by
            unfold Label.farWeight at hfar ⊢
            split_ifs at hfar ⊢ with h
            · exact (hfar rfl).elim
            · rfl
          rw [hw, Complex.ofReal_one, one_mul, one_mul, ← mul_assoc]
          exact hterm hp hfar
        · rw [not_not.1 hfar, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, norm_zero]
    _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left hsum hC₁).trans_eq ?_
        rw [wilsonFarBound, h𝔫.L_eq]
        ring

/-- **The first order of the whole action in the directions `B'` away from the old region** (Core,
`prop:wilson-local-complex`, Step B, (B1)(ii)), in the setting of
`HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le`: let `B'` be a (complex)
field on `𝐁_0` which vanishes at the bonds within less than `½σ` of `W_h^{∼2}`.  The derivative of
the action of `c^{(0)}_X[e^{i𝔠}V; ·]` on all the plaquettes of `X`, at vanishing fields and in the
direction `(B', 0)`, is at most `C₀T⁴Ne^{-δT}‖B'‖/r_⋄`, `T = LMR_{h+1}`.

Here `‖B'‖` is the sup norm.  The Core's bound on the real slice is for the derivative at one bond
of `𝐁_0`; the sum over these bonds is in the count `T⁴N`.  The bound
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le_of_far` has `a_⋆` in the place of
`r_⋄ ≤ a_⋆`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc C₀ a₀ δ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → Label.labelDataSize C P n δ ε ≤ cX →
      labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd / 4 →
      ∀ {B' : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex 1 (𝔠, x)) 0 (B', 0)‖ ≤
        wilsonFarBound C P.toOperationParams n C₀ δ * (‖B'‖ / rd) := by
  obtain ⟨δ, ϱ, hδ, H⟩ := hS.exists_norm_fderiv_lumpedAction_one_le_of_far hL28 hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc, C₀, a₀, hKc, hC₀, ha₀, H⟩ := H hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨Kc, C₀, a₀, δ, hKc, hC₀, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁₀'', c, he, he', he'', hc', H⟩ := H a ha haa
  refine ⟨c₁₀'', c, min c a, he, he', he'', hc', lt_min hc' ha, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε hF hsize hs 𝔠 h𝔠 B' hB'
  -- the two smallness conditions of the real fields
  have h₁ : 0 ≤ P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) :=
    mul_nonneg P.aStar_pos.le (Real.exp_pos _).le
  have h₂ : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  have h₃ : 0 ≤ (C.M : ℝ) ^ 7 * ε := mul_nonneg (by positivity) hZ.pos.le
  have h₄ := (P.δ'_pos n).le
  unfold Label.labelDataSize at hsize
  -- the radius is at most `a_⋆`
  have hrda : rd ≤ a := by
    have h₅ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * rd := by positivity
    linarith [(le_labelMoveSize hKc (by linarith : 0 ≤ C₂₄) hrd.le).trans
      (hs.trans (min_le_right _ _))]
  refine (H h𝔫 h𝔱 hPa hZ hrd hrdε hF (by linarith) (by linarith) (hs.trans (min_le_left _ _)) h𝔠
    hB').trans ?_
  unfold wilsonFarBound
  gcongr

end CoreLean.WilsonLoop
