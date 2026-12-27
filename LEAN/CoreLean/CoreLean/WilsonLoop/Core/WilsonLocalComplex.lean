module

public import CoreLean.WilsonLoop.Core.BoxFirstOrderComparison
public import CoreLean.WilsonLoop.Core.CollarStageAction
public import CoreLean.WilsonLoop.Core.FarPlaquetteFirstOrder
public import CoreLean.WilsonLoop.Core.FarPlaquetteSlice
public import CoreLean.WilsonLoop.Core.HolomorphicRealSlice
public import CoreLean.WilsonLoop.Core.LumpedActionFirstOrderSum
public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.OldRegionBoxAction
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.WilsonComplexBound
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The local Wilson part at a complex pair — `prop:wilson-local-complex`

The integral of a treated component is read at complex pairs, whose averages are `e^{i𝔠}V` with a
real field `V` and a small complex `𝔠`.  The local Wilson part of the component changes between the
averages `V` and `e^{i𝔠}V` by at most the number `η_c` (`wilsonComplexBound`) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).

The statement is here, and of its proof the part (B0), the action away from the old region at
vanishing fields of the component, and the part (B1)(ii), the first order of the whole action in the
field `B'` of the box.  Open are (B1)(ii) and the combination of the steps.  The other steps are
proved; the proposition cites them.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.localWilsonFamily`: the function `W^loc_X(e^{i𝔠}V; f)`.
* `CoreLean.WilsonLoop.wilsonFarBound`: the number `ω'` of (B0) and (B1)(ii).

## Main statements

In the namespace `CoreLean.WilsonLoop.HasSupportMovedMinimiser`:

* `exists_norm_localWilsonFamily_sub_le`: the proposition (`sorry`).
* `exists_norm_lumpedAction_sub_pairBoxConfig_le`: the step (B0).
* `exists_norm_fderiv_lumpedAction_one_le`: the step (B1)(ii) (`sorry`).

## Implementation notes

The Core uses the estimate on the real slice (`norm_le_of_real_bonds`) in (B0) and (B1)(ii) for the
sum over all the plaquettes of `X`.  The number of the sites of `X` in the units of their layers is
not bounded in the order `n` (`Label.IsSmallOld.exists_forall_lt_scaledSiteCount`), and it would
enter with the power ¾.  So in (B0) the slice is used for the term of one plaquette at a time, whose
bound on the real slice has the exponential of the weighted distance of this plaquette from the
bonds where the data differ.  In the outer collar this distance contains the gain of the layers,
which beats the number of the sites (`Label.IsSmallOld.sum_spacing_pow_mul_exp_boxHoleDist_le`).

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

/-! ### The number `ω'` -/

/-- **The number `ω'` of the steps (B0) and (B1)(ii)**, without the factor `g_n⁻²`:
`C(T⁴Ne^{-δT} + (LMR_n)⁴e^{-δMR_n})`, `T = LMR_{h+1}`.  The second summand is that of the outer
collar (`HasSupportMovedMinimiser.exists_norm_action_collar_sub_le`). -/
def wilsonFarBound (C : CubeSystem) (P : OperationParams) (n : ℕ) (C₀ δ : ℝ) : ℝ :=
  C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
      Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
    (C.L * C.M * C.R n) ^ 4 * Real.exp (-(δ * (C.M * C.R n))))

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

/-! ### The two open steps -/

variable [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The action away from the old region at vanishing fields** (Core,
`prop:wilson-local-complex`, Step B, (B0), the bracket `A(χ'_h, c_F) - A(χ'_h, U^♮_0)`).  The
constants are chosen in the order of the statement: `K_⋄`, `C₀`, `a₀`, `δ` before `a_⋆ ≤ a₀`, then
`c₁₀''`, `c_X`, `c`, all before the lattice, the label and the fields.  Let `Z` be the real centre
of the pair at vanishing fields, `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c`, and
`‖𝔠‖_∞ ≤ ¼r_⋄`.  On the plaquettes of `X` which are not in `W_h^{∼3}` the action of
`c^{(0)}_X[e^{i𝔠}V; 0, F]` and that of the background `U^r_0[e^{i𝔠}V]` of the box differ by at most
`C₀(T⁴Ne^{-δT} + (LMR_n)⁴e^{-δMR_n})`, `T = LMR_{h+1}`.

The Core bounds this difference by the real slice over all the sites of `X`, whose number in the
units of the layers is not bounded in `n`.  Here the slice is used for one plaquette at a time
(`exists_norm_actionTerm_pairMinimiser_sub_le_complex`), at the inner sites and in the outer collar
alike, and the exponential is summed over the plaquettes.  The second summand is the part of the
outer collar. -/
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
  refine ⟨max ϱ (8 * Real.log L / (27 * δ)), ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := H hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨Kc, 6 * C₁ * (100 ^ 4 * (2 + (L : ℝ) ^ 8)), c₀ / 2, δ / 4, hKc, by positivity,
    by positivity, by positivity, fun a ha hac ↦ ?_⟩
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
  obtain ⟨g, hg⟩ : ∃ g : Site C.size → ℝ, g = fun x ↦
    (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc x)) ^ 4 *
      Real.exp (-(δ * hX.boxHoleDist hL 𝔫 x)) := ⟨_, rfl⟩
  have hg₀ (x) : 0 ≤ g x := by
    rw [hg]
    have := C.spacing_pos 0
    have := C.spacing_pos ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc x)
    positivity
  -- the far plaquettes and their base points
  obtain ⟨Pl, hPl⟩ : ∃ Pl, Pl = {p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) |
    ℓ.farWeight P.toOperationParams X 1 p ≠ 0} := ⟨_, rfl⟩
  have hsum := hX.sum_spacing_pow_mul_exp_boxHoleDist_le hL 𝔫 (δ := δ) (by
    rw [h𝔫.L_eq, h𝔫.eMc_eq]
    rw [div_le_iff₀ (by positivity)] at hϱ₂
    push_cast
    linarith) (T := Pl.image Prod.fst) fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      rw [hPl] at hp
      obtain ⟨hp, hfar⟩ := mem_filter.1 hp
      obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
      exact mem_inter.2 ⟨hpX (mem_plaqCorners_self ..),
        Label.plaqCorners_subset_of_farWeight_ne_zero hlt hfar (mem_plaqCorners_self ..)⟩
  calc _ ≤ ∑ p ∈ Pl, C₁ * g p.1 := by
        rw [hPl, sum_filter]
        refine norm_sum_le_of_le _ fun p hp ↦ ?_
        split_ifs with hfar
        · have hw : ℓ.farWeight P.toOperationParams X 1 p = 1 := by
            unfold Label.farWeight at hfar ⊢
            split_ifs at hfar ⊢ with h
            · exact (hfar rfl).elim
            · rfl
          rw [hw, Complex.ofReal_one, one_mul, one_mul, hg, ← mul_assoc]
          exact hterm hp hfar
        · rw [not_not.1 hfar, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, norm_zero]
    _ ≤ C₁ * (6 * ∑ x ∈ Pl.image Prod.fst, g x) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_six_mul_sum_image_fst (fun p hp ↦ ?_) hg₀) hC₁
        rw [hPl] at hp
        exact (mem_plaquettesIn.1 (mem_filter.1 hp).1).1
    _ ≤ _ := ?_
  rw [hg]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) hC₁).trans ?_
  unfold wilsonFarBound
  rw [h𝔫.L_eq]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨S, hS'⟩ : ∃ S : ℝ, S = L * C.M * C.R n := ⟨_, rfl⟩
  rw [← hT, ← hS']
  have hT₀ : 0 ≤ T := by rw [hT]; positivity
  have he₁ : Real.exp (-(δ * (T / 2))) ≤ Real.exp (-(δ / 4 * T)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have he₂ : δ * (C.M * C.R n / 4) = δ / 4 * (C.M * C.R n) := by ring
  have hL₈ : 0 ≤ (L : ℝ) ^ 8 := by positivity
  rw [he₂]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(δ / 4 * (C.M * C.R n))) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  rw [← hE]
  calc _ ≤ C₁ * (6 * (2 * P.depth * (100 * T) ^ 4 * Real.exp (-(δ / 4 * T)) +
        (L : ℝ) ^ 8 * (100 * S) ^ 4 * E)) := by gcongr
    _ = 6 * C₁ * (100 ^ 4 * 2) * (T ^ 4 * P.depth * Real.exp (-(δ / 4 * T))) +
        6 * C₁ * (100 ^ 4 * (L : ℝ) ^ 8) * (S ^ 4 * E) := by ring
    _ ≤ 6 * C₁ * (100 ^ 4 * (2 + (L : ℝ) ^ 8)) * (T ^ 4 * P.depth * Real.exp (-(δ / 4 * T))) +
        6 * C₁ * (100 ^ 4 * (2 + (L : ℝ) ^ 8)) * (S ^ 4 * E) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- **The first order of the whole action in the directions `B'` away from the old region** (Core,
`prop:wilson-local-complex`, Step B, (B1)(ii)), in the setting of
`HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le`: let `B'` be a (complex)
field on `𝐁_0` which vanishes at the bonds within less than `½σ` of `W_h^{∼2}`.  The derivative of
the action of `c^{(0)}_X[e^{i𝔠}V; ·]` on all the plaquettes of `X`, at vanishing fields and in the
direction `(B', 0)`, is at most `C₀(T⁴Ne^{-δT} + (LMR_n)⁴e^{-δMR_n})‖B'‖/r_⋄`.

Here `‖B'‖` is the sup norm.  The Core's bound on the real slice is for the derivative at one bond
of `𝐁_0`; the sum over these bonds is in the count `T⁴N`.

`sorry`: open, issue #339. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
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
  -- the first order at a real pair against that at the background of the box, where it vanishes
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_reference_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_actionFirstOrder_single_le
  have _ := @HasSupportMovedMinimiser.exists_norm_actionFirstOrder_single_sub_le
  -- the outer collar at complex data; the real slice on the inner plaquettes and their number
  have _ := @HasSupportMovedMinimiser.exists_norm_action_collar_sub_le
  have _ := @norm_le_of_real_bonds.{0, 0}
  have _ := @Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le
  have _ := @Label.mem_wilsonInnerSites_of_wilsonInnerWeight_ne_zero
  sorry

/-! ### The proposition -/

/-- **The local Wilson part at a complex pair** (Core, `prop:wilson-local-complex`):
`|W^loc_X(e^{i𝔠}V; f) - W^loc_X(V; f)| ≤ η_c` for `‖𝔠‖_∞ ≤ ρ_c ≤ ¼r_⋄`, `r_⋄ = ĝ_n^{1/2}`, with
`η_c` as `wilsonComplexBound`.

The order of the constants: the numbers `K`, `Kd` of `thm:minimiser` and
`lem:support-moved-minimiser`; a bound `ϱ` of the block size `M_c`; the numbers of `prop:free-data`,
`prop:box-general`, `prop:box-pair` and `lem:two-minimisers`(ii) at `M_c`; then `K_⋄`, `C` (`C₀`),
the rate `c` of `ω'` (`δ`) and the bound `a₀` of `a_⋆`, which therefore depend on `L` and `G` only;
then `a_⋆`, the constants `a` of `def:admissible`, `M` and the bound `b = b̄` of the decrements;
and last `γ₀`.  "For `γ` small" is `ĝ_k ≤ γ₀`.

The hypotheses are the setting of the Core: the system is admissible, the depth and the thresholds
`δ'_j` are those of `def:admissible`; `X` is small and old; the plaquettes of `V` in `X` are at most
`ε ≤ r_⋄`; the real fields have the bounds of `lem:label-data-real` (`IsRealFields`), and `F` lies
in the support of `χ_{h,1/2}`.  The smallness conditions of the Core on `ε`, `r_⋄` and `t_X` hold
for small `γ` and are not hypotheses.  The first conclusion is that the configurations at the real
point are defined.

* The bound `b` of the decrements is the number `b̄` of the Core, "`β_max ≤ B_β := b̄` for the
  densities of the construction" (`lem:treated-coupling`(iii)).  The bound itself needs it, and not
  only the limit: in Step A the change `e` of the coupling gives a term
  `(N + 1)β_max(LMR_{h+1})⁴b_+` of the first order in the bound `b_+ ≤ Cϑ_cL^{-N}` of the complex
  rows.  It is absorbed in the first term of `η_c` by `(N + 1)b ≤ g_n⁻²ε_h`, which holds for `γ`
  small after `b`.
* The local part is `Label.localWilsonPartInner`, with the change `e = g''(·)⁻² - g_n⁻²` of the
  coupling on the inner plaquettes only.  With `eχ_X` the second and the third term of `η_c` would
  need the number of the sites of `X` in the units of their layers to be at most `C(LMR_n)⁴N`, which
  is false next to the complement of `X`.
* **Step 0 and Step A follow another route than the Core.**  The first bound of the printed Step 0
  is not available for the plaquettes with a corner in `W_h^{∼1}`, where `f_{h,1/2}` does not test
  (MathePhysics/4D_Wilson_Loop_RG#67).  The proof uses that the real configuration is stationary:
  the first order of the action near `W_h^{∼1}` is minus that on the tested plaquettes
  (`HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le`).

`sorry`: open, issue #339; it follows from the theorems on the Steps A, (B1), (B2) and from
`HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le` and
`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le`. -/
theorem HasSupportMovedMinimiser.exists_norm_localWilsonFamily_sub_le
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc C₀ δ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < δ ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ (a : AdmissibleConstants) (M : ℕ) (b : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ (hL : 28 ≤ S.L) {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
        {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → P.aStar = aStar → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) →
      ℓ.Separated → ∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
      ∀ {β : ℝ}, β ≤ b → (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ √(ĝ n) →
      ∀ {V : GField G (S.cellNum n)} {F : Data G S.toScales} {x : hX.OrderCoordinates hL hG}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRealFields hL 𝔫 ε V F x.1.toField B → x.2.toForms = B.toForms →
      softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 F / 𝔫.ε (P.oldOrder n)) ≠ 0 →
      ∀ R : SignedPerm (Fin 4),
      (∃ Z W, hX.IsRealPoint hL 𝔫 Kd (2 * aStar) V
        (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V) F.toComplex Z x B W) ∧
      ∀ {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {W : Data G S.toScales},
      hX.IsRealPoint hL 𝔫 Kd (2 * aStar) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ √(ĝ n) V)
        F.toComplex Z x B W →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, 0 < ρ → ρ ≤ √(ĝ n) / 4 →
      ‖𝔠‖ ≤ ρ →
      ‖hX.localWilsonFamily hL 𝔫 K Kd R c₉ B₈ √(ĝ n) φ Z V F (𝔠, x) -
          hX.localWilsonFamily hL 𝔫 K Kd R c₉ B₈ √(ĝ n) φ Z V F (0, x)‖ ≤
        wilsonComplexBound S.toCubeSystem P n C₀ δ C₂₄ Kc S.κs (S.coupling n) (S.ε (P.oldOrder n))
          β ε √(ĝ n) ρ := by
  -- the configurations at the real point
  have _ := @HasSupportMovedMinimiser.exists_realLabelData
  have _ := @HasSupportMovedMinimiser.exists_lastStageData_pairReference_eq
  -- Step A: the actions of the label and of the box in `W_h^{∼3}`, with the coupling function
  have _ := @HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_action_pairBoxConfig_sub_le
  have _ := @Label.boxHalfTest_le_half_of_softChi_ne_zero
  have _ := @Label.IsSmallOld.abs_invCouplingSq_sub_le
  have _ := @Label.IsSmallOld.sum_card_oldLayerPoints_mul_le
  -- (B2)
  have _ := @HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le_of_base_mem
  -- (B0)
  have _ := @HasSupportMovedMinimiser.exists_norm_lumpedAction_sub_pairBoxConfig_le
  -- (B1): the parts (i) and (iii)-(v) and their sum, and the part (ii)
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_le
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le
  -- the outer collar, the number of the inner sites in the units of the layers, and the radii
  have _ := @HasSupportMovedMinimiser.exists_norm_action_collar_sub_le
  have _ := @Label.IsSmallOld.scaledSiteCount_sdiff_oldNbhd_le
  have _ := @AdmissibleConstants.eventually_R_oldOrder_succ_le_mul
  sorry

end CoreLean.WilsonLoop
