module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.FamilyPolarisation
public import CoreLean.WilsonLoop.Core.SmallRegular
public import CoreLean.WilsonLoop.Core.SupportedTheorems
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The size of the coefficient of a family — Core `lem:cell-energy`, the counterterm

The counterterm `β_j 𝒜` of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) has
the size of the family: by `prop:polarisation`(i) and `eq:coefficient` the coefficient `β(𝐄)` of a
family of regular terms is at most `C_β E₀`, and a coefficient with a reference length differs from
it by at most `K₉ E₀` (`def:reference-coefficient`).  So the family less its counterterm is a family
of regular terms with a multiple of `E₀` as its bound, and the facts of the single terms
(`exists_hasNearBounds_toTermFamily`) hold for it.

## Main statements

* `RegularFamily.IsRegular.nonneg_pairSpace`: `0 ≤ E₀` for a family on the spaces of pairs.
* `DensityConstants.exists_norm_familyCoeff_le_of_isSmallRegular`,
  `DensityConstants.exists_norm_familyCoeff_le`: `|β(𝐄)| ≤ C_β E₀`.
* `DensityConstants.IsRefCoeff.abs_le`: `|β| ≤ (C_β + |K₉|) E₀` for a coefficient with a
  reference length.
* `DensityConstants.exists_abs_refCoeff_le_of_isSmallRegular`,
  `DensityConstants.exists_abs_refCoeff_le`: the same with a multiple uniform in the setting.
* `DensityConstants.exists_isRegular_subAction`: `𝐄 − β 𝒜` is a family of regular terms with the
  bound `A E₀`.
* `DensityConstants.exists_isSmallRegular_subAction`: the same for a family which is regular at the
  small fields.
* `DensityConstants.exists_isSmallRegular_of_isRegular`: a family on the spaces of pairs is regular
  at the small fields, with a radius which is uniform in the setting.

## References

* Core `lem:cell-energy`, `prop:polarisation`(i), `eq:coefficient`, `def:reference-coefficient`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The bound of a family of regular terms on the spaces of pairs is nonnegative**: the spaces
contain the trivial pair (`PairOn.trivial_mem_pairSpace`, `RegularFamily.IsRegular.nonneg`). -/
theorem RegularFamily.IsRegular.nonneg_pairSpace [CompactSpace G.carrier] {C : CubeSystem} {j : ℕ}
    {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {Pp : PairSpaceParams N C G} {α₀ α₁ γ₀ E₀ κ : ℝ}
    (hE : E.IsRegular G
      (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ γ₀) E₀ κ)
    (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (hγ : 0 ≤ γ₀) : 0 ≤ E₀ :=
  hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace h₀ h₁ hγ⟩

omit [NeZero N] in
/-- A bound `E₀` of a family of regular terms can be increased. -/
theorem RegularFamily.IsRegular.mono_const {n : ℕ} [NeZero n] {π c : CubeGrid n}
    {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ E₀' κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    (h : E₀ ≤ E₀') : E.IsRegular G 𝔘 E₀' κ where
  __ := hE
  norm_le X hX z hz q hq := (hE.norm_le X hX z hz q hq).trans
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

namespace DensityConstants

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- A family of regular terms on the spaces of pairs with the constants `α₀, α₁ > 0` is regular at
the small fields, with a radius which depends on `L`, the numbers `P₀`, `α₀` and `α₁` only
(`exists_isSmallRegular`). -/
theorem exists_isSmallRegular_of_isRegular {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ ρ₀ > (0 : ℝ), ∀ C : CubeSystem, C.L = L →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ →
      ∀ {j : ℕ} {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
        {E₀ κ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
        E.IsSmallRegular Pp ρ₀ E₀ κ := by
  by_cases hodd : Odd L
  swap
  · exact ⟨1, one_pos, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  obtain ⟨a, c, ha, hc, H⟩ := exists_isSmallRegular (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  exact ⟨_, mul_pos hc (lt_min (lt_min hα₀ hα₁) ha), fun C hC Pp hPp _ _ _ _ _ hE ↦
    H Pp hC hPp (hC ▸ hL) hα₀ hα₁ hE⟩

/-- **The coefficient of a family which is regular at the small fields is at most a multiple of its
bound** (Core `prop:polarisation`(i) with `eq:coefficient`): `|β(𝐄)| ≤ C_β E₀`, with a number `C_β`
which depends on `L`, the numbers `P₀`, the block size `M` and the radius `ρ₀`, not on the torus,
the scale, the family or its rate `κ ≥ κ₁`. -/
theorem exists_norm_familyCoeff_le_of_isSmallRegular {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ Cβ ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        E.IsSmallRegular Pp ρ₀ E₀ κ →
        ‖c.familyCoeff hj E‖ ≤ Cβ * E₀ := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, le_rfl, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  obtain ⟨δ, hδ, H⟩ := exists_isPolarisationConstants_of_isSmallRegular (N := N) (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  obtain ⟨C₉, hC₉, H⟩ := H eM hρ₀
  set δ₄ := min δ ((L : ℝ) ^ eM)⁻¹ / 4
  have hδ₄ : 0 < δ₄ := div_pos (lt_min hδ (inv_pos.2 (pow_pos (by
    exact_mod_cast (by omega : 0 < L)) _))) four_pos
  refine ⟨C₉ * expMoment 4 2 δ₄, mul_nonneg hC₉ (expMoment_nonneg _ _), ?_⟩
  intro C hCL hCM c hc Pp hPp hβ j hj E E₀ κ hκ hE
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have h21 := c.minimiser.twentyOne_mul_le_R₂
  have h28 : 28 ≤ C.L := hCL ▸ hL
  have hLe : C.L ≤ C.L ^ c.eMc :=
    ((by omega : C.L ≤ c.minimiser.R₂).trans (Nat.le_mul_of_pos_right _ c.minimiser.M₁_pos)).trans
      c.R₂_mul_M₁_le
  exact (IsPolarisationConstants.norm_torusMoment_le (H Pp hCL hCM hPp h28 hβ hc (c.fits_torus hj)
    (by omega) hLe hκ) hδ₄ hE).trans_eq (mul_right_comm _ _ _)

/-- **The coefficient of a family of regular terms is at most a multiple of its bound** (Core
`prop:polarisation`(i) with `eq:coefficient`): `|β(𝐄)| ≤ C_β E₀`, with a number `C_β` which depends
on `L`, the numbers `P₀`, the block size `M` and `α₀`, `α₁`, not on the torus, the scale, the family
or its rate `κ ≥ κ₁`. -/
theorem exists_norm_familyCoeff_le {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ Cβ ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
        ‖c.familyCoeff hj E‖ ≤ Cβ * E₀ := by
  obtain ⟨ρ₀, hρ₀, Hs⟩ := exists_isSmallRegular_of_isRegular hL hP₀ hα₀ hα₁
  obtain ⟨Cβ, hCβ, H⟩ := exists_norm_familyCoeff_le_of_isSmallRegular hL hP₀ eM hρ₀
  exact ⟨Cβ, hCβ, fun C hCL hCM c hc Pp hPp hβ j hj E E₀ κ hκ hE ↦
    H C hCL hCM c hc Pp hPp hβ hj E hκ (Hs C hCL Pp hPp hE)⟩

omit [ConnectedSpace G.carrier] in
/-- **A coefficient with a reference length is at most a multiple of the bound of the family** (Core
`def:reference-coefficient`, `eq:reference-coefficient`): it differs from `β(𝐄)` by at most
`K₉ E₀`. -/
theorem IsRefCoeff.abs_le {C : CubeSystem} {c : DensityConstants C G} {j : ℕ} {hj : j + 1 ≤ C.k}
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {K₉ ℓr E₀ β Cβ : ℝ}
    (h : c.IsRefCoeff K₉ ℓr hj E E₀ β) (hℓ : 0 ≤ ℓr) (hE₀ : 0 ≤ E₀)
    (hE : ‖c.familyCoeff hj E‖ ≤ Cβ * E₀) : |β| ≤ (Cβ + |K₉|) * E₀ := by
  have hr : C.refBound K₉ E₀ ℓr j ≤ |K₉| * E₀ := by
    have hexp : Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K₉) hE₀)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (by positivity) hexp)
  have h' : ‖(β : ℂ)‖ ≤ _ := (norm_le_norm_sub_add (β : ℂ) (c.familyCoeff hj E)).trans
    (add_le_add (h.trans hr) hE)
  rw [Complex.norm_real, Real.norm_eq_abs] at h'
  linarith

/-- **A coefficient with a reference length is at most a multiple of the bound of the family**,
with a multiple uniform in the setting, for a family which is regular at the small fields (Core
`def:reference-coefficient`, `prop:polarisation`(i)): `|β| ≤ (C_β + |K₉|) E₀`
(`exists_norm_familyCoeff_le_of_isSmallRegular`, `IsRefCoeff.abs_le`). -/
theorem exists_abs_refCoeff_le_of_isSmallRegular {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (K₉ : ℝ) :
    ∃ Bβ ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        E.IsSmallRegular Pp ρ₀ E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β → |β| ≤ Bβ * E₀ := by
  obtain ⟨Cβ, hCβ, H⟩ := exists_norm_familyCoeff_le_of_isSmallRegular hL hP₀ eM hρ₀
  exact ⟨Cβ + |K₉|, by positivity, fun C hCL hCM c hc Pp hPp hβd j hj E E₀ κ hκ hE ℓr β hℓ hβ ↦
    hβ.abs_le hℓ (hE.nonneg hρ₀.le)
      (H C hCL hCM c hc Pp hPp hβd hj E hκ hE)⟩

/-- **A coefficient with a reference length is at most a multiple of the bound of the family**,
with a multiple uniform in the setting (Core `def:reference-coefficient`, `prop:polarisation`(i)):
`|β| ≤ (C_β + |K₉|) E₀` (`exists_norm_familyCoeff_le`, `IsRefCoeff.abs_le`). -/
theorem exists_abs_refCoeff_le {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (K₉ : ℝ) :
    ∃ Bβ ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β → |β| ≤ Bβ * E₀ := by
  obtain ⟨ρ₀, hρ₀, Hs⟩ := exists_isSmallRegular_of_isRegular hL hP₀ hα₀ hα₁
  obtain ⟨Bβ, hBβ, H⟩ := exists_abs_refCoeff_le_of_isSmallRegular hL hP₀ eM hρ₀ K₉
  exact ⟨Bβ, hBβ, fun C hCL hCM c hc Pp hPp hβd j hj E E₀ κ hκ hE ↦
    H C hCL hCM c hc Pp hPp hβd hj E hκ (Hs C hCL Pp hPp hE)⟩

/-- **A family of regular terms less its counterterm is one with a multiple of its bound** (Core
`lem:cell-energy`): there are numbers `0 < α ≤ α₀` and `A`, which depend on `L`, the numbers `P₀`,
the block size `M`, `α₀`, `α₁`, `κ` and `K₉`, such that for every family `𝐄` with the constants
`(α₀, α₁, E₀, κ)` and every coefficient `β` of it with a reference length, `𝐄 − β 𝒜`
(`RegularFamily.subAction`) is a family of regular terms with the constants `(α, α₁, A E₀, κ)`.  The
spaces are made smaller for the density of the action, which needs `√N α ≤ ½`
(`RegularFamily.IsRegular.subAction_pairSpace`). -/
theorem exists_isRegular_subAction {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) (K₉ : ℝ) :
    ∃ α > (0 : ℝ), α ≤ α₀ ∧ ∃ A ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
        (E.subAction β).IsRegular G
          (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α α₁ α) (A * E₀) κ := by
  obtain ⟨Bβ, hBβ, H⟩ := exists_abs_refCoeff_le hL hP₀ eM hα₀ hα₁ K₉
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hκ₀ : 0 ≤ κ := le_trans (by positivity) hκ
  set α := min α₀ (1 / 2 / √N)
  have hα : √N * α ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le).trans_eq (mul_div_cancel₀ _ hN.ne')
  have hαα : α ≤ α₀ := min_le_left _ _
  set D := 96 * (√N * α) ^ 2 * Real.exp (80 * κ)
  refine ⟨α, lt_min hα₀ (by positivity), hαα, 1 + Bβ * D, by positivity, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE ℓr β hℓ hβ
  have hE₀ := hE.nonneg_pairSpace hα₀.le hα₁.le hα₀.le
  have hβ' := H C hCL hCM c hc Pp hPp hβd hj E hκ hE hℓ hβ
  refine ((hE.mono fun X ↦ pairSpace_mono hαα le_rfl hαα).subAction_pairSpace hα hκ₀
    β).mono_const ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right hβ' (by positivity : 0 ≤ D)
  linarith

/-- **A family less its counterterm is regular at the small fields** (Core `lem:cell-energy`): there
are numbers `ρ > 0` and `A`, which depend on `L`, the numbers `P₀`, the block size `M`, the radius
`ρ₀`, `κ` and `K₉`, such that for every family `𝐄` which is regular at the small fields with the
constants `(ρ₀, E₀, κ)` and every coefficient `β` of it with a reference length, `𝐄 − β 𝒜`
(`RegularFamily.subAction`) is regular at the small fields with the constants `(ρ, A E₀, κ)`.  The
family of the action is one of regular terms on the spaces of pairs with `√N α ≤ ½`. -/
theorem exists_isSmallRegular_subAction {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {ρ₀ κ : ℝ}
    (hρ₀ : 0 < ρ₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) (K₉ : ℝ) :
    ∃ ρ > (0 : ℝ), ∃ A ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ}, E.IsSmallRegular Pp ρ₀ E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
        (E.subAction β).IsSmallRegular Pp ρ (A * E₀) κ := by
  obtain ⟨Bβ, hBβ, H⟩ := exists_abs_refCoeff_le_of_isSmallRegular hL hP₀ eM hρ₀ K₉
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hκ₀ : 0 ≤ κ := le_trans (by positivity) hκ
  set α := 1 / 2 / √(N : ℝ)
  have hα : √N * α ≤ 1 / 2 := (mul_div_cancel₀ _ hN.ne').le
  obtain ⟨ρ₁, hρ₁, Hs⟩ := exists_isSmallRegular_of_isRegular (N := N) (G := G) hL hP₀
    (show 0 < α by positivity) one_pos
  set D := 96 * (√N * α) ^ 2 * Real.exp (80 * κ)
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, 1 + Bβ * D, by positivity, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE ℓr β hℓ hβ
  have hβ' := H C hCL hCM c hc Pp hPp hβd hj E hκ hE hℓ hβ
  have hact := (Hs C hCL Pp hPp
    (RegularFamily.isRegular_actionFamily_pairSpace (hj := hj) hα hκ₀)).smul (-β : ℂ)
  refine ((hE.mono (min_le_left _ _) le_rfl).add (hact.mono (min_le_right _ _) le_rfl)).mono
    le_rfl ?_
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right hβ' (by positivity : 0 ≤ D)
  linarith

end DensityConstants

end WilsonLoop

end CoreLean
