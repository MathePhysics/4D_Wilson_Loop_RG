module

public import CoreLean.WilsonLoop.Core.BoxOldAction
public import CoreLean.WilsonLoop.Core.BoxShellActionGradient
public import CoreLean.WilsonLoop.Core.WilsonBasePlaquettes
public import CoreLean.WilsonLoop.Core.WilsonTermsExpansion

/-!
# The Wilson terms of a treated component — the proof of `prop:wilson-terms`

`prop:wilson-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) at a general real field.
With the configurations `U''` (the last stage at `B'`), `U_0` (the last stage at `0` in the place of
`B'`) and `U^r_0` (the background of the box), and `ζ_X = ζ₁ + ζ`,

`A(ζ_X, U^r_0) - A(ζ, U'') = A(ζ₁, U^r_0) + (A(ζ, U^r_0) - A(ζ, U_0)) + (A(ζ, U_0) - A(ζ, U''))`.

The first term is bounded by the Landau gauge of the box, the second by the comparison of the base
with the background of the box, and the third is expanded at `U_0` to the second order in `B'`.

## Main statements

In the namespace `CoreLean.WilsonLoop`:

* `Label.IsSmallOld.eqOnLayers_expMul_boxLieField`: the data of the last stage at `B'` against those
  at `0`.
* `HasSupportMovedMinimiser.exists_wilsonTerms`: **the proposition**, at a general real field.

## Implementation notes

* The three parts of the proof are separate: the algebra (`Label.IsSmallOld.abs_wilsonTerms_le`),
  the arithmetic of the four numbers of `η_W` (`wilsonTerms_parts_le`), and the choice of the
  constants with the geometry (`HasSupportMovedMinimiser.exists_wilsonTerms`).

## References

* Core, `prop:wilson-terms`, `lem:two-minimisers`, `lem:label-data-real`, `def:label-data`,
  `def:box-pair`, `lem:support-moved-minimiser`, `thm:background-field`, `thm:support`,
  `eq:box-general-smallness`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of the last stage at `B'` are `e^{iB'}` times those at `0`** in the place of `B'`, on
the bonds of the layers in `X ∩ W⁺` (Core, `def:label-data`(i)), with `B'` extended by zero. -/
theorem Label.IsSmallOld.eqOnLayers_expMul_boxLieField {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} (hG : G.LieInput) {Vn : Config N (C.cellNum n)}
    {V₀ F : ComplexData N C.toScales} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    {W W₀ : Data G C.toScales} (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F)
    (hW₀ : W₀.toComplex = hX.lastStageData hL 𝔫 Vn V₀ (fun _ _ ↦ 0) F)
    (hB' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) :
    W.EqOnLayers (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      (Data.expMul hG (hX.boxLieField hL hG B') W₀) := by
  refine ⟨fun i hi b hb hb₁ hb₂ ↦ Subtype.ext ?_⟩
  have hbS : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi :=
    mem_inter.2 ⟨hb, Scales.mem_bondsWithin.2
      ⟨ℓ.componentSupport_subset X hb₁, ℓ.componentSupport_subset X hb₂⟩⟩
  have e : (W i b.1 b.2 : Matˣ) = hX.lastStageData hL 𝔫 Vn V₀ B' F i b.1 b.2 :=
    congrFun₂ (congrFun hW i) b.1 b.2
  have e₀ : (W₀ i b.1 b.2 : Matˣ) = hX.lastStageData hL 𝔫 Vn V₀ (fun _ _ ↦ 0) F i b.1 b.2 :=
    congrFun₂ (congrFun hW₀ i) b.1 b.2
  rw [Data.expMul_apply, Subgroup.coe_mul, e, e₀]
  by_cases hbB : b ∈ hX.boxBonds hL i hi
  · have h (B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) :
        hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 = expU (Complex.I • B i b) * V₀ i b.1 b.2 :=
      (ComplexData.piecewise_apply_of_mem hi hbS).trans
        (ComplexData.piecewise_apply_of_mem hi hbB)
    rw [h, h, smul_zero, expU_zero, one_mul]
    exact congrArg (· * _) (by
      rw [LieSpace.coe_expChart, hX.val_boxLieField hL hbB (hB' i hi b hbB)])
  · rw [hX.boxLieField_of_notMem hL hbB, LieSpace.expChart_zero, Subgroup.coe_one, one_mul]
    obtain ⟨v, h⟩ | ⟨hb', -⟩ | ⟨b', -, h⟩ := hX.lastStageData_apply_cases hL 𝔫 F hi b
    · rw [h, h]
    · exact (hbB hb').elim
    · rw [h, h]

/-- **The four numbers of `η_W`** (`wilsonTermsBound`) with the common factor `g⁻²`. -/
theorem wilsonTermsBound_eq (C : CubeSystem) (P : ROperationParams) (n : ℕ) (C₀ c g ε : ℝ) :
    wilsonTermsBound C P n C₀ c g ε = g⁻¹ ^ 2 * (C₀ *
      ((C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (P.δ' n ^ 3 / P.aStar) +
        (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((C.M : ℝ) ^ 7 * ε) *
          (P.δ' n + (C.M : ℝ) ^ 7 * ε) * (C.L : ℝ)⁻¹ ^ (2 * P.depth) +
        (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((C.M : ℝ) ^ 6 * ε * P.δ' n ^ 2) +
        (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          (P.aStar * Real.exp (-(c * (C.M * C.R n)))))) := by
  rw [wilsonTermsBound, Real.exp_neg]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

omit [NeZero N] [CompactSpace G.carrier] in
/-- The action of the plaquettes in `W` with the weight cut off to those where it does not vanish.
-/
theorem plaquetteAction_ite_mem_filter {m : ℕ} [NeZero m] (W : Finset (Site m))
    (ζ : Site m × Fin 4 × Fin 4 → ℝ) (U : Config N m) :
    plaquetteAction (fun p ↦ if p ∈ {p ∈ plaquettesIn W | ζ p ≠ 0} then ζ p else 0) U =
      plaquetteActionOn W ζ U := by
  rw [← plaquetteActionOn_eq_plaquetteAction (W := W) fun p hp ↦ ite_eq_right fun h ↦
    (hp (mem_plaquettesIn.1 (mem_filter.1 h).1).2).elim]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hζp : ζ p = 0
  · simp [hζp]
  · simp [hζp, hp]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The parts of the Wilson terms** (Core, the first lines of the proof of `prop:wilson-terms`):
the left side minus the quadratic form is `A(ζ₁, U^r_0) + (A(ζ, U^r_0) - A(ζ, U_0)) - T_K - ρ`, for
the configurations `F` (the Core's `U''_{n,X}`), `F₀` (`U^r_0`) and `U₀`, the first order `T_K`, for
which any `T^♮` is subtracted and added, the value `s` of the quadratic form and the remainder `ρ`
of the expansion at `U₀`. -/
theorem Label.IsSmallOld.abs_wilsonTerms_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (W : Finset (Site C.size)) (F F₀ U₀ : Config N C.size) (g s : ℝ) (T T' : ℂ)
    (h₀ : 0 ≤ (plaquetteActionOn W (ℓ.boxOldActionWeight P X) F₀).re) :
    |g⁻¹ ^ 2 * (plaquetteActionOn W (ℓ.boxActionWeight X) F₀).re -
        g⁻¹ ^ 2 * (plaquetteActionOn W (ℓ.boxShellActionWeight P X) F).re + g⁻¹ ^ 2 / 2 * s| ≤
      g⁻¹ ^ 2 * ((plaquetteActionOn W (ℓ.boxOldActionWeight P X) F₀).re +
        |(plaquetteActionOn W (ℓ.boxShellActionWeight P X) U₀).re -
          (plaquetteActionOn W (ℓ.boxShellActionWeight P X) F₀).re| + ‖T - T'‖ + ‖T'‖ +
        ‖plaquetteActionOn W (ℓ.boxShellActionWeight P X) F -
          plaquetteActionOn W (ℓ.boxShellActionWeight P X) U₀ - T - ((1 / 2 * s : ℝ) : ℂ)‖) := by
  have hsplit : (plaquetteActionOn W (ℓ.boxActionWeight X) F₀).re =
      (plaquetteActionOn W (ℓ.boxOldActionWeight P X) F₀).re +
        (plaquetteActionOn W (ℓ.boxShellActionWeight P X) F₀).re := by
    simp only [plaquetteActionOn, Complex.re_sum, Complex.re_ofReal_mul, ← sum_add_distrib,
      hX.boxActionWeight_eq_add, add_mul]
  generalize plaquetteActionOn W (ℓ.boxShellActionWeight P X) F = A at *
  generalize plaquetteActionOn W (ℓ.boxShellActionWeight P X) U₀ = A₀ at *
  generalize plaquetteActionOn W (ℓ.boxShellActionWeight P X) F₀ = A₁ at *
  have hT : |T.re| ≤ ‖T - T'‖ + ‖T'‖ :=
    (Complex.abs_re_le_norm T).trans (norm_le_norm_sub_add T T')
  have hρ := Complex.abs_re_le_norm (A - A₀ - T - ((1 / 2 * s : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at hρ
  have key : |(plaquetteActionOn W (ℓ.boxActionWeight X) F₀).re - A.re + 1 / 2 * s| ≤
      (plaquetteActionOn W (ℓ.boxOldActionWeight P X) F₀).re + |A₀.re - A₁.re| + ‖T - T'‖ + ‖T'‖ +
        ‖A - A₀ - T - ((1 / 2 * s : ℝ) : ℂ)‖ := by
    rw [hsplit, abs_le]
    constructor <;>
      linarith [abs_le.1 hT, abs_le.1 hρ, neg_abs_le (A₀.re - A₁.re), le_abs_self (A₀.re - A₁.re)]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left key (sq_nonneg g⁻¹))
  rw [← abs_of_nonneg (sq_nonneg g⁻¹), ← abs_mul, abs_of_nonneg (sq_nonneg g⁻¹)]
  congr 1
  ring

/-- **The parts of the Wilson terms are within the four numbers of `η_W`** (Core, the proof of
`prop:wilson-terms`): the arithmetic, with `Y = (MR)⁴N`, `Y' = (LMR)⁴N`, `l = L^{-2N}`,
`m₆ = M⁶ε`, `m₇ = M⁷ε`, `e = e^{-cMR_n}`, and `a = a_⋆`. -/
private theorem wilsonTerms_parts_le
    {a δ m₆ m₇ l e e₆ e₇ η Y v ν A₀ F₀ S₀ B E C₆ C₇ C₈ t₁ t₂ t₆ t₇ t₈ : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hm₆ : 0 ≤ m₆) (hm₆a : m₆ ≤ a)
    (hm₇ : 0 ≤ m₇) (hl : 0 ≤ l) (hl₁ : l ≤ 1) (he : 0 ≤ e) (he₆ : e₆ ≤ e) (he₇ : e₇ ≤ e)
    (hη : η ≤ F₀ * (a * e)) (hY : 0 ≤ Y) (hν : 1 ≤ ν) (hYv : Y ≤ v ^ 4 * ν) (hA₀ : 0 ≤ A₀)
    (hF₀ : 0 ≤ F₀) (hS₀ : 0 ≤ S₀) (hB : 0 ≤ B) (hE : 0 ≤ E) (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇)
    (hC₈ : 0 ≤ C₈) (h₁ : t₁ ≤ 300 * (100 * v) ^ 4 * (E * m₇ * l) ^ 2)
    (h₂ : t₂ ≤ 2 * B * a * η * (S₀ * Y)) (h₆ : t₆ ≤ C₆ * Y * δ * (m₆ * e₆ + E * m₇ * l))
    (h₇ : t₇ ≤ C₇ * Y * (2 * a) * δ * e₇)
    (h₈ : t₈ ≤ C₈ * Y * (δ ^ 3 + (A₀ * m₆ + η) * δ ^ 2)) :
    t₁ + t₂ + t₇ + t₆ + t₈ ≤
      (C₈ * (1 + A₀ + F₀) + (300 * 100 ^ 4 * E ^ 2 + C₆ * E) +
        (2 * B * F₀ * S₀ + 2 * C₇ + C₆)) *
      (Y * (δ ^ 3 / a) + v ^ 4 * ν * m₇ * (δ + m₇) * l + Y * (m₆ * δ ^ 2) + Y * (a * e)) := by
  have hv : 0 ≤ v ^ 4 := by positivity
  have hae : 0 ≤ a * e := by positivity
  set Xa := Y * (δ ^ 3 / a) with hXa
  set Xb := v ^ 4 * ν * m₇ * (δ + m₇) * l with hXb
  set Xc := Y * (m₆ * δ ^ 2) with hXc
  set Xd := Y * (a * e) with hXd
  have hXa₀ : 0 ≤ Xa := by positivity
  have hXb₀ : 0 ≤ Xb := by positivity
  have hXc₀ : 0 ≤ Xc := by positivity
  have hXd₀ : 0 ≤ Xd := by positivity
  have b₁ : t₁ ≤ 300 * 100 ^ 4 * E ^ 2 * Xb := by
    refine h₁.trans ?_
    have h : v ^ 4 * m₇ ^ 2 * l ^ 2 ≤ Xb := by
      calc v ^ 4 * m₇ ^ 2 * l ^ 2 = v ^ 4 * 1 * m₇ * (0 + m₇) * (l * l) := by ring
        _ ≤ v ^ 4 * ν * m₇ * (δ + m₇) * (l * 1) := by gcongr
        _ = Xb := by rw [hXb, mul_one]
    calc _ = 300 * 100 ^ 4 * E ^ 2 * (v ^ 4 * m₇ ^ 2 * l ^ 2) := by ring
      _ ≤ _ := by gcongr
  have b₂ : t₂ ≤ 2 * B * F₀ * S₀ * Xd := by
    calc t₂ ≤ 2 * B * a * η * (S₀ * Y) := h₂
      _ ≤ 2 * B * 1 * (F₀ * (a * e)) * (S₀ * Y) := by
        have : a * η ≤ 1 * (F₀ * (a * e)) :=
          (mul_le_mul_of_nonneg_left hη ha.le).trans
            (mul_le_mul_of_nonneg_right ha₁ (by positivity))
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * B * (S₀ * Y))
        linarith
      _ = _ := by rw [hXd]; ring
  have b₇ : t₇ ≤ 2 * C₇ * Xd := by
    calc t₇ ≤ C₇ * Y * (2 * a) * δ * e₇ := h₇
      _ ≤ C₇ * Y * (2 * a) * 1 * e := by
        refine (mul_le_mul_of_nonneg_left he₇ (by positivity)).trans ?_
        gcongr
      _ = _ := by rw [hXd]; ring
  have b₆ : t₆ ≤ C₆ * Xd + C₆ * E * Xb := by
    have h : Y * δ * m₇ * l ≤ Xb := by
      calc Y * δ * m₇ * l ≤ v ^ 4 * ν * (δ + m₇) * m₇ * l := by
            gcongr
            linarith
        _ = Xb := by rw [hXb]; ring
    have h' : Y * δ * (m₆ * e₆) ≤ Xd := by
      calc Y * δ * (m₆ * e₆) ≤ Y * δ * (m₆ * e) := by gcongr
        _ ≤ Y * 1 * (a * e) := by gcongr
        _ = Xd := by rw [hXd, mul_one]
    calc t₆ ≤ C₆ * Y * δ * (m₆ * e₆ + E * m₇ * l) := h₆
      _ = C₆ * (Y * δ * (m₆ * e₆)) + C₆ * E * (Y * δ * m₇ * l) := by ring
      _ ≤ _ := by gcongr
  have b₈ : t₈ ≤ C₈ * Xa + C₈ * A₀ * Xc + C₈ * F₀ * Xd := by
    have h : Y * δ ^ 3 ≤ Xa := by
      rw [hXa]
      gcongr
      exact le_div_self (by positivity) ha ha₁
    have h' : Y * (η * δ ^ 2) ≤ F₀ * Xd := by
      calc Y * (η * δ ^ 2) ≤ Y * (F₀ * (a * e) * 1) := by
            gcongr
            exact pow_le_one₀ hδ hδ₁
        _ = _ := by rw [hXd]; ring
    calc t₈ ≤ C₈ * Y * (δ ^ 3 + (A₀ * m₆ + η) * δ ^ 2) := h₈
      _ = C₈ * (Y * δ ^ 3) + C₈ * A₀ * Xc + C₈ * (Y * (η * δ ^ 2)) := by rw [hXc]; ring
      _ ≤ C₈ * Xa + C₈ * A₀ * Xc + C₈ * (F₀ * Xd) := by gcongr
      _ = _ := by ring
  set S := Xa + Xb + Xc + Xd
  have hS {k X : ℝ} (hk : 0 ≤ k) (hX : X ≤ S) : k * X ≤ k * S := mul_le_mul_of_nonneg_left hX hk
  have ha' : Xa ≤ S := by linarith
  have hb' : Xb ≤ S := by linarith
  have hc' : Xc ≤ S := by linarith
  have hd' : Xd ≤ S := by linarith
  linarith [hS hC₈ ha', hS (mul_nonneg hC₈ hA₀) hc', hS (mul_nonneg hC₈ hF₀) hd',
    hS (by positivity : 0 ≤ 300 * 100 ^ 4 * E ^ 2) hb', hS (mul_nonneg hC₆ hE) hb',
    hS (by positivity : 0 ≤ 2 * B * F₀ * S₀) hd', hS (by positivity : 0 ≤ 2 * C₇) hd', hS hC₆ hd']

variable [ConnectedSpace G.carrier] {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The Wilson terms of a treated component** (Core, `prop:wilson-terms`, `eq:wilson-terms`, at a
gauge field `V` and real fields `B'`, `B_j`, `F`).  Let `K` and `Kd` be numbers of `thm:minimiser`
and `lem:support-moved-minimiser`, `c₉`, `B₈`, `c₁₀` numbers of `prop:free-data` and
`prop:box-general`, and `Q` numbers with which `lem:two-minimisers`(ii) holds at `K` and `Kd`.
There are `a₀ > 0` (the `a_∘` of `eq:a-star`), `δ > 0`, `C₀ ≥ 0` and `c > 0`, and for every
`a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0`, none of which depends on `M`, on the lattice, on
the label or on the fields, with the following property.  Let `X` be small and old, let `ε` satisfy
`eq:box-general-smallness` with `c₁₀'`, let the plaquettes of `V`
in `X` be at most `ε`, and let the fields have the bounds of `lem:label-data-real` (`IsRealFields`)
and a size of at most `c_X` (`labelDataSize`).  Then the data of the last stage at `B'` and at `0`
in the place of `B'` have values `W` and `W₀` in `G`, and every continuation `U₀` to the lattice of
the configuration `c^{(N)}_X` for `W₀` is with `W₀` a base of the background field on `X`, with the
radius `2C_da_⋆` and the bound `B₆`.  With the part `K` of the first order at this base for the rows
of `B'` (`DomainSeq.supportBackgroundDeriv`), `ζ = ζ_X(1 - ζ₁)` and `c^{(N)}_X` for `W`,

`|g_n^{-2}A(ζ_X, U^r_0) - g_n^{-2}A(ζ, c^{(N)}_X) + (2g_n²)⁻¹ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|²| ≤ η_W`.

* The condition `C₂₄M⁷ε ≤ c₁₄` of the Core follows from the bound `c_X` of the size, which contains
  `M⁷ε`, for `c_X` small.
* `lem:two-minimisers`(ii) is the hypothesis `MinimiserConstants.TwoMinimisersComparison`.
* `r₁(½, ½ δ₂) ≤ 27 M_c`, with the rate `δ₂` of `Q`, is the condition of `lem:summation` on the
  block size of the sequences of the tests.  The Core meets it by its choice of `M_c` after `δ₂`;
  the sums over the layers in step (5b) need it.
* `lem:support-moved-minimiser` and `lem:two-minimisers`(ii) are assumed at the same `Kd`.  One `Kd`
  serves both: the first holds for all large `C'_d`
  (`MinimiserConstants.eventually_hasSupportMovedMinimiser`), and the second passes from one `Kd` to
  every larger `C'_d` (`MinimiserConstants.TwoMinimisersComparison.of_Cd'_le`).
* The hypotheses on the numbers hold together for `K` and `M_c` beyond thresholds
  (`MinimiserConstants.eventually_exists_wilsonTermsNumbers`).
* `C₀` and `c` are chosen before `a_⋆`.
* For `g_n = 0` both sides are `0` in Lean.

The proof: the parts of the left side (`Label.IsSmallOld.abs_wilsonTerms_le`) are bounded by
`CubeTestParams.BoxLandauProperty.re_plaquetteActionOn_mem_Icc` (step (1)),
`HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_zero_le` (step (2)), the expansion at the
base `HasSupportMovedMinimiser.exists_norm_boxShellAction_expansion_le` (steps (3) to (5a) and (6)),
and for the first order, against that at the background of the box, by
`HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_reference_sub_le` and
`HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_le` (step (5b)). The plaquettes of the base `U₀` on which `ζ` is not zero are at most
`C_α(M⁶ε + a_⋆e^{-cMR_n})(a₀/a_j)²` in the layer `j`. -/
theorem HasSupportMovedMinimiser.exists_wilsonTerms (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ a₀ δ C₀ c Cα : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ 0 ≤ Cα ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W W₀ : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        W₀.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig
          (fun _ _ ↦ 0) F.toComplex ∧
        ∀ U₀ : GField G C.size,
          SupportField.restrict (ℓ.componentSupport X) U₀ =
            hX.realLabelConfig hL 𝔫 W₀ B P.depth →
          (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG
              (ℓ.componentSupport X) 𝔫.cubeTest.a₀v W₀ U₀ (Kd.Cd * (2 * P.aStar)) Kd.B₆ ∧
            (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
              ℓ.boxShellActionWeight P.toOperationParams X p ≠ 0 → (plaqDev U₀ p : ℝ) ≤
                Cα * ((C.M : ℝ) ^ 6 * ε + P.aStar * Real.exp (-(c * (C.M * C.R n)))) *
                  (C.spacing 0 / C.spacing
                    ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2) ∧
            |(𝔫.g n)⁻¹ ^ 2 * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxActionWeight X)
                  ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re -
                (𝔫.g n)⁻¹ ^ 2 * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxShellActionWeight P.toOperationParams X)
                  ((hX.realLabelConfig hL 𝔫 W B P.depth).extend 1).toConfig).re +
                (𝔫.g n)⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
                  ℓ.boxShellActionWeight P.toOperationParams X p * (C.spacing 0 ^ 2 *
                    hs (D1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig
                      ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
                        (ℓ.componentSupport X) W₀ U₀ (Kd.Cd * (2 * P.aStar)) Kd.B₆
                        (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) ^ 2| ≤
              wilsonTermsBound C P n C₀ c (𝔫.g n) ε := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨c₆, C₆, hc₆, hc₆', hC₆, H₆⟩ := hS.exists_norm_fderiv_boxShellAction_le hMc hc hb hQ hsum
  -- the numbers do not matter where there is no lattice
  by_cases hL28 : 28 ≤ L
  swap
  · refine ⟨1, 1, 0, 1, 0, one_pos, one_pos, le_rfl, one_pos, le_rfl, fun a _ _ ↦
      ⟨c₁₀, 1, hc₆.trans_le hc₆', le_rfl, one_pos, fun C hL 𝔫 h𝔫 ↦ ?_⟩⟩
    exact absurd (h𝔫.L_eq ▸ hL) hL28
  obtain ⟨a₁, δ₁, D₁, ha₁, hδ₁, -, H₁⟩ :=
    hS.exists_lastStageReference_realLabelConfig hL28 hK hMc hc hb hs hQ
  obtain ⟨a₂, δ₂, ha₂, hδ₂, H₂⟩ :=
    hS.exists_plaqDev_realLabelConfig_zero_le hL28 hK hMc hc hb hs hQ
  obtain ⟨c₃, C₃, -, -, hb₃, H₃⟩ := hS.exists_isBoxLandauConstants hL28 hK hMc hc.one_le hb
  obtain ⟨a₇, C₇, ha₇, hC₇, H₇⟩ := hS.exists_norm_fderiv_boxShellAction_reference_sub_le hMc hQ
  obtain ⟨a₈, s₈, C₈, ha₈, hs₈, hC₈, H₈⟩ := hS.exists_norm_boxShellAction_expansion_le hMc
  have hc₃ := hb₃.pos
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hCc := Q.Cc_nonneg
  have hδQ := Q.δ₂_pos
  have hCd' := Kd.Cd'_pos
  have hK₁ := K.a₁v_pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  set E := max C₃ 0 / 5 with hE
  have hE₀ : 0 ≤ E := by positivity
  set F₀ := 60 * Q.Cc * Cs * K.B₃ with hF₀
  have hF₀' : 0 ≤ F₀ := by positivity
  set S₀ := 12 * (100 * (L : ℝ) ^ 2) ^ 4 with hS₀
  have hS₀' : 0 ≤ S₀ := by positivity
  set A₀ := K.B₃ * B₈ with hA₀
  have hA₀' : 0 < A₀ := by positivity
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  set Cf := C₈ * (1 + A₀ + F₀) + (300 * 100 ^ 4 * E ^ 2 + C₆ * E) +
    (2 * K.B₃ * F₀ * S₀ + 2 * C₇ + C₆) with hCf
  refine ⟨min a₁ (min a₂ (min (a₇ / 2) (min (a₈ / 2) (min 1
    (min (1 / (1024 * (Real.sqrt N * F₀ + 1))) (K.a₁v / (2 * Kd.Cd'))))))), min δ₁ δ₂, Cf,
    Q.δ₂ / 8, A₀ + F₀, by positivity, lt_min hδ₁ hδ₂, by positivity, by positivity,
    by positivity, fun a ha haa ↦ ?_⟩
  obtain ⟨haa₁, haa₂, haa₇, haa₈, haa₉, haa₃, haa₄⟩ := by simpa only [le_min_iff] using haa
  obtain ⟨c₁, cX₁, hc₁, -, hcX₁, H₁⟩ := H₁ a ha haa₁
  obtain ⟨c₂, cX₂, hc₂, -, hcX₂, H₂⟩ := H₂ a ha haa₂
  refine ⟨min c₆ (min c₁ (min c₂ c₃)), min cX₁ (min cX₂ (min s₈ (min a (min 1
    (min (1 / (1024 * (Real.sqrt N * A₀ + 1))) (min (1 / (512 * (E + 1)))
      (a / ((L : ℝ) ^ 2 * A₀ + 1)))))))), by positivity, (min_le_left _ _).trans hc₆',
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hreal
  subst hPa
  set a := P.aStar
  have hcc₆ : min c₆ (min c₁ (min c₂ c₃)) ≤ c₆ := min_le_left _ _
  have hcc₁ : min c₆ (min c₁ (min c₂ c₃)) ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₂ : min c₆ (min c₁ (min c₂ c₃)) ≤ c₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc₃ : min c₆ (min c₁ (min c₂ c₃)) ≤ c₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the sizes
  obtain ⟨hm₇, hδX, -⟩ := Label.le_of_labelDataSize_le hε.le hsize
  obtain ⟨hs₁, hs₂, -⟩ := by simpa only [le_min_iff] using hsize
  obtain ⟨-, -, -, hma, -, hmA, hmE, hmL⟩ := by simpa only [le_min_iff] using hm₇
  obtain ⟨-, -, hδs, -, hδ1, -⟩ := by simpa only [le_min_iff] using hδX
  have hδ := P.δ'_pos n
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  set m₆ : ℝ := (C.M : ℝ) ^ 6 * ε with hm₆
  set m₇ : ℝ := (C.M : ℝ) ^ 7 * ε with hm₇'
  have hm₆₇ : m₆ ≤ m₇ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  have hm₆0 : 0 < m₆ := by positivity
  have hm₇0 : 0 < m₇ := by positivity
  have hαeq : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε = A₀ * m₆ := by rw [hA₀, hm₆]; ring
  rw [le_div_iff₀ (by positivity)] at haa₃ haa₄ hmA hmE hmL
  have hLα : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) ≤ 2 * a := by
    rw [hαeq, h𝔫.L_eq]
    have := mul_le_mul_of_nonneg_left hm₆₇ (by positivity : 0 ≤ (L : ℝ) ^ 2 * A₀)
    linarith
  -- the data `W` and `W₀`, and the reference field
  obtain ⟨W, hW, HW⟩ := H₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) ((Label.labelDataSize_antitone (min_le_left _ _)).trans hs₁) R V F B' B
      hreal
  obtain ⟨W₀, hW₀, HW₀⟩ := H₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) ((Label.labelDataSize_antitone (min_le_left _ _)).trans hs₁) R V F
      (fun _ _ ↦ 0) B hreal.box_zero
  obtain ⟨W₀', hW₀', H₂⟩ := H₂ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) ((Label.labelDataSize_antitone (min_le_right _ _)).trans hs₂) R V F B
      hreal.box_zero
  obtain rfl : W₀' = W₀ := Data.toComplex_injective (hW₀'.trans hW₀.symm)
  refine ⟨W, W₀', hW, hW₀, fun U₀ hU₀ ↦ ?_⟩
  obtain ⟨hr₁, -⟩ := HW _ hδ.le le_rfl fun i hi b hb ↦ (hreal.box i hi b hb).2
  obtain ⟨hr₀, -⟩ := HW₀ 0 le_rfl hδ.le fun _ _ _ _ ↦ norm_zero.le
  have hCd'₁ : 1 ≤ Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have hεa : Kd.Cd' * (2 * a) ≤ K.a₁v := by linarith
  have hεa₁ : 2 * a ≤ K.a₁v := (le_mul_of_one_le_left (by positivity) hCd'₁).trans hεa
  have hMS := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  set Fr : GField G C.size := (ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1 with hFr
  have hFrZ : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) Fr =
      ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V := SupportField.restrict_extend _ _
  obtain ⟨hpl, hact⟩ := H₂ Fr U₀ hFrZ hU₀
  rw [hX.realLabelConfig_depth hL 𝔫] at hU₀ ⊢
  have hmin : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W₀'
      (SupportField.restrict _ U₀) :=
    hU₀ ▸ hMS.minimalOrbit.isMinimal_of_isCritical hMS.two_mul_L_le hMS.containsLayerBlocks
      hr₀.a_nonneg (hεa₁.trans h𝔫.a₁v_eq.ge) hr₀.isRegularData
      (Label.IsSmallOld.isCritical_localMinimiser h𝔫 hεa₁ hr₀.isRegularData).1
  refine ⟨hS.isSupportBackgroundBase_of_isMinimal hMc h𝔫 h𝔫.eMc_eq.ge le_rfl
    (h𝔫.stageSupport hX hL P.depth) hr₀.a_nonneg hεa hr₀.isRegularData hmin, ?_⟩
  -- the Landau gauge of the background of the box
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hbL : 𝔫.cubeTest.BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
      (ℓ.reducedRegion P.toOperationParams X n) Fr (Kd.trivialRadius K.a₁v) Kd.B₆ (E * m₇) := by
    have hF' := hFrZ
    rw [Label.boxMinimiserAt, h𝔫.cubeTest_eq, ht] at hF'
    rw [h𝔫.cubeTest_eq]
    refine (H₃ C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ .mean n ℓ P.toOperationParams X hX ε hε
      (h16.trans (by linarith)) (h5.trans (by linarith)) V hreal.plaqSmallOn R.perm
      (fun μ ↦ decide (R.sign μ = 1)) Fr hF').mono ?_
    rw [hE, hm₇', mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by gcongr; exact le_max_left _ _) hm₇0.le
  have hb₀ : 0 ≤ E * m₇ := by positivity
  have hb₁ : E * m₇ ≤ 1 / 512 := by linarith
  -- the plaquettes of the base
  set h := P.oldOrder n
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  set Z := (C.pi n ℓ.ord_le).unionSites X with hZ
  set ζ := ℓ.boxShellActionWeight P.toOperationParams X with hζ
  set η := Q.lastStageComparisonBound C Cs (K.B₃ * a) h with hη
  set En := Real.exp (-(Q.δ₂ / 8 * (C.M * C.R n))) with hEn
  have hRR : (C.R n : ℝ) ≤ C.R h := by
    exact_mod_cast CubeSystem.R_le_R (P.oldOrder_le n) ℓ.ord_le
  have hMR : (C.M : ℝ) * C.R n ≤ C.M * C.R h := by gcongr
  have hMR₀ : (0 : ℝ) ≤ C.M * C.R n := by positivity
  have hEn₀ : 0 < En := Real.exp_pos _
  have hexp {c x : ℝ} (hc : Q.δ₂ / 8 ≤ c) (hx : (C.M : ℝ) * C.R n ≤ x) :
      Real.exp (-(c * x)) ≤ En :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul hc hx hMR₀ (by linarith)))
  have hηEn : η ≤ F₀ * (a * En) := by
    have := mul_le_mul_of_nonneg_left (hexp (by linarith : Q.δ₂ / 8 ≤ Q.δ₂ / 4) hMR)
      (by positivity : 0 ≤ F₀ * a)
    calc η = F₀ * a * Real.exp (-(Q.δ₂ / 4 * (C.M * C.R h))) := by
          rw [hη, LocalisedBackgroundConstants.lastStageComparisonBound, hF₀]
          ring
      _ ≤ _ := by linarith
  have hη₀ : 0 ≤ η := by
    rw [hη, LocalisedBackgroundConstants.lastStageComparisonBound]
    positivity
  have hEn₁ : En ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg (by positivity : 0 ≤ Q.δ₂ / 8) hMR₀
    linarith)
  have hαs : Real.sqrt N * (A₀ * m₆ + η) ≤ 1 / 512 := by
    have e₁ := mul_le_mul_of_nonneg_left hm₆₇ (by positivity : 0 ≤ Real.sqrt N * A₀)
    have e₂ := mul_le_mul_of_nonneg_left
      (hηEn.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha.le hEn₁) hF₀')) hN.le
    linarith
  have hshell {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn Z) (hζp : ζ p ≠ 0) :
      plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.r n ℓ.ord_le).shrinkSites Z 1 ∧
        ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X h 2 := by
    have := hX.plaqCorners_subset_boxShellRegion (mem_plaquettesIn.1 hp).1.ne hζp
    exact ⟨fun x hx ↦ (mem_sdiff.1 (this hx)).1, fun hW ↦
      (mem_sdiff.1 (this (mem_plaqCorners_self ..))).2 (hW (mem_plaqCorners_self ..))⟩
  have hlay (p : Site C.size × Fin 4 × Fin 4) : D.plaqMinLayer p ≤ n ∧
      plaqCorners p.1 p.2.1 p.2.2 ⊆ D.Ω (D.plaqMinLayer p) :=
    ⟨(D.plaqMinLayer_le_sc (mem_plaqCorners_self ..)).trans (hX.sc_le hL 𝔫 _),
      D.plaqCorners_subset_Ω_plaqMinLayer p⟩
  have hP (p) (hp : p ∈ plaquettesIn Z) (hζp : ζ p ≠ 0) : (plaqDev U₀ p : ℝ) ≤
      (A₀ * m₆ + η) * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 2 := by
    rw [← hαeq]
    exact (hpl p hp (hshell hp hζp).1 (hshell hp hζp).2 _ (hlay p).1 (hlay p).2).2
  refine ⟨fun p hp hζp ↦ (hP p hp hζp).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)), ?_⟩
  · have e₁ : 0 ≤ A₀ * (a * En) := by positivity
    have e₂ : 0 ≤ F₀ * m₆ := by positivity
    linarith only [hηEn, e₁, e₂]
  -- the counts
  set Y : ℝ := (C.M * C.R (h + 1)) ^ 4 * P.depth with hY
  have hY₀ : 0 ≤ Y := by positivity
  have hS := hX.sum_boxShellActionWeight_mul_le hL 𝔫 Z
  -- step (2): the action of the base and that of the background of the box
  have hstep₂ : |(plaquetteActionOn Z ζ U₀.toConfig).re - (plaquetteActionOn Z ζ Fr.toConfig).re| ≤
      2 * K.B₃ * a * η * (S₀ * Y) := by
    have key := hact {p ∈ plaquettesIn Z | ζ p ≠ 0} (filter_subset _ _)
      (fun p hp ↦ hshell (mem_filter.1 hp).1 (mem_filter.1 hp).2) ζ D.plaqMinLayer fun p _ ↦ hlay p
    rw [plaquetteAction_ite_mem_filter, plaquetteAction_ite_mem_filter] at key
    refine key.trans ((mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun _ _ _ ↦ by positivity).trans hS) (by positivity)).trans ?_)
    rw [hS₀, hY, h𝔫.L_eq]
    exact le_of_eq (by ring)
  -- the expansion at the base
  have h₈ := H₈ C hL 𝔫 h𝔫 n ℓ P X hX (2 * a) (by positivity) (by linarith) W₀' W U₀
    hr₀.isRegularData hr₁.isRegularData hmin B' (P.δ' n) hδ hδs hreal.box
    (Label.IsSmallOld.eqOnLayers_expMul_boxLieField _ hW hW₀ fun i hi b hb ↦
      (hreal.box i hi b hb).1) (A₀ * m₆ + η) (by positivity) hαs hP
  -- the first order at the base
  have h₇ := H₇ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX (2 * a) _ _ (by positivity) (by linarith) hLα W₀' _ U₀
    hr₀ hU₀ B' (P.δ' n) hδ.le hreal.box
  have h₆ := H₆ C hL 𝔫 h𝔫 n ℓ P X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V
    hreal.plaqSmallOn R Fr hFrZ _ _ (E * m₇) hb₀ hb₁ hbL
    (ℓ.boxGaugeAt P X 𝔫 Fr) (fun x hx ↦ ℓ.boxGaugeAt_eq_one_of_notMem hx) (2 * a) hLα hεa B'
    (P.δ' n) hδ.le hreal.box
  have h₁ := CubeTestParams.BoxLandauProperty.re_plaquetteActionOn_mem_Icc hX hbL hb₁ Z
  have hν : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hYY' : Y ≤ (C.L * C.M * C.R (h + 1)) ^ 4 * P.depth := by
    rw [hY, mul_assoc (C.L : ℝ)]
    have h₀ : (0 : ℝ) ≤ C.M * C.R (h + 1) := by positivity
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₀ (le_mul_of_one_le_left h₀ hL₁) 4) (Nat.cast_nonneg _)
  have hparts := wilsonTerms_parts_le (l := (C.L : ℝ)⁻¹ ^ (2 * P.depth)) (e := En)
    (B := K.B₃) (S₀ := S₀) ha haa₉ hδ.le hδ1 hm₆0.le (hm₆₇.trans hma) hm₇0.le (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL₁)) hEn₀.le
    (hexp (by linarith : Q.δ₂ / 8 ≤ 3 / 2 * Q.δ₂) le_rfl) (hexp le_rfl hMR) hηEn hY₀ hν hYY'
    hA₀'.le hF₀' hS₀' hB₃.le hE₀ hC₆ hC₇ hC₈ h₁.2 hstep₂ (h₆.trans_eq ?_) (h₇.trans_eq ?_)
    (h₈.trans_eq ?_)
  · rw [wilsonTermsBound_eq]
    exact (hX.abs_wilsonTerms_le Z _ Fr.toConfig U₀.toConfig (𝔫.g n) _ _ _ h₁.1).trans
      (mul_le_mul_of_nonneg_left hparts (sq_nonneg _))
  · rw [hY]; ring
  · rw [hY]; ring
  · rw [hY]; ring

end CoreLean.WilsonLoop
