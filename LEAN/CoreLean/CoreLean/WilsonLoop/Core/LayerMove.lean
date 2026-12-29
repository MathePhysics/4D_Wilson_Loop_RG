module

public import CoreLean.RetainedAdmissiblePairTransports
public import CoreLean.WilsonLoop.Core.ChartTranslation
public import CoreLean.WilsonLoop.Core.ComplexComparison
public import CoreLean.WilsonLoop.Core.ComplexMinimiserMove

/-!
# Moves of a configuration in the units of the layers — `lem:wilson-configurations`

A configuration `U` on a support `W` of a sequence of domains is a move of `V` if
`U = (e^{ia₀H}V)^w` on the bonds in `W`, with a complex gauge transformation `w` and a form `H` with
values in `𝔤^c`.  `lem:wilson-configurations` of the Core states this for the configurations of the
Wilson part at two pairs, with `a_i‖H(x)‖ + ‖w(x) - 1‖ ≤ t` at the sites `x` of the layer `i` near a
component.  Here the bound `t` is a function of the site, so that a bound which is good near the
component and poor far from it is one statement.

* `DomainSeq.IsLayerMove`: the move with this bound of the sizes.
* `DomainSeq.IsSmoothLayerMove`: the same with the first differences, `a_i²‖∇_V H‖ ≤ t`.  The bounds
  of the action of a moved configuration (`lem:weighted-action`) read them.

**Two moves of one configuration.**  If `U₁` and `U₂` are moves of `V`, then `U₂` is a move of `U₁`
(`IsLayerMove.exists_relative`): with `e^{ia₀A'} = e^{ia₀H₂}e^{-ia₀H₁}` on each bond,
`U₂ = (e^{ia₀A}U₁)^{w₂w₁⁻¹}`, `A = Ad_{w₁}A'`, as in the proof of `lem:two-moves-comparison`; the
model is `RetainedVariational.retained_two_moves_relative`, on the whole lattice.  The form is at
most `5‖H₂ - H₁‖`, the size of the move at most a multiple of `t₁ + t₂`.  The first differences are
not controlled, as those of `w₁` are not: a bound of the action at `U₂` and `U₁` is taken from the
two smooth moves of `V`, the action being invariant under `w₁` and `w₂`.

**The use for `lem:wilson-configurations`.**  There `U₁` and `U₂` are a configuration of the Wilson
part at the pairs `P₀` and `P`, and `V` is the configuration of the common centre.  The size
`C_m b₀` of the lemma then needs both moves from the centre to be `O(b₀)` near the component, the
one at the real pair `P₀` as well.  The Core bounds only the difference of the rows,
`B_P - B_{P₀}`; the bound of `B_{P₀}` comes from (E3) of `def:evaluation-pairs` at `P₀`, which
bounds the averages of each pair against those of the gauge field of its base, and from
`lem:label-data-complex`, which bounds the data of the label at each pair against those at the
centre.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsLayerMove.exists_relative`: two moves of one configuration;
  `CoreLean.WilsonLoop.DomainSeq.exists_isLayerMove_of_smooth`: two smooth moves of the same sizes.
* `CoreLean.WilsonLoop.DomainSeq.IsMovedConfig.exists_isSmoothLayerMove`,
  `CoreLean.WilsonLoop.IsComplexComparisonMove.isSmoothLayerMove`: the moves of
  `lem:label-data-complex` and of `prop:comparison` are smooth moves.

## References

* Core, `lem:wilson-configurations`, `lem:two-moves-comparison`, `lem:product`, `eq:comparison`,
  `eq:moved-minimiser`, `lem:weighted-action`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

/-- **`U = (e^{ia₀H}V)^w` on `W`, with sizes in the units of the layers** (Core,
`lem:wilson-configurations`): on the bonds in `W` the configuration `U` is the move of `V` by the
form `H` with values in `𝔤^c` and the gauge transformation `w` with values in `G^c` (`IsFormMove`),
and `a_i‖H(x)‖ + ‖w(x) - 1‖ ≤ t(x)` at the sites `x ∈ W` of the layer `i` of the sequence.

`H ∈ 𝔤^c` and `w ∈ G^c` are asked at all sites.  Nothing is lost by this: off `W` one may replace
`H` by `0` and `w` by `1`, as the identity and the sizes read them at the sites of `W` only. -/
structure IsLayerMove (G : GaugeGroup N) (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V : Config N S.size) (t : Site S.size → ℝ) (H : Form1 N S.size) (w : Site S.size → GLN)
    (U : Config N S.size) : Prop extends IsFormMove G W (S.spacing 0) V H w U where
  /-- The size at a site, in the unit of its layer. -/
  size_le : ∀ x ∈ W,
    S.spacing (D.toDomSeq.sc x) * ‖fun μ ↦ H μ x‖ + ‖(w x : Mat) - 1‖ ≤ t x

/-- **A move with the first differences of its form** (Core, `eq:moved-minimiser`,
`eq:background-bounds`): moreover `a_i²‖(D_{V,ν}H_μ)(x)‖ ≤ t(x)` on the bonds in `W` with the first
end `x` in the layer `i`. -/
structure IsSmoothLayerMove (G : GaugeGroup N) (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V : Config N S.size) (t : Site S.size → ℝ) (H : Form1 N S.size) (w : Site S.size → GLN)
    (U : Config N S.size) : Prop extends D.IsLayerMove G W V t H w U where
  /-- The first differences of the form, in the unit of the layer. -/
  gradient_le : ∀ ν μ x, (ν, x) ∈ bondsIn W →
    S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V ν (H μ) x‖ ≤ t x

variable {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V' U U' : Config N S.size}
  {t t' : Site S.size → ℝ} {H : Form1 N S.size} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### Change of the support, of the bound and of the configurations -/

/-- A move on `W` is one on a smaller set, and with a larger bound there. -/
theorem IsLayerMove.mono (h : D.IsLayerMove G W V t H w U) (hW : W' ⊆ W)
    (ht : ∀ x ∈ W', t x ≤ t' x) : D.IsLayerMove G W' V t' H w U where
  toIsFormMove := h.toIsFormMove.mono hW
  size_le x hx := (h.size_le x (hW hx)).trans (ht x hx)

/-- A smooth move on `W` is one on a smaller set, and with a larger bound there. -/
theorem IsSmoothLayerMove.mono (h : D.IsSmoothLayerMove G W V t H w U) (hW : W' ⊆ W)
    (ht : ∀ x ∈ W', t x ≤ t' x) : D.IsSmoothLayerMove G W' V t' H w U where
  toIsLayerMove := h.toIsLayerMove.mono hW ht
  gradient_le ν μ x hx := (h.gradient_le ν μ x (bondsIn_mono hW hx)).trans
    (ht x (mem_bondsIn.1 hx).1)

/-- A move reads the two configurations on the bonds in `W`. -/
theorem IsLayerMove.congr (h : D.IsLayerMove G W V t H w U) (hV : EqOnBondsIn W V V')
    (hU : EqOnBondsIn W U U') : D.IsLayerMove G W V' t H w U' where
  toIsFormMove := h.toIsFormMove.congr hV hU
  size_le := h.size_le

/-- A smooth move reads the two configurations on the bonds in `W`. -/
theorem IsSmoothLayerMove.congr (h : D.IsSmoothLayerMove G W V t H w U) (hV : EqOnBondsIn W V V')
    (hU : EqOnBondsIn W U U') : D.IsSmoothLayerMove G W V' t H w U' where
  toIsLayerMove := h.toIsLayerMove.congr hV hU
  gradient_le ν μ x hx := by
    have hx' : V' ν x = V ν x := (hV (ν, x) hx).symm
    rw [Dfw, hx']
    exact h.gradient_le ν μ x hx

/-! ### The two sizes -/

/-- The bound of the sizes is not negative on `W`. -/
theorem IsLayerMove.bound_nonneg (h : D.IsLayerMove G W V t H w U) {x : Site S.size}
    (hx : x ∈ W) : 0 ≤ t x :=
  (add_nonneg (mul_nonneg (S.spacing_pos _).le (norm_nonneg _)) (norm_nonneg _)).trans
    (h.size_le x hx)

/-- The size of the form of a move, in the unit of the layer. -/
theorem IsLayerMove.mul_norm_form_le (h : D.IsLayerMove G W V t H w U) {x : Site S.size}
    (hx : x ∈ W) : S.spacing (D.toDomSeq.sc x) * ‖fun μ ↦ H μ x‖ ≤ t x :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h.size_le x hx)

/-- The size of the form of a move, in the unit of the fine lattice. -/
theorem IsLayerMove.spacing_zero_mul_norm_form_le (h : D.IsLayerMove G W V t H w U)
    {x : Site S.size} (hx : x ∈ W) : S.spacing 0 * ‖fun μ ↦ H μ x‖ ≤ t x :=
  (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
    (h.mul_norm_form_le hx)

/-- The distance of the gauge transformation of a move from the identity. -/
theorem IsLayerMove.norm_gauge_sub_one_le (h : D.IsLayerMove G W V t H w U) {x : Site S.size}
    (hx : x ∈ W) : ‖(w x : Mat) - 1‖ ≤ t x :=
  (le_add_of_nonneg_left (mul_nonneg (S.spacing_pos _).le (norm_nonneg _))).trans (h.size_le x hx)

/-! ### Two moves of one configuration -/

/-- **Two moves of one configuration** (Core, `lem:wilson-configurations`; the construction of the
proof of `lem:two-moves-comparison`): if `U₁ = (e^{ia₀H₁}V)^{w₁}` and `U₂ = (e^{ia₀H₂}V)^{w₂}` on
`W` with sizes `t₁, t₂ ≤ 1/32` in the units of the layers, then `U₂ = (e^{ia₀A}U₁)^{w₂w₁⁻¹}` on
`W`, of the size `32(t₁ + t₂)`.  Where `t₁, t₂ ≤ 1/256`, the form `A` is at most `5‖H₂ - H₁‖`, the
bound by the difference of the two moves of `lem:two-moves-comparison`. -/
theorem IsLayerMove.exists_relative [NeZero N] (hG : G.LieInput) {t₁ t₂ : Site S.size → ℝ}
    {H₁ H₂ : Form1 N S.size} {w₁ w₂ : Site S.size → GLN}
    {U₁ U₂ : Config N S.size} (h₁ : D.IsLayerMove G W V t₁ H₁ w₁ U₁)
    (h₂ : D.IsLayerMove G W V t₂ H₂ w₂ U₂) (ht₁ : ∀ x ∈ W, t₁ x ≤ 1 / 32)
    (ht₂ : ∀ x ∈ W, t₂ x ≤ 1 / 32) :
    ∃ A, D.IsLayerMove G W U₁ (fun x ↦ 32 * (t₁ x + t₂ x)) A (fun x ↦ w₂ x * (w₁ x)⁻¹) U₂ ∧
      ∀ x ∈ W, t₁ x ≤ 1 / 256 → t₂ x ≤ 1 / 256 → ∀ μ, ‖A μ x‖ ≤ 5 * ‖H₂ μ x - H₁ μ x‖ := by
  classical
  have ha₀ := S.spacing_pos 0
  have ha₀' : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast ha₀.ne'
  -- the two exponents at a site and their product
  let X (H : Form1 N S.size) (x : Site S.size) (μ : Fin 4) : Mat := (S.spacing 0 : ℂ) • H μ x
  let Ψ (x : Site S.size) : Fin 4 → Mat := chartTranslation (-X H₁ x) (X H₂ x)
  have hX {H : Form1 N S.size} {t : Site S.size → ℝ} {w : Site S.size → GLN} {U : Config N S.size}
      (h : D.IsLayerMove G W V t H w U) {x : Site S.size} (hx : x ∈ W) :
      ‖X H x‖ ≤ S.spacing 0 * ‖fun μ ↦ H μ x‖ ∧ S.spacing 0 * ‖fun μ ↦ H μ x‖ ≤ t x :=
    ⟨(norm_smul_le (S.spacing 0 : ℂ) fun μ ↦ H μ x).trans_eq (by
      rw [Complex.norm_real, Real.norm_of_nonneg ha₀.le]), h.spacing_zero_mul_norm_form_le hx⟩
  have hsmall {x : Site S.size} (hx : x ∈ W) : ‖-X H₁ x‖ ≤ 1 / 32 ∧ ‖X H₂ x‖ ≤ 1 / 32 :=
    ⟨by rw [norm_neg]; linarith [hX h₁ hx, ht₁ x hx], by linarith [hX h₂ hx, ht₂ x hx]⟩
  have hΨ {x : Site S.size} (hx : x ∈ W) (μ : Fin 4) :
      expU (Complex.I • Ψ x μ) = expU (Complex.I • X H₂ x μ) * (expU (Complex.I • X H₁ x μ))⁻¹ := by
    rw [expU_chartTranslation (hsmall hx).1 (hsmall hx).2, Pi.neg_apply, smul_neg,
      RetainedSmallField.expU_neg]
  -- the inverse of `w₁`
  have hw₁ {x : Site S.size} (hx : x ∈ W) :
      ‖(w₁ x : Mat)‖ ≤ 33 / 32 ∧ ‖(((w₁ x)⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    have hr₁ : ‖(w₁ x : Mat) - 1‖ ≤ 1 / 32 := (h₁.norm_gauge_sub_one_le hx).trans (ht₁ x hx)
    have := (CubeGaugeArith.norm_inv_sub_one_le (w₁ x : Mat) (by linarith)).2.1
    rw [Ring.inverse_unit] at this
    exact ⟨by linarith [norm_le_norm_add_norm_sub' (w₁ x : Mat) 1, norm_one (α := Mat)], this⟩
  have hAd {x : Site S.size} (hx : x ∈ W) (μ : Fin 4) {s : ℝ} (hs : ‖Ψ x μ‖ ≤ S.spacing 0 * s) :
      ‖(S.spacing 0 : ℂ)⁻¹ • Ad (w₁ x) (Ψ x μ)‖ ≤ 33 / 16 * s := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le, inv_mul_le_iff₀ ha₀]
    calc _ ≤ ‖(w₁ x : Mat)‖ * ‖Ψ x μ‖ * ‖(((w₁ x)⁻¹ : GLN) : Mat)‖ := GroupMean.norm_Ad_le _ _
      _ ≤ 33 / 32 * (S.spacing 0 * s) * 2 := by
        have := (hw₁ hx).1
        have := (hw₁ hx).2
        have := (norm_nonneg _).trans hs
        gcongr
      _ = _ := by ring
  -- the form is cut off outside `W`, where nothing is known on its size
  refine ⟨fun μ x ↦ if x ∈ W then (S.spacing 0 : ℂ)⁻¹ • Ad (w₁ x) (Ψ x μ) else 0,
    ⟨⟨fun c hc ↦ ?_, fun μ x ↦ ?_, fun x ↦ G.complexified.mul_mem (h₂.gauge_mem_complexified x)
      (G.complexified.inv_mem (h₁.gauge_mem_complexified x))⟩, fun x hx ↦ ?_⟩,
    fun x hx hx₁ hx₂ μ ↦ ?_⟩
  · have hx := (mem_bondsIn.1 hc).1
    rw [h₂.eq_gauge_moveC c hc]
    simp only [Config.gauge, moveC, Pi.smul_apply, ite_eq_left hx, smul_inv_smul₀ ha₀']
    rw [h₁.eq_gauge_moveC c hc, ← Ad_smul, ← expU_conj, hΨ hx]
    simp only [Config.gauge, moveC, Pi.smul_apply, X]
    group
  · split_ifs with hx
    swap
    · exact (G.lieCSubmodule hG).zero_mem
    refine (G.lieCSubmodule hG).smul_mem _ (Ad_mem_lieC hG (h₁.gauge_mem_complexified x) ?_)
    exact (chartTranslation_mem_rowPolydiscC hG (a := 1 / 32) (ρ := 1 / 32) (r := 1)
      ⟨fun μ ↦ (G.lieCSubmodule hG).neg_mem ((G.lieCSubmodule hG).smul_mem _ (h₁.mem_lieC μ x)),
        (hsmall hx).1⟩ ⟨fun μ ↦ (G.lieCSubmodule hG).smul_mem _ (h₂.mem_lieC μ x), (hsmall hx).2⟩
      le_rfl le_rfl (by norm_num)).1 μ
  · simp only [ite_eq_left hx]
    set s₁ := ‖fun μ ↦ H₁ μ x‖
    set s₂ := ‖fun μ ↦ H₂ μ x‖
    have hs₁ : 0 ≤ s₁ := norm_nonneg _
    have hs₂ : 0 ≤ s₂ := norm_nonneg _
    have hΨn : ‖Ψ x‖ ≤ S.spacing 0 * (9 * s₂ + s₁) := by
      refine (norm_chartTranslation_le (hsmall hx).1 (hsmall hx).2).trans ?_
      rw [norm_neg]
      linarith [(hX h₁ hx).1, (hX h₂ hx).1]
    have hA : ‖fun μ ↦ (S.spacing 0 : ℂ)⁻¹ • Ad (w₁ x) (Ψ x μ)‖ ≤ 33 / 16 * (9 * s₂ + s₁) := by
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
        hAd hx μ ((norm_le_pi_norm (Ψ x) μ).trans hΨn)
    have hw : ‖((w₂ x * (w₁ x)⁻¹ : GLN) : Mat) - 1‖ ≤
        2 * (‖(w₁ x : Mat) - 1‖ + ‖(w₂ x : Mat) - 1‖) := by
      have e : ((w₂ x * (w₁ x)⁻¹ : GLN) : Mat) - 1 =
          (((w₂ x : Mat) - 1) - ((w₁ x : Mat) - 1)) * (((w₁ x)⁻¹ : GLN) : Mat) := by
        rw [sub_sub_sub_cancel_right, sub_mul, Units.val_mul, Units.mul_inv]
      rw [e]
      refine (norm_mul_le _ _).trans ?_
      have := norm_sub_le ((w₂ x : Mat) - 1) ((w₁ x : Mat) - 1)
      nlinarith [norm_nonneg (((w₂ x : Mat) - 1) - ((w₁ x : Mat) - 1)), (hw₁ hx).2]
    have hsp := S.spacing_pos (D.toDomSeq.sc x)
    have h₁' := h₁.size_le x hx
    have h₂' := h₂.size_le x hx
    have := mul_le_mul_of_nonneg_left hA hsp.le
    have := mul_nonneg hsp.le hs₁
    have := mul_nonneg hsp.le hs₂
    have := norm_nonneg ((w₁ x : Mat) - 1)
    have := norm_nonneg ((w₂ x : Mat) - 1)
    linarith
  · -- the difference of the two moves
    simp only [ite_eq_left hx]
    have hle {H : Form1 N S.size} {t : Site S.size → ℝ} {w : Site S.size → GLN}
        {U : Config N S.size} (h : D.IsLayerMove G W V t H w U) (ht : t x ≤ 1 / 256) :
        ‖X H x μ‖ ≤ 1 / 256 :=
      (norm_le_pi_norm (X H x) μ).trans ((hX h hx).1.trans ((hX h hx).2.trans ht))
    have hΨd : ‖Ψ x μ‖ ≤ S.spacing 0 * (2 * ‖H₂ μ x - H₁ μ x‖) := by
      refine (RetainedAdmissiblePair.norm_psi_of_difference (X H₁ x μ) (X H₂ x μ) (hle h₁ hx₁)
        (hle h₂ hx₂)).trans_eq ?_
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
      ring
    refine (hAd hx μ hΨd).trans ?_
    linarith [norm_nonneg (H₂ μ x - H₁ μ x)]

/-- **Two configurations which are smooth moves of one configuration** (Core,
`lem:wilson-configurations`), with the same sizes `t`: the second is a move of the first, of the
size `64t`. -/
theorem exists_isLayerMove_of_smooth [NeZero N] (hG : G.LieInput) {U₁ U₂ : Config N S.size}
    (ht : ∀ x ∈ W, t x ≤ 1 / 32) (h₁ : ∃ H w, D.IsSmoothLayerMove G W V t H w U₁)
    (h₂ : ∃ H w, D.IsSmoothLayerMove G W V t H w U₂) :
    ∃ A w, D.IsLayerMove G W U₁ (fun x ↦ 64 * t x) A w U₂ := by
  obtain ⟨H₁, w₁, h₁⟩ := h₁
  obtain ⟨H₂, w₂, h₂⟩ := h₂
  obtain ⟨A, hA, -⟩ := h₁.exists_relative hG h₂.toIsLayerMove ht ht
  exact ⟨A, _, hA.mono subset_rfl fun _ _ ↦ by linarith⟩

/-! ### The moves of the minimisers -/

/-- **The moved configurations of the minimisers are smooth moves** (Core, `eq:moved-minimiser`,
`lem:label-data-complex`), on every support. -/
theorem IsMovedConfig.exists_isSmoothLayerMove {U₀ : GField G S.size} {τ s : ℝ}
    (h : D.IsMovedConfig U₀ τ s U) (W : Finset (Site S.size)) :
    ∃ H w, D.IsSmoothLayerMove G W U₀.toConfig (fun _ ↦ τ + s) H w U := by
  obtain ⟨H, w, hU, hsize, hgrad, hw⟩ := h.exists_form
  refine ⟨H, w, ⟨hU.mono (Finset.subset_univ W), fun x _ ↦ ?_⟩, fun ν μ x _ ↦
    (hgrad ν μ x).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (hw x)))⟩
  have hsp := S.spacing_pos (D.toDomSeq.sc x)
  refine add_le_add ?_ (hw x)
  rw [← le_div_iff₀' hsp]
  exact (pi_norm_le_iff_of_nonneg (div_nonneg ((mul_nonneg hsp.le (norm_nonneg _)).trans
    (hsize 0 x)) hsp.le)).2 fun μ ↦ (le_div_iff₀' hsp).2 (hsize μ x)

end DomainSeq

/-- **The moves of `prop:comparison` are smooth moves** (Core, the first line of `eq:comparison`
with `lem:gauged-bound`): with the numbers `C`, `C'` of `HasComparisonBounds` the bound at `x` is
`(1 + C')` times the right side `C Σ_{c'} e^{-δ d(y, c'_-)}‖b(c')‖` of the first line. -/
theorem IsComplexComparisonMove.isSmoothLayerMove [NeZero R] {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V : GField G S.size} {δ C C' : ℝ}
    {b : SequenceIndex.LBond D.toSeqDom → Mat} {U : Config N S.size} {H : Form1 N S.size}
    {w : Site S.size → GLN} (h : IsComplexComparisonMove D W V δ C C' b U H w) :
    D.IsSmoothLayerMove G W V.toConfig (fun x ↦ (1 + C') * (C *
      retainedComparisonMoment D.toSeqDom δ Finset.univ b
        (WalkFamilies.blockPoint (x.cast D.size_eq_N0)))) H w U := by
  refine ⟨⟨h.toIsFormMove, fun x _ ↦ ?_⟩, fun ν μ x _ ↦ ?_⟩
  · have h₁ := h.size_le x
    have h₂ := h.norm_gauge_sub_one_le x
    have hsp := S.spacing_pos (D.toDomSeq.sc x)
    refine (add_le_add (le_trans ?_ h₁) h₂).trans_eq (by ring)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have h₁ := h.size_le x
    have h₂ := (norm_nonneg _).trans (h.norm_gauge_sub_one_le x)
    have hsp := S.spacing_pos (D.toDomSeq.sc x)
    have h₃ := norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
      Dfw (S.spacing 0 : ℂ) V.toConfig i.1 (H i.2) x) (ν, μ)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (S.spacing (D.toDomSeq.sc x)))
    have h₅ : S.spacing (D.toDomSeq.sc x) ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
        Dfw (S.spacing 0 : ℂ) V.toConfig i.1 (H i.2) x‖ ≤
          comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    exact (h₄.trans (h₅.trans h₁)).trans ((le_add_of_nonneg_right h₂).trans_eq (by ring))

end CoreLean.WilsonLoop
