module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction
public import CoreLean.WilsonLoop.Core.TwoAverages

/-!
# The action of two minimisers near a set of plaquettes — `lem:two-minimisers-near`

Two configurations which are critical on one support, for data which differ only on a set `S₂` of
bonds of the layers, have nearly the same action on a set `Π` of plaquettes far from `S₂` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:two-minimisers-near`).  The Wilson part of the
lumped term is a sum of such comparisons (`lem:wilson-tail`, `prop:lumped-real`).

## Main definitions

* `MinimiserConstants.IsOperationClass`: the conditions of `eq:operation-class` on the constant `α`
  of the set `𝔘(α)`, the Core's `2 B₃ a_⋆`.

## Main statements

* `IsCritical.isRegularData_of_mem_regularFields`: the data of a critical configuration in `𝔘(α)`
  are regular (`lem:two-minimisers`(i)).
* `MinimiserConstants.IsTwoMinimisersSetting.symm`: the setting of `lem:two-minimisers`(ii) with the
  two configurations exchanged.
* `MinimiserConstants.TwoMinimisersComparison.abs_plaqDev_sub_le`: `lem:two-minimisers`(ii) in both
  directions.
* `MinimiserConstants.TwoMinimisersComparison.abs_action_sub_le_sum`: the comparison of the actions
  with a weight, an index of the layer and a distance for every plaquette.
* `MinimiserConstants.TwoMinimisersComparison.abs_action_sub_le`: **`lem:two-minimisers-near`**;
  `MinimiserConstants.TwoMinimisersComparison.abs_action_sub_le_add`: the same, with a part of the
  difference of the data near the plaquettes.

## Implementation notes

* **`lem:two-minimisers`(ii)** is the hypothesis `TwoMinimisersComparison`.
* **`2 B₃ a_⋆`** is subject to `eq:operation-class` (`IsOperationClass`), which the Core's proof
  quotes.  The two directions of `lem:two-minimisers`(ii) need both data to be regular with `ε_⋆`;
  for `V₂` this follows from `eq:operation-class` and `lem:two-minimisers`(i).
* **The units of the layers.**  The corners of a plaquette may lie in cells of two layers whose
  indices differ by one (`Blocks.DomSeq.sc_le_succ_of_mem_plaqCorners`), and the bound of the
  plaquette is that of the lower one.  The number `𝒩_Π = ∑_x (a₀/a_{j(x)})⁴`, over the base points
  `x` of the plaquettes of `Π`, is therefore formed with a function `j` for which `j(x)` is at most
  the index of the layer of every corner of the plaquettes of `Π` with the base point `x`.
* **The constant.**  Since both plaquettes are at most `2 B₃ a_⋆ (a₀/a_j)²`, the summand
  `C_p C_c b₂` of the Core's factor `2 B₃ a_⋆ + C_p C_c b₂` is not needed; `abs_action_sub_le_sum`
  is without it.
* **The configurations** on the support are continued off it by any fields, which the action of
  plaquettes of the support does not read.

## References

* Core, `lem:two-minimisers-near`, `lem:two-minimisers`, `eq:operation-class`, `lem:action`(i),
  `def:distance`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator
open _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The actions of two fields with near plaquettes -/

/-- **The actions of two fields whose plaquettes are near each other** (Core, the proof of
`lem:two-minimisers-near`): if on a set `Q` of positive plaquettes `|U_i(∂p) - 1| ≤ α t(p)` for
both fields and `| |U₁(∂p) - 1| - |U₂(∂p) - 1| | ≤ η(p) t(p)`, then
`|A(ζ χ_Q, U₁) - A(ζ χ_Q, U₂)| ≤ α ∑_{p ∈ Q} |ζ(p)| η(p) t(p)²`. -/
theorem abs_re_plaquetteAction_sub_le {n : ℕ} [NeZero n] {Q : Finset (Site n × Fin 4 × Fin 4)}
    (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) (ζ : Site n × Fin 4 × Fin 4 → ℝ) {U₁ U₂ : GField G n} {α : ℝ}
    {t η : Site n × Fin 4 × Fin 4 → ℝ} (h₁ : ∀ p ∈ Q, (plaqDev U₁ p : ℝ) ≤ α * t p)
    (h₂ : ∀ p ∈ Q, (plaqDev U₂ p : ℝ) ≤ α * t p)
    (h : ∀ p ∈ Q, |(plaqDev U₁ p : ℝ) - plaqDev U₂ p| ≤ η p * t p) :
    |(plaquetteAction (fun p ↦ if p ∈ Q then ζ p else 0) U₁.toConfig).re -
        (plaquetteAction (fun p ↦ if p ∈ Q then ζ p else 0) U₂.toConfig).re| ≤
      α * ∑ p ∈ Q, |ζ p| * η p * t p ^ 2 := by
  rw [re_plaquetteAction_ite_eq_sum ζ hQ, re_plaquetteAction_ite_eq_sum ζ hQ, ← sum_sub_distrib,
    mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
  have hx := (plaqDev U₁ p).coe_nonneg
  have hy := (plaqDev U₂ p).coe_nonneg
  set x : ℝ := (plaqDev U₁ p : ℝ)
  set y : ℝ := (plaqDev U₂ p : ℝ)
  calc |ζ p * (x ^ 2 / 2) - ζ p * (y ^ 2 / 2)| = |ζ p| * (|x - y| * ((x + y) / 2)) := by
        rw [show ζ p * (x ^ 2 / 2) - ζ p * (y ^ 2 / 2) = ζ p * ((x - y) * ((x + y) / 2)) by ring,
          abs_mul, abs_mul, abs_of_nonneg (a := (x + y) / 2) (by linarith)]
    _ ≤ |ζ p| * (η p * t p * (α * t p)) := by
        have := (abs_nonneg _).trans (h p hp)
        gcongr
        · exact h p hp
        · linarith [h₁ p hp, h₂ p hp]
    _ = _ := by ring

omit [NeZero N] in
/-- **Each base point carries six plaquettes** (Core, the proof of `lem:two-minimisers-near`): a sum
over a set of positive plaquettes of a nonnegative function of the base point. -/
theorem sum_le_six_mul_sum_image_fst {n : ℕ} {Q : Finset (Site n × Fin 4 × Fin 4)}
    (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) {f : Site n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ p ∈ Q, f p.1 ≤ 6 * ∑ x ∈ Q.image Prod.fst, f x := by
  rw [sum_comp f Prod.fst, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf x)
  have : #{p ∈ Q | p.1 = x} ≤ #{q : Fin 4 × Fin 4 | q.1 < q.2} := by
    refine card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) fun p hp q hq hpq ↦ ?_
    · simpa using hQ p (mem_filter.1 hp).1
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) hpq
  exact_mod_cast this.trans (by decide)

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-! ### The data of a critical configuration -/

/-- **The data of a critical configuration in `𝔘_W(α)` are regular** with the constant `2 L² α`, if
`L² α ≤ c₂` (Core, `lem:two-minimisers`(i)): they are its averages on the layers. -/
theorem IsCritical.isRegularData_of_mem_regularFields {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a : ℝ} {V : Data G S}
    {U : SupportField G W} (hU : IsCritical hr D W hG a V U) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) {α : ℝ} (hα : 0 ≤ α) (hc : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L)
    (h : U ∈ regularFields D W hG α) :
    IsRegularData hr D W V (2 * ((S.L : ℝ) ^ 2 * α)) := by
  have hV : V.EqOnLayers D W (Data.averages hr (U.extend V.background)) :=
    ⟨fun j hj b hb h₁ h₂ ↦ by
      rw [Data.averages_apply_of_le hr _ hj]
      exact (hU.mem_constraintSet.2 j hj b hb h₁ h₂).symm⟩
  exact (hV.isRegularData_iff hRM hW).2 (isRegularData_averages_extend_of_mem_regularFields hr D
    hRM hW D (fun _ ↦ subset_rfl) subset_rfl hG hα hc h V.background)

omit [NeZero N] [CompactSpace G.carrier] in
/-- If `V₂ = e^{iB} V₁` on the layers in `W`, then `V₁ = e^{-iB} V₂` there. -/
theorem Data.EqOnLayers.expMul_neg {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V₁ V₂ : Data G S}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (h : V₂.EqOnLayers D W (Data.expMul hG B V₁)) :
    V₁.EqOnLayers D W (Data.expMul hG (fun j b ↦ -B j b) V₂) :=
  ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.expMul_apply, h.layer j hj b hb h₁ h₂, Data.expMul_apply, LieSpace.expChart_neg,
      inv_mul_cancel_left]⟩

namespace MinimiserConstants

/-! ### The setting -/

/-- **The conditions of `eq:operation-class`** (Core) on the constant `α` of the set `𝔘(α)` of the
configurations, the Core's `2 B₃ a_⋆`: `α ≤ c_p`, `L² α ≤ c₂` and `2 L² α ≤ ε_⋆`, for the block
size `M_c = L^{eMc}`. -/
structure IsOperationClass (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (eMc : ℕ)
    (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  /-- `α ≤ c_p`. -/
  le_twoMinimisersThreshold : α ≤ twoMinimisersThreshold N
  /-- `α ≤ L⁻² c₂`. -/
  le_regAvgSmallConst : (L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r L
  /-- `2 L² α ≤ ε_⋆`. -/
  le_εStar : 2 * ((L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc

variable {K : MinimiserConstants G r L} {eMc : ℕ} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k} {Z : D.Support K.eM₁ heM₁ K.R₂}
  {V₁ V₂ : Data G S} {U₁ U₂ : SupportField G Z.sites}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
  {S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))} {b₁ b₂ α : ℝ}

/-- **The setting of `lem:two-minimisers`(ii) with the two configurations exchanged** (Core, the
proof of `lem:two-minimisers-near`: "in both directions"), if `U₂ ∈ 𝔘_Z(α)` with `α` as in
`eq:operation-class`: the data `V₂` are then regular with `ε_⋆`, and `V₁ = e^{-iB} V₂`. -/
theorem IsTwoMinimisersSetting.symm
    (h : K.IsTwoMinimisersSetting hr hG eMc Kd Z V₁ V₂ U₁ U₂ B S₂ b₁ b₂)
    (hα : K.IsOperationClass Kd eMc α) (hU₂ : U₂ ∈ regularFields D Z.sites hG α) :
    K.IsTwoMinimisersSetting hr hG eMc Kd Z V₂ V₁ U₂ U₁ (fun j b ↦ -B j b) S₂ b₁ b₂ where
  fits := h.fits
  eMc_le := h.eMc_le
  twentySeven_le := h.twentySeven_le
  isCritical_left := h.isCritical_right
  isCritical_right := h.isCritical_left
  isRegularData := by
    obtain rfl := h.fits.L_eq
    exact (h.isCritical_right.isRegularData_of_mem_regularFields h.fits.two_mul_L_le
      (Z.hasCollar h.fits.two_le_R₂_mul) hα.nonneg hα.le_regAvgSmallConst hU₂).mono hα.le_εStar
  b₁_nonneg := h.b₁_nonneg
  b₂_nonneg := h.b₂_nonneg
  eqOnLayers := h.eqOnLayers.expMul_neg
  norm_le_of_notMem i hi b hb hS := by simpa using h.norm_le_of_notMem i hi b hb hS
  norm_le_of_mem i hi b hb hS := by simpa using h.norm_le_of_mem i hi b hb hS

/-! ### The comparison -/

omit [NeZero R] in
/-- **The plaquettes of `𝔘_Z(α)` in the units of the layers** (Core, `def:regular-fields`(i)). -/
theorem plaqDev_extend_le_of_le_sc {U : SupportField G Z.sites} (hα : 0 ≤ α)
    (hU : U ∈ regularFields D Z.sites hG α) {p : Site S.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn Z.sites) {j : ℕ}
    (hj : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j ≤ D.toDomSeq.sc z) (E : GField G S.size) :
    (plaqDev (U.extend E) p : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  obtain ⟨-, hW⟩ := mem_plaquettesIn.1 hp
  refine plaqDev_extend_le_of_mem_regularFields D hG hα hU E
    ((hj p.1 (mem_plaqCorners_self _ _ _)).trans (D.toDomSeq.sc_le _))
    (subset_inter hW fun z hz ↦ ?_)
  exact D.Ω_anti (hj z hz) (mem_sdiff.1 (D.mem_sdiff_sc z)).1

/-- **`lem:two-minimisers`(ii) in both directions** (Core, the proof of `lem:two-minimisers-near`).
In the setting of `lem:two-minimisers`(ii) on the support `Z`, with `b₁ + b₂ ≤ 8 C_s B₃ a_∘`, let
`U₁` and `U₂` be in `𝔘_Z(α)` with `α` as in `eq:operation-class`.  For a plaquette `p` of `Z` whose
corners lie in cells of layers of indices at least `j`, at the weighted distance at least `d` from
the ends of the bonds of `S₂`,

`| |U₁(∂p) - 1| - |U₂(∂p) - 1| | ≤ 10 C_c (b₁ + e^{-½ δ₂ d} b₂) (a₀/a_j)²`. -/
theorem TwoMinimisersComparison.abs_plaqDev_sub_le (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h : K.IsTwoMinimisersSetting hr hG eMc Kd Z V₁ V₂ U₁ U₂ B S₂ b₁ b₂)
    (hb : b₁ + b₂ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) (hα : K.IsOperationClass Kd eMc α)
    (hU₁ : U₁ ∈ regularFields D Z.sites hG α) (hU₂ : U₂ ∈ regularFields D Z.sites hG α)
    {p : Site S.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn Z.sites) {j : ℕ}
    (hj : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j ≤ D.toDomSeq.sc z) {d : ℝ}
    (hd : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
      b ∈ S₂ i → ∀ y ∈ bondEnds b,
        d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y))
    (E₁ E₂ : GField G S.size) :
    |(plaqDev (U₁.extend E₁) p : ℝ) - plaqDev (U₂.extend E₂) p| ≤
      10 * Q.Cc * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂) * (S.spacing 0 / S.spacing j) ^ 2 := by
  obtain rfl := h.fits.L_eq
  obtain ⟨-, hW⟩ := mem_plaquettesIn.1 hp
  have hs := S.spacing_zero_div_sq_mul_pow j
  rw [← pow_mul, mul_comm 2 j, pow_mul] at hs
  have key : ∀ {V V' : Data G S} {U U' : SupportField G Z.sites}
      {B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG},
      K.IsTwoMinimisersSetting hr hG eMc Kd Z V V' U U' B' S₂ b₁ b₂ →
      U ∈ regularFields D Z.sites hG α → ∀ E E' : GField G S.size,
      (plaqDev (U'.extend E') p : ℝ) ≤ plaqDev (U.extend E) p +
        10 * Q.Cc * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂) *
          (S.spacing 0 / S.spacing j) ^ 2 := by
    intro V V' U U' B' h' hU E E'
    rw [SupportField.plaqDev_extend_congr E' V'.background U' hp,
      SupportField.plaqDev_extend_congr E V.background U hp]
    have hle := plaqDev_extend_le_of_le_sc hα.nonneg hU hp hj V.background
    have := hK Z h'.fits h'.eMc_le h'.twentySeven_le h'.isCritical_left h'.isCritical_right
      h'.isRegularData B' S₂ b₁ b₂ h'.b₁_nonneg h'.b₂_nonneg h'.eqOnLayers h'.norm_le_of_notMem
      h'.norm_le_of_mem hb j p.1 p.2.1 p.2.2 d hW hj
      (((mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq
        (by linear_combination α * hs)).trans hα.le_twoMinimisersThreshold) hd
    linear_combination (S.spacing 0 / S.spacing j) ^ 2 * this +
      ((plaqDev (U.extend V.background) p : ℝ) - plaqDev (U'.extend V'.background) p) * hs
  rw [abs_sub_le_iff]
  exact ⟨by linarith [key (h.symm hα hU₂) hU₂ E₂ E₁], by linarith [key h hU₁ E₁ E₂]⟩

/-- **The actions of two minimisers with a weight, a layer and a distance for every plaquette**
(Core, the proof of `lem:two-minimisers-near`).  In the setting of
`TwoMinimisersComparison.abs_plaqDev_sub_le`, let `Π` be a set of plaquettes of `Z` and `ζ` a weight
on it, and let the corners of `p ∈ Π` lie in cells of layers of indices at least `j(p)`, at the
weighted distance at least `d(p)` from the ends of the bonds of `S₂`.  Then

`|A(ζ χ_Π, U₁) - A(ζ χ_Π, U₂)| ≤
  10 C_c α ∑_{p ∈ Π} |ζ(p)| (b₁ + e^{-½ δ₂ d(p)} b₂) (a₀/a_{j(p)})⁴`. -/
theorem TwoMinimisersComparison.abs_action_sub_le_sum
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h : K.IsTwoMinimisersSetting hr hG eMc Kd Z V₁ V₂ U₁ U₂ B S₂ b₁ b₂)
    (hb : b₁ + b₂ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) (hα : K.IsOperationClass Kd eMc α)
    (hU₁ : U₁ ∈ regularFields D Z.sites hG α) (hU₂ : U₂ ∈ regularFields D Z.sites hG α)
    {Pl : Finset (Site S.size × Fin 4 × Fin 4)} (hPl : Pl ⊆ plaquettesIn Z.sites)
    (ζ : Site S.size × Fin 4 × Fin 4 → ℝ) {j : Site S.size × Fin 4 × Fin 4 → ℕ}
    (hj : ∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j p ≤ D.toDomSeq.sc z)
    {d : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hd : ∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
      b ∈ S₂ i → ∀ y ∈ bondEnds b,
        d p ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y))
    (E₁ E₂ : GField G S.size) :
    |(plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) (U₁.extend E₁).toConfig).re -
        (plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) (U₂.extend E₂).toConfig).re| ≤
      10 * Q.Cc * α * ∑ p ∈ Pl, |ζ p| * (b₁ + Real.exp (-(Q.δ₂ / 2 * d p)) * b₂) *
        (S.spacing 0 / S.spacing (j p)) ^ 4 := by
  refine (abs_re_plaquetteAction_sub_le (fun p hp ↦ (mem_plaquettesIn.1 (hPl hp)).1) ζ
    (t := fun p ↦ (S.spacing 0 / S.spacing (j p)) ^ 2)
    (fun p hp ↦ plaqDev_extend_le_of_le_sc hα.nonneg hU₁ (hPl hp) (hj p hp) E₁)
    (fun p hp ↦ plaqDev_extend_le_of_le_sc hα.nonneg hU₂ (hPl hp) (hj p hp) E₂)
    fun p hp ↦ hK.abs_plaqDev_sub_le h hb hα hU₁ hU₂ (hPl hp) (hj p hp) (hd p hp) E₁ E₂).trans_eq ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun p _ ↦ by ring

/-- **`lem:two-minimisers-near` with two sizes of the difference of the data** (Core): as
`abs_action_sub_le`, for data `V₂ = e^{iB} V₁` with `‖B‖ ≤ b₁` on the bonds of the layers off `S₂`
and `‖B‖ ≤ b₂` on those of `S₂`, `b₁ + b₂ ≤ 8 C_s B₃ a_∘`.  Only the bonds of `S₂` have to be far
from `Π`:

`|A(w χ_Π, U₁) - A(w χ_Π, U₂)| ≤ 6 C_p C_c · 2 B₃ a_⋆ · w₀ 𝒩_Π (b₁ + b₂ e^{-½ δ₂ d})`,

`C_p = 10`. -/
theorem TwoMinimisersComparison.abs_action_sub_le_add
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h : K.IsTwoMinimisersSetting hr hG eMc Kd Z V₁ V₂ U₁ U₂ B S₂ b₁ b₂)
    (hb : b₁ + b₂ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {aStar : ℝ}
    (hα : K.IsOperationClass Kd eMc (2 * K.B₃ * aStar))
    (hU₁ : U₁ ∈ regularFields D Z.sites hG (2 * K.B₃ * aStar))
    (hU₂ : U₂ ∈ regularFields D Z.sites hG (2 * K.B₃ * aStar))
    {Pl : Finset (Site S.size × Fin 4 × Fin 4)} (hPl : Pl ⊆ plaquettesIn Z.sites)
    {w : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ} (hw : ∀ p ∈ Pl, 0 ≤ w p)
    (hw₀ : ∀ p ∈ Pl, w p ≤ w₀) {j : Site S.size → ℕ}
    (hj : ∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j p.1 ≤ D.toDomSeq.sc z) {d : ℝ}
    (hd : ∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
      b ∈ S₂ i → ∀ y ∈ bondEnds b,
        d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y))
    (E₁ E₂ : GField G S.size) :
    |(plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) (U₁.extend E₁).toConfig).re -
        (plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) (U₂.extend E₂).toConfig).re| ≤
      6 * (10 * Q.Cc) * (2 * K.B₃ * aStar) * w₀ *
        (∑ x ∈ Pl.image Prod.fst, (S.spacing 0 / S.spacing (j x)) ^ 4) *
          (b₁ + b₂ * Real.exp (-(Q.δ₂ / 2 * d))) := by
  have hb₁ := h.b₁_nonneg
  have hb₂ := h.b₂_nonneg
  have hCc := Q.Cc_nonneg
  have hα₀ := hα.nonneg
  refine (hK.abs_action_sub_le_sum h hb hα hU₁ hU₂ hPl w (j := fun p ↦ j p.1) hj
    (d := fun _ ↦ d) hd E₁ E₂).trans ?_
  have hN := sum_le_six_mul_sum_image_fst (fun p hp ↦ (mem_plaquettesIn.1 (hPl hp)).1)
    (f := fun x ↦ (S.spacing 0 / S.spacing (j x)) ^ 4) fun x ↦ by positivity
  obtain rfl | ⟨p₀, hp₀⟩ := Pl.eq_empty_or_nonempty
  · simp
  have hw₀' : 0 ≤ w₀ := (hw p₀ hp₀).trans (hw₀ p₀ hp₀)
  calc _ ≤ 10 * Q.Cc * (2 * K.B₃ * aStar) *
          ∑ p ∈ Pl, w₀ * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂) *
            (S.spacing 0 / S.spacing (j p.1)) ^ 4 := by
        gcongr with p hp
        rw [abs_of_nonneg (hw p hp)]
        exact hw₀ p hp
    _ = 10 * Q.Cc * (2 * K.B₃ * aStar) * (w₀ * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂)) *
          ∑ p ∈ Pl, (S.spacing 0 / S.spacing (j p.1)) ^ 4 := by rw [← mul_sum]; ring
    _ ≤ 10 * Q.Cc * (2 * K.B₃ * aStar) * (w₀ * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂)) *
          (6 * ∑ x ∈ Pl.image Prod.fst, (S.spacing 0 / S.spacing (j x)) ^ 4) := by gcongr
    _ = _ := by ring

/-- **`lem:two-minimisers-near`** (Core).  Let `U₁`, `U₂` in `𝔘_Z(2 B₃ a_⋆)` be critical on the
support `Z` of a sequence of domains, for data `V₁`, regular with `ε_⋆`, and `V₂ = e^{iB} V₁`, with
`B = 0` on the bonds of the layers off `S₂` and `‖B‖ ≤ b₂ ≤ 8 C_s B₃ a_∘` on those of `S₂`
(`IsTwoMinimisersSetting` with `b₁ = 0`), where `2 B₃ a_⋆` satisfies `eq:operation-class`.  Let `Π`
be a set of plaquettes of `Z`, `w` a weight on `Π` with `0 ≤ w ≤ w₀`, and let the cells of the
corners of the plaquettes of `Π` have the weighted distance at least `d` from the ends of the bonds
of `S₂`.  Then

`|A(w χ_Π, U₁) - A(w χ_Π, U₂)| ≤ 6 C_p C_c (2 B₃ a_⋆ + C_p C_c b₂) w₀ 𝒩_Π b₂ e^{-½ δ₂ d}`,

`C_p = 10`, with the number `𝒩_Π = ∑_x (a₀/a_{j(x)})⁴` of the base points `x` of the plaquettes of
`Π` in the units of the layers of their cells: `j(x)` is at most the indices of the layers of the
corners of the plaquettes of `Π` with the base point `x`. -/
theorem TwoMinimisersComparison.abs_action_sub_le (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h : K.IsTwoMinimisersSetting hr hG eMc Kd Z V₁ V₂ U₁ U₂ B S₂ 0 b₂)
    (hb : b₂ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {aStar : ℝ}
    (hα : K.IsOperationClass Kd eMc (2 * K.B₃ * aStar))
    (hU₁ : U₁ ∈ regularFields D Z.sites hG (2 * K.B₃ * aStar))
    (hU₂ : U₂ ∈ regularFields D Z.sites hG (2 * K.B₃ * aStar))
    {Pl : Finset (Site S.size × Fin 4 × Fin 4)} (hPl : Pl ⊆ plaquettesIn Z.sites)
    {w : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ} (hw : ∀ p ∈ Pl, 0 ≤ w p)
    (hw₀ : ∀ p ∈ Pl, w p ≤ w₀) {j : Site S.size → ℕ}
    (hj : ∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j p.1 ≤ D.toDomSeq.sc z) {d : ℝ}
    (hd : ∀ p ∈ Pl, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
      b ∈ S₂ i → ∀ y ∈ bondEnds b,
        d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y))
    (E₁ E₂ : GField G S.size) :
    |(plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) (U₁.extend E₁).toConfig).re -
        (plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) (U₂.extend E₂).toConfig).re| ≤
      6 * (10 * Q.Cc) * (2 * K.B₃ * aStar + 10 * Q.Cc * b₂) * w₀ *
        (∑ x ∈ Pl.image Prod.fst, (S.spacing 0 / S.spacing (j x)) ^ 4) * b₂ *
          Real.exp (-(Q.δ₂ / 2 * d)) := by
  have hb₂ := h.b₂_nonneg
  have hCc := Q.Cc_nonneg
  have hα₀ := hα.nonneg
  refine (hK.abs_action_sub_le_add h (by rwa [zero_add]) hα hU₁ hU₂ hPl hw hw₀ hj hd
    E₁ E₂).trans ?_
  obtain rfl | ⟨p₀, hp₀⟩ := Pl.eq_empty_or_nonempty
  · simp
  have hw₀' : 0 ≤ w₀ := (hw p₀ hp₀).trans (hw₀ p₀ hp₀)
  rw [zero_add, ← mul_assoc]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end MinimiserConstants

end WilsonLoop

end CoreLean
