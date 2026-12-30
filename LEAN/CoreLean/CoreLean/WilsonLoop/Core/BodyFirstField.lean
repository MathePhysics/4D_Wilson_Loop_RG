module

public import CoreLean.WilsonLoop.Core.ArgumentAdmissibleOnCubes
public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.ConstructionPairs

/-!
# The first field of the chain of the body is defined

The field `𝐇₃` of the chain of the body of a Wilson component (Core `def:wilson-part`,
`def:chain-fields`) is formed at the restriction to `𝖻_X^{∼3}` of a pair `(𝐔, 𝐉)` with the explicit
conditions of `𝔈_n(Y; θρ)`.  This file proves for it what `prop:membership-operation` states of the
first field: in the frame `(𝐔, K, ψ, p'')` the quadruple is admissible on the cubes of the field,
and the constraint field is small.  The admissibility is `lem:argument-admissible`(ii)
(`ArgumentNumbers.exists_supplies`), and the size is `lem:boundary-field-first`.

## Main definitions

* `Label.bodyFieldSites`: the sites of the cubes `(𝖻_X^{∼3})⁻` which carry `𝐇₃`.
* `Label.ChainFamilies.AdmitsSmallArguments` gives the small arguments for the first two fields.
* `MinimiserConstants.IsBodyFirstBound`: the field `𝐇₃` is defined, with small data, at the pairs
  of the constructions, as a property of the numbers.

## Main statements

* `DomainSeq.IsRegularArgument.isArgumentOver`: a regular argument satisfies the hypotheses of
  `lem:boundary-field-first`.
* `Label.IsBoxArgument.of_form`: the hypothesis on the boxes with another form `A'`.
* `Label.AreSmallOld.isCubeFieldDefined_bodyFirst`: the field `𝐇₃` of the body is defined.
* `MinimiserConstants.exists_isBodyFirstDefined`: with it its constraint field is small, so that
  the first two conditions of `Label.AreSmallOld.IsBodyDefined` hold; and
  `MinimiserConstants.IsFreeDataConstants.exists_isBodyFirstDefined`, the same for given numbers of
  `lem:argument-admissible`.
* `ArgumentNumbers.exists_chainFamilies_admitsArguments`: the families of the chain admit small
  arguments, for a large block size of the walks.

## Implementation notes

* **Two forms `A'`.**  The conditions of a pair of the constructions give one form `A'` with
  `𝐔 = e^{ia₀A'}U`, and the hypotheses of `prop:first-configuration` another.  They are not
  identified: the hypothesis on the boxes reads the form through its size only.
* **The gauge field** `U` of the pair is the restriction of a gauge field `U₀` of the torus, as for
  the centres of the body.  That it is regular on `𝖻_X^{∼3}`, with its current, is a part of
  `Label.AreSmallOld.IsFirstCentre`.
* **The order of the constants.**  The numbers of `lem:argument-admissible` depend on `G` and `L`
  only and are chosen first.  The families of the chain are chosen after them, since the block size
  of the walks is large against their number `M₁`; so
  `ArgumentNumbers.exists_chainFamilies_admitsArguments` holds for any numbers and does not use the
  lemma.
* **The order `n`** of the operation is any `n ≤ k`, as in the Core.

## References

* Core `prop:membership-operation`, `lem:boundary-field-first`, `lem:argument-admissible`,
  `def:wilson-part`, `def:chain-fields`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Label

/-! ### The hypotheses of `lem:boundary-field-first` -/

/-- The configuration of the pair of the frame `(𝐔, K, ψ, p'')` is `𝐔`. -/
@[simp]
theorem PairOn.pairConfig_frame {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ)
    (F : SecondEntryForms N m) (X : Finset (Site m)) :
    (q.frame a F X).pairConfig = q.toConfig :=
  PairFrame.pairConfig_of_gauge_eq_one rfl

/-- **A regular argument satisfies the hypotheses of `lem:boundary-field-first`** (Core): on
`Y ⊇ Y₃^∼`, if its sizes hold at the sites within the distance `9M_ca_n` of `Y₃`. -/
theorem DomainSeq.IsRegularArgument.isArgumentOver {G : GaugeGroup N} {hG : G.LieInput}
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    {βd t α γ₀ : ℝ} {q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)} {U₀ : GField G C.size}
    {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : (h𝒳.chainNewSeq hL).IsRegularArgument hG n βd t α γ₀
      (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n))) q
        (SupportField.restrict _ U₀) A' F) (X : Finset (Site C.size)) :
    h𝒳.IsArgumentOver hL hG eMc Y₃ Y U₀ t α A' (q.frame (C.spacing 0) F X) where
  regular := h.regular
  mem_lieC := h.form_mem
  norm_le := h.form_le
  norm_gradU_le x hx i := by
    have hsub := C.siteNbhd_subset_of_enlargeSites_subset hL heMc hY
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    have hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U₀.toConfig
        ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y) U₀).extend 1).toConfig :=
      fun b hb ↦ by
        simp [GField.toConfig, SupportField.extend_of_mem 1 _ hb, SupportField.restrict]
    rw [gradU, Dfw_congr _ hU _ _ (hsub (mem_siteNbhd.2 ⟨y, hy, by omega⟩))
      (hsub (mem_siteNbhd.2 ⟨y, hy, ?_⟩))]
    · exact h.grad_le x hx i.1 i.2
    · have h₁ := dinf_add_unit x i.1
      have h₂ := dinf_triangle (x + unit C.size i.1) x y
      omega
  gauge_eq := rfl
  config_eq b hb := by
    change q.toConfig b.1 b.2 = _
    rw [PairOn.toConfig_of_mem q hb, h.eq ⟨b, hb⟩]
    simp [moveC, SupportField.restrict, GField.toConfig, mul_smul]

/-- **The hypothesis on the boxes with another form `A'`** (Core `prop:first-configuration`): it
reads the form through `2C'₃a_n‖A'‖ ≤ ε` in the components only. -/
theorem Label.IsBoxArgument.of_form [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ ε : ℝ} {Y Y' : Finset (C.pi n ℓ.ord_le).Idx} {U : GField G C.size}
    {A A' : Form1 N C.size} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (h : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z)
    (hY : ∀ X ∈ 𝒳, X ⊆ Y' → X ⊆ Y)
    (hA' : ∀ X ∈ 𝒳, X ⊆ Y' → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      2 * C₃ * (C.spacing n * ‖A' b.1 b.2‖) ≤ ε) :
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y' U A' z where
  plaq X hX hXY := h.plaq X hX (hY X hX hXY)
  norm_le := hA'
  centre_eq X hX hXY := h.centre_eq X hX (hY X hX hXY)

/-! ### The first field of the body -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n}

/-- **The sites of the cubes `(𝖻_X^{∼3})⁻`**, on which the field `𝐇₃` of the body reads its pair
(Core `def:chain-fields`, `def:wilson-part`). -/
def _root_.CoreLean.WilsonLoop.Label.bodyFieldSites (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 (ℓ.bodyCubes X 3))

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}

/-- **The field `𝐇₃` of the body is defined at a regular argument** (Core
`prop:membership-operation`, `lem:argument-admissible`(ii)), in the frame `(𝐔, K, ψ, p'')` and for
all parameters which live on the cubes of `(𝖻_X^{∼3})⁻`.  This is the condition `first` of
`Label.AreSmallOld.IsBodyDefined`. -/
theorem isCubeFieldDefined_bodyFirst [ConnectedSpace G.carrier] (hX : X ∈ 𝒳)
    {K : ArgumentNumbers} (hK : K.Supplies 𝔫.toBoundaryParams.hG C.L) {βd t α γ₀ : ℝ}
    (hE : K.AdmitsArguments (h𝒳.chainNewSeq hL) E.new βd t α γ₀)
    {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3))
        (Cubes.shrink 1 (ℓ.bodyCubes X 3)) s₃)
    {q : PairOn N (ℓ.bodyDomain X 3)} {U : SupportField G (ℓ.bodyDomain X 3)}
    {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : (h𝒳.chainNewSeq hL).IsRegularArgument 𝔫.toBoundaryParams.hG n βd t α γ₀
      (ℓ.bodyFieldSites X) q U A' F) :
    newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) s₃
        (q.frame (C.spacing 0) F (ℓ.bodyFieldSites X)) (Cubes.shrink 1 (ℓ.bodyCubes X 3)) :=
  hK.isCubeFieldDefined le_rfl hE hs
    (h𝒳.chainFieldCentre_subset.trans
      (labelFieldCentre_subset_shrink (h𝒳.subset_bodyCubes hX le_rfl)))
    (CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _)) h

end Label.AreSmallOld

section Defined

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
  {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {c₉ B₈ : ℝ}

/-- **The field `𝐇₃` of the chain of the body is defined, with small data, at the pairs of the
constructions** (Core `prop:membership-operation`, its first field; `lem:boundary-field-first`): the
first two conditions of `Label.AreSmallOld.IsBodyDefined`, as a property of the numbers `K` of
`thm:minimiser`, `c₉` and `B₈` of `prop:free-data`, `A` of `lem:argument-admissible`, and of the
numbers `c` and `C'₃`.

Let `q = (𝐔, 𝐉)` be a pair on `Y ⊇ 𝖻_X^{∼3}` over the restriction of a gauge field `U₀` of the
torus, with the explicit conditions of `𝔈_n(Y; θρ)` for the new sequence, where `ρ_{0,i} ≤ γ₀`,
`ρ_{1,i} ≤ α ≤ 1` and `2C'₃ρ_{1,n} ≤ ε`.  Let `U₀` be regular on `𝖻_X^{∼3}` with the constant
`t ≤ c`, and let the boxes in `𝖻_X^{∼2}` be those at `U₀` and `ε` (`Label.IsBoxArgument`, with any
form).  Then, in the frame `(𝐔, K, ψ, p'')` of the restriction of the pair, with
`𝐉 = D^*_U K + D_U ψ + p` the forms of the explicit conditions, the field `𝐇₃` is defined for all
parameters which live on the cubes of `(𝖻_X^{∼3})⁻`, and its constraint field is small,
`a e^{112κ} ‖𝔟‖ ≤ c₁₂`.

The hypothesis `ArgumentNumbers.AdmitsArguments` has the numerical hypotheses of
`lem:argument-admissible`(ii).  The exponent `p` is as in
`MinimiserConstants.IsFreeDataConstants.exists_firstField_boundary`. -/
def MinimiserConstants.IsBodyFirstBound (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (c₉ B₈ : ℝ) (A : ArgumentNumbers) (c C₃ : ℝ) : Prop :=
  ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
    ∀ {κ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {Ps : PairSpaceParams N C G}
      {t α γ₀ : ℝ}, A.AdmitsArguments (h𝒳.chainNewSeq hL) E.new Ps.βd t α γ₀ → t ≤ c → α ≤ 1 →
      0 ≤ E.new.C₁₉ → 2 ≤ E.new.θ / 2 * C.M →
    ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
    ∀ {Rρ : EvaluationRadii}, (∀ i ≤ n, Rρ.ρ₀ i ≤ γ₀) → (∀ i ≤ n, Rρ.ρ₁ i ≤ α) →
      2 * C₃ * Rρ.ρ₁ n ≤ ε →
    ∀ {Y : Finset (Site C.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {q : PairOn N Y}
      {U : SupportField G Y} {𝔄₀ : Form1 N C.size} {κ₀ : ConstructionKind},
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ₀ n q U 𝔄₀ →
    ∀ {U₀ : GField G C.size}, SupportField.restrict Y U₀ = U →
      SupportField.restrict (ℓ.bodyDomain X 3) U₀ ∈
        regularFields (h𝒳.chainNewSeq hL) (ℓ.bodyDomain X 3) hG t →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ρ B₆ : ℝ} {A'' : Form1 N C.size}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G},
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε (ℓ.bodyCubes X 2) U₀ A'' z →
    ∀ {p : ℕ}, 6 ≤ p → (p = 6 → R X = 1) →
    ∀ {a : ℝ}, 1 ≤ a →
      a * Real.exp (112 * κ) * (6400 * B₈ * (C.M : ℝ) ^ p * ε) ≤ E.new.c₁₂ →
    ∃ F : SecondEntryForms N C.size,
      F.IsFormOf G (C.spacing 0) (U.extend 1).toConfig Y q.J ∧
      ∀ {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ},
      CubeSystem.IsCubeParameters κ
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3))
          (Cubes.shrink 1 (ℓ.bodyCubes X 3)) s₃ →
      newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) s₃
          ((q.restrict hY).frame (C.spacing 0) F (ℓ.bodyFieldSites X))
            (Cubes.shrink 1 (ℓ.bodyCubes X 3)) ∧
      newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) s₃
          ((q.restrict hY).frame (C.spacing 0) F (ℓ.bodyFieldSites X)) a
            (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z E.eW_le_eM
              ((q.restrict hY).frame (C.spacing 0) F (ℓ.bodyFieldSites X)).pairConfig)

/-- **The field `𝐇₃` of the chain of the body is defined, with small data, at the pairs of the
constructions**, for given numbers `A` of `lem:argument-admissible`(ii): there are `c > 0` and
`C'₃ ≥ 1`, which depend on `G`, `r_G`, `L` and the numbers of `prop:free-data`, with the property
`MinimiserConstants.IsBodyFirstBound`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_isBodyFirstDefined
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) {A : ArgumentNumbers} (hA : A.Supplies hG L) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), K.IsBodyFirstBound hr hG eMc c₉ B₈ A c C₃ := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_firstField_boundary
  refine ⟨c, hc₀, C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL X hX κ E Ps t α γ₀ hE htc hα1 hC₁₉ hθ ε hε h16 h5 Rρ hρ₀ hρ₁ hρε
    Y hY q U 𝔄₀ κ₀ hq U₀ hU hreg R ρ B₆ A'' z hbox p hp hpR a ha hc₁₂
  obtain ⟨A', F, hrep⟩ := hq.1
  obtain rfl := h𝔫.L_eq
  have heMc : eMc + 2 ≤ C.eM := (Nat.add_le_add_right hM₂ 2).trans C.eM₂_add_two_le
  have hle (i : ℕ) : Rρ.θ * layerFactor Ps.β n i ≤ 1 :=
    (mul_le_of_le_one_left (layerFactor_nonneg Ps.β_lt_one.le n i) Rρ.θ_lt_one.le).trans
      (layerFactor_le_one Ps.β_pos.le n i)
  have hform (i : ℕ) : (Rρ.scaledBounds Ps.β n).form i ≤ Rρ.ρ₁ i :=
    mul_le_of_le_one_left (Rρ.ρ₁_pos i).le (hle i)
  have hsize (i : ℕ) : (Rρ.scaledBounds Ps.β n).size i ≤ Rρ.ρ₀ i :=
    (div_le_self (mul_nonneg (mul_nonneg Rρ.θ_pos.le (layerFactor_nonneg Ps.β_lt_one.le n i))
      (Rρ.ρ₀_pos i).le) Rρ.one_le_CJ).trans (mul_le_of_le_one_left (Rρ.ρ₀_pos i).le (hle i))
  have hUX : SupportField.restrict (ℓ.bodyDomain X 3) (U.extend 1) =
      SupportField.restrict (ℓ.bodyDomain X 3) U₀ := by
    subst hU
    funext b
    simp [SupportField.restrict, SupportField.extend_of_mem 1 _ (bondsIn_mono hY b.2)]
  -- the pair is a regular argument, at the sites of every set with a margin in `𝖻_X^{∼3}`
  have harg {Z : Finset (Site C.size)}
      (hZ : ∀ x ∈ Z, ∀ y, dinf y x ≤ 2 → y ∈ ℓ.bodyDomain X 3) :
      (h𝒳.chainNewSeq hL).IsRegularArgument hG n Ps.βd t α γ₀ Z (q.restrict hY)
        (SupportField.restrict (ℓ.bodyDomain X 3) U₀) A' F := by
    have := hrep.isRegularArgument (hG := hG) (Z := Z) (t := t) (α := α) (γ₀ := γ₀) hY ℓ.ord_le
      Label.AreSmallOld.chainNewSeq_Ω_succ (by rwa [hUX]) (fun x hx μ ν y hy ↦ ?_)
      (fun m hm ↦ (hform m).trans (hρ₁ m hm)) (fun m hm ↦ (hsize m).trans (hρ₀ m hm))
    · rwa [hUX] at this
    · refine hZ x hx y ?_
      have hd (y : Site C.size) (ν : Fin 4) : dinf (y + unit C.size ν) y ≤ 1 := dinf_add_unit y ν
      have h₁ := hd x μ
      have h₂ := hd x ν
      have h₃ := (dinf_triangle _ (x + unit C.size μ) x).trans
        (Nat.add_le_add (hd (x + unit C.size μ) ν) h₁)
      simp only [plaqCorners, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · simp
      · omega
      · omega
      · exact h₃
  have hside := C.nine_mul_add_two_le_pi_side hL heMc ℓ.ord_le
  -- the sites near a union of cubes `W` with `W^∼ ⊆ 𝖻_X^{∼3}`
  have hnear {W : Finset (Site C.size)}
      (hW : (C.pi n ℓ.ord_le).enlargeSites 1 W ⊆ ℓ.bodyDomain X 3) {x y w : Site C.size}
      (hw : w ∈ W) (hxw : dinf x w ≤ 9 * (C.L ^ eMc * C.L ^ n)) (hyx : dinf y x ≤ 2) :
      y ∈ ℓ.bodyDomain X 3 := by
    refine hW ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩))
    have := dinf_triangle y x w
    omega
  have hY₃ : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyDomain X 2) ⊆ ℓ.bodyDomain X 3 :=
    (Label.enlargeSites_bodyDomain (k := 2) (l := 1)).subset
  have hF : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyFieldSites X) ⊆ ℓ.bodyDomain X 3 := by
    rw [Label.bodyFieldSites, CubeGrid.enlargeSites_unionSites]
    exact CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _)
  refine ⟨F, hrep.forms, fun hs ↦ ?_⟩
  have hdef := Label.AreSmallOld.isCubeFieldDefined_bodyFirst hX hA hE hs
    (harg fun x hx y hy ↦ hnear hF hx (by simp) hy)
  refine ⟨hdef, ?_⟩
  have hover := (harg (Z := siteNbhd (ℓ.bodyDomain X 2) (9 * (C.L ^ eMc * C.L ^ n)))
    fun x hx y hy ↦ by
      obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
      exact hnear hY₃ hw hxw hy).isArgumentOver heMc (Y₃ := ℓ.bodyCubes X 2)
        (Y := ℓ.bodyCubes X 3) hY₃ (ℓ.bodyFieldSites X)
  have heq {X' : Finset (C.pi n ℓ.ord_le).Idx} (hX' : X' ∈ 𝒳) (h : X' ⊆ ℓ.bodyCubes X 3) :
      X' = X := h𝒳.eq_of_subset_bodyCubes hX le_rfl hX' h
  have hbox' := hbox.of_form (Y' := ℓ.bodyCubes X 3) (A' := A')
    (fun X' hX' h ↦ by
      obtain rfl := heq hX' h
      rw [← CubeGrid.unionSites_subset_unionSites, Label.unionSites_bodyCubes]
      exact Label.unionSites_subset_bodyDomain)
    (fun X' hX' h b hb ↦ by
      obtain rfl := heq hX' h
      have hsub := (Label.unionSites_subset_bodyDomain (ℓ := ℓ) (X := X') (k := 3)).trans hY
      have hb₀ := (mem_bondsIn.1 hb).1
      have hA' := hrep.form_le n le_rfl b (bondsIn_mono hsub hb) (by
        rw [layerOf_self]
        exact mem_inter.2 ⟨hsub hb₀, h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hb₀⟩)
      refine le_trans ?_ hρε
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA'.trans (hform n))
        (zero_le_one.trans hC₃)) zero_le_two)
  exact (H _ _ hC₁₉ |>.choose_spec.2 C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL _ _
    (h𝒳.subset_bodyCubes hX (by norm_num)) (h𝒳.subset_bodyCubes hX le_rfl) hY₃ _ _ κ E.new rfl
      rfl (hE.β_le.trans hE.βd_lt_one.le) hθ ε hε h16 h5 U₀ t α A' _ hover hE.t_nonneg htc hα1 _
        hdef R ρ B₆ z hbox' p hp (fun h X' hX' h' ↦ heq hX' h' ▸ hpR h) a ha hc₁₂).1

/-- **The field `𝐇₃` of the chain of the body is defined, with small data, at the pairs of the
constructions** (Core `prop:membership-operation`, its first field), for a compact connected `G` and
an odd `L ≥ 28`.  There are numbers `A` of `lem:argument-admissible`(ii), which depend on `G` and
`L` only, such that for all numbers `K`, `M_c`, `c₉`, `B₈` of `thm:minimiser` and `prop:free-data`
there are `c > 0` and `C'₃ ≥ 1` with the property `MinimiserConstants.IsBodyFirstBound`.  For these
`A` the numerical hypotheses on the families of the chain can be met by
`ArgumentNumbers.exists_chainFamilies_admitsArguments`. -/
theorem MinimiserConstants.exists_isBodyFirstDefined (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ A : ArgumentNumbers, A.Supplies hG L ∧
      ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {c₉ B₈ : ℝ},
        K.IsFreeDataConstants hr hG eMc c₉ B₈ →
        ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), K.IsBodyFirstBound hr hG eMc c₉ B₈ A c C₃ :=
  (ArgumentNumbers.exists_supplies hG hodd hL).imp fun _ hA ↦
    ⟨hA, fun hc ↦ hc.exists_isBodyFirstDefined hA⟩

end Defined

/-! ### The numerical hypotheses -/

namespace Label.ChainFamilies

variable [NeZero N] {G : GaugeGroup N}
variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {𝔟 : BoundaryParams C G} {κ : ℝ}

/-- **The families of the chain admit the small arguments** (Core `def:parameter-operators`(i),
`lem:argument-admissible`(ii)): the numerical hypotheses hold for the numbers `K` and for all
arguments with `t, α, γ₀ ≤ c`, over the new sequence for the first field and over the outer part of
the cut sequence for the second.  There are families with this property, by
`ArgumentNumbers.exists_chainFamilies_admitsArguments`.  The families use Hölder exponent
`1/2`, so the construction must choose the Core's `β_d ∈ (0, 1)` in `[1/2, 1)`. -/
def AdmitsSmallArguments (E : ChainFamilies h𝒳 hL 𝔟 κ) (K : ArgumentNumbers) (c : ℝ) : Prop :=
  ∀ {βd t α γ₀ : ℝ}, 1 / 2 ≤ βd → βd < 1 → 0 ≤ t → t ≤ c → α ≤ c → 0 ≤ γ₀ → γ₀ ≤ c →
    K.AdmitsArguments (h𝒳.chainNewSeq hL) E.new βd t α γ₀ ∧
      K.AdmitsArguments outerSeq[h𝒳, hL, 𝔟] E.outer βd t α γ₀

variable {E : ChainFamilies h𝒳 hL 𝔟 κ} {K : ArgumentNumbers} {c c' : ℝ}

/-- Families which admit the arguments up to `c` admit those up to a smaller number. -/
theorem AdmitsSmallArguments.mono (h : E.AdmitsSmallArguments K c) (hc : c' ≤ c) :
    E.AdmitsSmallArguments K c' :=
  fun hβ hβ₁ ht htc hα hγ hγc ↦ h hβ hβ₁ ht (htc.trans hc) (hα.trans hc) hγ (hγc.trans hc)

end Label.ChainFamilies

/-- **The families of the chain admit small arguments** (Core `def:parameter-operators`(i),
`lem:argument-admissible`), for an odd scale factor `L ≥ 28`: the numerical hypotheses of
`MinimiserConstants.IsBodyFirstBound` on the families and on the argument can be met, for any
numbers `K` of `lem:argument-admissible`, in the order of the constants of the Core.  For every
block size `L^w` of the walks above a cutoff there are the numbers `W`; for the size `γ` of the
second entries in the local domains there is `c > 0`, which depends on `K`, `L`, `W` and `γ` only;
and at block sizes `M_c` and `M` of `def:block-size`, on a torus with `10 M a_k < ℓ_𝕋`, there are
families of the chain with these numbers which admit all arguments with `t, α, γ₀ ≤ c`, over the new
sequence for the first field and over the outer part of the cut sequence for the second, and whose
terms read the second entries only.

The condition on the torus is a part of the hypotheses of `thm:r-operation`, `20 M a_k < ℓ_𝕋`. -/
theorem ArgumentNumbers.exists_chainFamilies_admitsArguments [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (K : ArgumentNumbers)
    {L : ℕ} (hodd : Odd L) (hL₀ : 28 ≤ L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∃ W : LocalisationWalkConstants L, W.w = w ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ W.γ₀ → ∃ c > (0 : ℝ),
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (𝔟 : BoundaryParams C G) {κ : ℝ}, C.L = L → 0 < 𝔟.M₁ → 1 ≤ κ →
        (W.data 0).IsBlockSize 1 (L ^ 𝔟.eMc) →
        (W.data 𝔟.eMc).IsBlockSize κ (L ^ C.eM) → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
        10 * C.L ^ C.eM < C.L ^ C.mT →
        ∃ E : Label.ChainFamilies h𝒳 hL 𝔟 κ, E.IsSupplied W γ ∧ E.IsPairFunction ∧
          E.AdmitsSmallArguments K c := by
  obtain ⟨w₀, h⟩ := Label.exists_chainFamilies hG hodd hL₀
  refine ⟨max w₀ (K.m₁ + 4), fun w hw ↦ ?_⟩
  obtain ⟨W, rfl, H⟩ := h w ((le_max_left _ _).trans hw)
  refine ⟨W, rfl, fun {γ} hγ hγ₀ ↦ ?_⟩
  obtain ⟨c, hc, hsm⟩ := K.exists_isSmall (L := L) (by omega) (200 * L) W.w
    (lt_min W.cE_pos (by norm_num : (0 : ℝ) < 1 / 48)) hγ
  refine ⟨c, hc, fun {C n ℓ P 𝒳} h𝒳 hL 𝔟 {κ} hCL hM₁ hκ hMc hM hγκ hT ↦ ?_⟩
  obtain ⟨E, hE, hS⟩ := H h𝒳 hL 𝔟 hCL hM₁ hκ hMc hM hγ hγ₀ hγκ
  refine ⟨E, hE, hS, fun {βd t α γ₀} hβ hβ₁ ht htc hα hγ₀ hγc ↦ ?_⟩
  have hsm' : K.IsSmall C.toScales.L (200 * L) E.eW (min W.cE (1 / 48)) γ t α γ₀ := by
    rw [hE.eW_eq, show C.toScales.L = L from hCL]
    exact hsm _ _ _ htc hα hγc
  have hw' := (le_max_right _ _).trans hw
  have hTc : 10 * C.L ^ 𝔟.eMc < C.L ^ C.mT :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)).trans_lt hT
  exact ⟨K.admitsArguments_of_isSupplied hE.new (hE.eW_eq ▸ K.isWalkFor W hCL hw' hM ℓ.ord_le
      Label.AreSmallOld.chainNewSeq_Ω_succ hT) hγ hβ hβ₁ ht hγ₀ hsm',
    K.admitsArguments_of_isSupplied hE.outer (hE.eW_eq ▸ K.isWalkFor W hCL hw' hMc ℓ.ord_le
      (Label.AreSmallOld.chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le) hTc) hγ hβ hβ₁ ht hγ₀ hsm'⟩

end CoreLean.WilsonLoop
