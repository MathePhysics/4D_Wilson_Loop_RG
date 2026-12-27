module

public import CoreLean.RetainedMinimiserRegularStatement
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.ReferenceField
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.SmallFieldNormGauge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.Pi

/-!
# Reference fields and bases of a localised sequence — norms, gauge covariance, upstream's class

The reference fields and the bases of the estimates for the minimisers of localised sequences
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:chain-estimates`, `eq:unit-gauge`,
`eq:base`; `Core/ReferenceField.lean`) are covariant under the gauge transformations with values in
`G`, and the norms `eq:unit-norms` are invariant.  The proof of `lem:collar-response` uses it to
pass to the gauge of `Q(x)` ("The gauge": "the norms … do not change").

The API of the norms `n_c(x)` and `[c]_β(x)` comes from upstream's suprema over the points with a
property (`RetainedSmallField.supOn`) and restricted Hölder numbers
(`RetainedSmallField.holderNormOn`).  The file also compares the regularity on the cubes of the
class, `Blocks.DomSeq.RegClass`, with upstream's.

## Main statements

* `CoreLean.Blocks.DomSeq.regClass_univ_iff_retainedMinimiserRegularOnClass`: on the torus
  `RegClass` is upstream's `RetainedVariational.RetainedMinimiserRegularOnClass`
  (`cor:minimiser-regular`); `CoreLean.Blocks.regOnCube_iff_retained`, the same on one cube.
* `CoreLean.WilsonLoop.HasUnitGaugeOn.hasGaugeOn`: the gauge of `eq:unit-gauge` is one of
  `def:pair-space`(i); `CoreLean.WilsonLoop.IsBaseRep.holderBoundOn`: the Hölder condition of
  `eq:base` is one of `def:local-divergence-form`.
* `CoreLean.WilsonLoop.unitNorm_le_comparisonFieldSize`: `N(H; x)` is at most the left side of
  `eq:comparison`; `CoreLean.WilsonLoop.DomainSeq.spacingAt_eq_vectorBlockSpacing`: `a_{j(x)}` is
  upstream's spacing of the block of `x`.
* `CoreLean.WilsonLoop.LocalisedSetting.weightedUnitNorm_eq_supOn`, `unitHolder_eq_holderNormOn`:
  the norms in terms of upstream's, and from this `weightedUnitNorm_le_iff`, `unitHolder_le_iff`.
* `CoreLean.WilsonLoop.unitNorm_gauge`, `gradIncrement_gauge`,
  `CoreLean.WilsonLoop.LocalisedSetting.weightedUnitNorm_gauge`, `unitHolder_gauge`: the invariance
  of `N(c; x)`, of the increments of the first differences, of `n_c(x)` and of `[c]_β(x)`.
* `CoreLean.WilsonLoop.IsReferenceField.gauge`, `CoreLean.WilsonLoop.IsBaseRep.gauge`,
  `CoreLean.WilsonLoop.IsBase.gauge`: the gauge transforms of a reference field and of a base are
  a reference field and a base with the same constant; the form of the base becomes `Ad_u 𝐒`.

## References

* Core `sec:chain-estimates`, `eq:unit-gauge`, `eq:unit-norms`, `eq:base`, `lem:collar-response`,
  `lem:covariance`(ii), `eq:current-covariance`, `def:regular-pairs`(ii), `cor:minimiser-regular`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The regularity on the class is upstream's -/

/-- The condition on one cube is upstream's `RetainedVariational.RetainedMinimiserRegularOnCube`. -/
theorem Blocks.regOnCube_iff_retained [NeZero N] {G : GaugeGroup N} (S : Lattices.SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (j : ℕ) (c : Fin 4 → ℤ) (s : ℕ) (α : ℝ) :
    RegOnCube G S.L U j c s α ↔
      RetainedVariational.RetainedMinimiserRegularOnCube G S U j c s α :=
  exists₂_congr fun _ _ ↦ by simp only [true_implies]

/-- **On the torus `RegClass` is upstream's regularity on the class** (`cor:minimiser-regular`). -/
theorem Blocks.DomSeq.regClass_univ_iff_retainedMinimiserRegularOnClass [NeZero N]
    {G : GaugeGroup N} (S : Lattices.SeqDom) (U : Config N (SequenceAverages.N0 S)) (α : ℝ) :
    S.toDomSeq.RegClass G S.mM U α Set.univ ↔
      RetainedVariational.RetainedMinimiserRegularOnClass G S U α :=
  forall₂_congr fun _ _ ↦ forall₃_congr fun _ _ _ ↦
    (forall_prop_of_true fun _ _ ↦ trivial).trans (regOnCube_iff_retained S U _ _ _ α)

namespace WilsonLoop

open Blocks Transports LatticePaths

/-! ### The gauge of the units and the gauge of the space of pairs -/

/-- **The gauge of `eq:unit-gauge` on `Q` is a gauge of `def:pair-space`(i)** on every set of the
covering space over `Q`, in the unit `a` and with the same constant: it is lifted by the covering
map, and the second order is dropped.  `HasGaugeOn.exists_torus` and `HasGaugeOn.descend` go back to
the torus. -/
theorem HasUnitGaugeOn.hasGaugeOn [NeZero n] {G : GaugeGroup N} {a₀ a t : ℝ} {U : Config N n}
    {Q : Finset (Site n)} (h : HasUnitGaugeOn G a₀ a U Q t) {D : Set (Fin 4 → ℤ)}
    (hD : ∀ z ∈ D, ofs 0 z ∈ Q) : HasGaugeOn G a₀ U D a t := by
  obtain ⟨u, A, r₀, r₁, r₂, hr, hA, hdA, -⟩ := h
  have h₀ := r₀.coe_nonneg
  have h₁ := r₁.coe_nonneg
  have h₂ := r₂.coe_nonneg
  refine ⟨fun z ↦ u (ofs 0 z), fun μ z ↦ A μ (ofs 0 z), fun μ z hz hz' ↦ ?_,
    fun μ ν z hz hν hμ hμν ↦ ?_⟩
  · obtain ⟨hl, he, hb⟩ := hA _ (mem_bondsIn_ofs (hD z hz) (hD _ hz'))
    refine ⟨hl, ?_, hb.trans (by linarith)⟩
    simpa only [Config.gauge, ofs_add_single_one] using he
  · have hQ : plaqCorners (ofs 0 z) μ ν ⊆ Q := plaqCorners_subset_iff.2
      ⟨hD z hz, by simpa only [ofs_add_single_one] using hD _ hμ,
        by simpa only [ofs_add_single_one] using hD _ hν,
        by simpa only [ofs_add_single_one] using hD _ hμν⟩
    have h := hdA _ μ ν hQ
    simp only [gradU, Dfw, Pi.one_apply, Ad_one] at h
    simp only [ofs_add_single_one]
    exact h.trans (by linarith)

/-! ### The invariance of the norms -/

section Norms

variable {S : Scales} {U : Config N S.size} {c : Form1 N S.size} {x : Site S.size}
  {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The norm `N(c; x)` is gauge invariant** (Core, the proof of `lem:collar-response`, "The
gauge": "the norms … do not change"), for a transformation which is unitary at `x`. -/
theorem unitNorm_gauge (a : ℝ) (hu : (u x : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    unitNorm (U.gauge u) (AdF1 u c) a x = unitNorm U c a x := by
  have h₁ : ‖fun μ ↦ AdF1 u c μ x‖ = ‖fun μ ↦ c μ x‖ :=
    Pi.norm_congr fun μ ↦ by rw [AdF1, SupportCont.opNorm_Ad_unitary hu]
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.gauge u) (AdF1 u c) i x‖ =
      ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ :=
    Pi.norm_congr fun i ↦ by rw [gradU_gauge, SupportCont.opNorm_Ad_unitary hu]
  rw [unitNorm, h₁, h₂, unitNorm]

/-- The increments of the first differences are gauge invariant. -/
theorem gradIncrement_gauge (hu : (u x : Mat) ∈ unitaryGroup (Fin N) ℂ) {z : Site S.size}
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) :
    gradIncrement (U.gauge u) (AdF1 u c) x z γ = gradIncrement U c x z γ :=
  Pi.norm_congr fun i ↦ by
    rw [gradU_gauge, gradU_gauge, Ad_hol_gauge_sub hγ.isPathFromTo,
      SupportCont.opNorm_Ad_unitary hu]

/-- **`N(H; x)` is at most the left side of `eq:comparison`**, whose first two terms it consists
of. -/
theorem unitNorm_le_comparisonFieldSize {G : GaugeGroup N} (V : GField G S.size)
    (H : Form1 N S.size) {a : ℝ} (ha : 0 ≤ a) (x : Site S.size) :
    unitNorm V.toConfig H a x ≤ comparisonFieldSize V H a x :=
  le_add_of_nonneg_right (by positivity)

end Norms

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **`a_{j(x)}` is upstream's spacing `WalkLocal.vectorBlockSpacing` of the block of a site**, for
the sequence as a sequence of upstream. -/
theorem spacingAt_eq_vectorBlockSpacing [NeZero R] (x : Site S.size) :
    D.spacingAt x = WalkLocal.vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) := by
  have h := S.spacing_div_spacing (D.toDomSeq.sc x) 0
  rw [div_eq_iff (S.spacing_pos 0).ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
  rw [WalkLocal.vectorBlockSpacing, D.sc_toSeqDom_cast, D.a0_toSeqDom, spacingAt, h, mul_comm]
  rfl

end DomainSeq

/-! ### The norms `n_c(x)` and `[c]_β(x)` -/

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {𝔖 : LocalisedSetting he R he' R'} {U : Config N S.size} {c : Form1 N S.size} {x : Site S.size}
  {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {β δ r : ℝ}

section WeightedUnitNorm

variable [NeZero R']

/-- `n_c(x)` is upstream's supremum over the points with a property. -/
theorem weightedUnitNorm_eq_supOn : 𝔖.weightedUnitNorm δ U c x =
    RetainedSmallField.supOn (· ∈ 𝔖.plusSites)
      fun y ↦ Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U c (𝔖.D.spacingAt y) y := rfl

/-- `n_c(x)` is nonnegative. -/
theorem weightedUnitNorm_nonneg : 0 ≤ 𝔖.weightedUnitNorm δ U c x :=
  RetainedSmallField.supOn_nonneg fun y ↦
    mul_nonneg (Real.exp_nonneg _) (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le)

/-- `n_c(x) ≤ r` iff every term of the supremum is at most `r`. -/
theorem weightedUnitNorm_le_iff (hr : 0 ≤ r) : 𝔖.weightedUnitNorm δ U c x ≤ r ↔
    ∀ y ∈ 𝔖.plusSites, Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U c (𝔖.D.spacingAt y) y ≤ r :=
  RetainedSmallField.supOn_le_iff hr

/-- The supremum `n_c(x)` is at most a bound of `N(c; ·)` at the sites of `Y'^+`. -/
theorem weightedUnitNorm_le_of_unitNorm_le {m : ℝ} (hδ : 0 ≤ δ) (hm : 0 ≤ m)
    (h : ∀ y ∈ 𝔖.plusSites, unitNorm U c (𝔖.D.spacingAt y) y ≤ m) (x : Site S.size) :
    𝔖.weightedUnitNorm δ U c x ≤ m := by
  refine (weightedUnitNorm_le_iff hm).2 fun y hy ↦ (mul_le_of_le_one_left
    (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le) (Real.exp_le_one_iff.2 ?_)).trans (h y hy)
  have := mul_nonneg hδ (𝔖.D'.siteDist_nonneg x y)
  linarith

/-- The terms of the supremum `n_c(x)`. -/
theorem le_weightedUnitNorm {y : Site S.size} (hy : y ∈ 𝔖.plusSites) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U c (𝔖.D.spacingAt y) y ≤
      𝔖.weightedUnitNorm δ U c x :=
  (weightedUnitNorm_le_iff weightedUnitNorm_nonneg).1 le_rfl y hy

/-- The norm `n_c(x)` is gauge invariant. -/
theorem weightedUnitNorm_gauge (δ : ℝ)
    (hu : ∀ y ∈ 𝔖.plusSites, (u y : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    𝔖.weightedUnitNorm δ (U.gauge u) (AdF1 u c) x = 𝔖.weightedUnitNorm δ U c x :=
  congrArg sSup (Set.image_congr fun y hy ↦ by rw [unitNorm_gauge _ (hu y hy)])

end WeightedUnitNorm

/-- **`[c]_β(x)` is `a(x)²` times upstream's Hölder number of `∇_U c`** (`eq:holder` at the scale
`j(x)`) for the pairs with the first site `x` and the second one in `X`. -/
theorem unitHolder_eq_holderNormOn : 𝔖.unitHolder β U c x = 𝔖.D.spacingAt x ^ 2 *
    RetainedSmallField.holderNormOn S.L (𝔖.D.toDomSeq.sc x) U β (gradU (S.spacing 0 : ℂ) U c)
      fun _ y z ↦ y = x ∧ z ∈ 𝔖.X := by
  refine congrArg (_ * sSup ·) (Set.ext fun t ↦ exists_congr fun i ↦ ⟨?_, ?_⟩)
  · rintro ⟨z, hz, γ, h⟩
    exact ⟨x, z, γ, ⟨rfl, hz⟩, h⟩
  · rintro ⟨_, z, γ, ⟨rfl, hz⟩, h⟩
    exact ⟨z, hz, γ, h⟩

/-- `[c]_β(x)` is nonnegative. -/
theorem unitHolder_nonneg : 0 ≤ 𝔖.unitHolder β U c x :=
  unitHolder_eq_holderNormOn ▸ mul_nonneg (sq_nonneg _) RetainedSmallField.holderNormOn_nonneg

/-- **`[c]_β(x) ≤ r` iff `a(x)² ‖Ad_{U(γ)} (∇_U c)(z) - (∇_U c)(x)‖ ≤ r (|z - x|₁ / a(x))^β`** for
the pairs of the supremum. -/
theorem unitHolder_le_iff (hr : 0 ≤ r) : 𝔖.unitHolder β U c x ≤ r ↔
    ∀ z ∈ 𝔖.X, ∀ γ, x ≠ z → d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x → IsShortest x z γ →
      𝔖.D.spacingAt x ^ 2 * gradIncrement U c x z γ ≤
        r * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β := by
  have ha : 0 < 𝔖.D.spacingAt x ^ 2 := pow_pos (𝔖.D.spacingAt_pos x) 2
  have key : ∀ z γ, x ≠ z → ((∀ i, ((d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x) ^ (-β) *
      ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x‖ ≤
        r / 𝔖.D.spacingAt x ^ 2) ↔ 𝔖.D.spacingAt x ^ 2 * gradIncrement U c x z γ ≤
          r * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β) := fun z γ hz ↦ by
    have hd : 0 < (d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x := by
      have h1 := (dinf_pos.2 hz).trans_le (dinf_le_d1 x z)
      have h2 := S.L_pos
      positivity
    have hp := Real.rpow_pos_of_pos hd β
    rw [← le_div_iff₀' ha, gradIncrement, pi_norm_le_iff_of_nonneg (by positivity)]
    refine forall_congr' fun i ↦ ?_
    rw [Real.rpow_neg hd.le, inv_mul_le_iff₀ hp, mul_comm r, mul_div_assoc]
  rw [unitHolder_eq_holderNormOn, ← le_div_iff₀' ha,
    RetainedSmallField.holderNormOn_le_iff (by positivity)]
  exact ⟨fun h z hz γ hne hd hγ ↦ (key z γ hne).1 fun i ↦ h i x z γ ⟨rfl, hz⟩ hne hd hγ,
    fun h i y z γ ⟨hy, hz⟩ hne hd hγ ↦ by
      subst hy; exact (key z γ hne).2 (h z hz γ hne hd hγ) i⟩

/-- **The bound of an increment by `[c]_β(x)`**: `a(x)² ‖Ad_{U(γ)} (∇_U c)(z) - (∇_U c)(x)‖ ≤
[c]_β(x) (|z - x|₁ / a(x))^β` for the pairs of the supremum. -/
theorem gradIncrement_le_unitHolder {z : Site S.size} {γ : List (Bond S.size)} (hz : z ∈ 𝔖.X)
    (hne : x ≠ z) (hd : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hγ : IsShortest x z γ) :
    𝔖.D.spacingAt x ^ 2 * gradIncrement U c x z γ ≤
      𝔖.unitHolder β U c x * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β :=
  (unitHolder_le_iff unitHolder_nonneg).1 le_rfl z hz γ hne hd hγ

/-- The seminorm `[c]_β(x)` is gauge invariant. -/
theorem unitHolder_gauge (β : ℝ) (hu : (u x : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    𝔖.unitHolder β (U.gauge u) (AdF1 u c) x = 𝔖.unitHolder β U c x := by
  simp only [unitHolder_eq_holderNormOn]
  rw [← RetainedSmallField.holderNormOn_gauge_of_unitary S.L _ U β _ fun _ _ _ h ↦ h.1 ▸ hu]
  congr 2
  exact funext₂ fun i y ↦ gradU_gauge _ u i y

end LocalisedSetting

/-! ### The gauge transforms of reference fields and bases -/

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {G : GaugeGroup N}
  {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {βd t τ : ℝ}

/-- **The gauge transforms of a reference field are reference fields** with the same constant. -/
theorem IsReferenceField.gauge {U : SupportField G 𝔖.X} (h : IsReferenceField 𝔖 hG t U)
    (u : Site S.size → G.carrier) : IsReferenceField 𝔖 hG t (U.gauge u) where
  mem_regularFields := gauge_mem_regularFields h.mem_regularFields u
  regClass := h.regClass.of_eq_gauge (fun x _ ↦ (u x).2) fun μ x hx hx' ↦
    SupportField.eqOnBondsIn_extend_gauge U u (μ, x) (mem_bondsIn.2
      ⟨𝔖.Y_subset_X hx, 𝔖.Y_subset_X hx'⟩)
  unitGauge x hx := (h.unitGauge x hx).of_eqOnBondsIn_gauge u
    ((SupportField.eqOnBondsIn_extend_gauge U u).mono (𝔖.unitCube_subset x hx))

/-- **The Hölder condition of `eq:base` is one of `def:local-divergence-form`** at each site `x` of
`Y`: the first differences of `𝐒` satisfy `HolderBoundOn` for the pairs with the first site `x`, at
the scale of `b(x)`, with the constant `τ / (a(x) b(x))` and the exponent `½ (1 + β_d)`, for every
choice of the cells.  The converse fails in general, as `HolderBoundOn` counts only the pairs whose
box of cells lies in `X`, and `eq:base` all pairs of sites of `X`. -/
theorem IsBaseRep.holderBoundOn {U W : Config N S.size} {A : Form1 N S.size}
    (h : IsBaseRep 𝔖 hG βd τ U A W) {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (cell : Fin 4 × Fin 4 → Set (Fin 4 → ℤ)) :
    HolderBoundOn U 𝔖.X {x} (S.L ^ 𝔖.D'.toDomSeq.sc x) cell (gradU (S.spacing 0 : ℂ) U A)
      (τ / (𝔖.D.spacingAt x * 𝔖.D'.spacingAt x)) ((1 + βd) / 2) := by
  intro i y z γ hy hz hγ _ hd _
  obtain rfl := mem_singleton.1 hy
  have hab := mul_pos (𝔖.D.spacingAt_pos y) (𝔖.D'.spacingAt_pos y)
  rw [div_mul_eq_mul_div, le_div_iff₀' hab, Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ Ad (U.hol γ)
    (gradU (S.spacing 0 : ℂ) U A i z) - gradU (S.spacing 0 : ℂ) U A i y) i) hab.le).trans
      (h.gradIncrement_le y hx z hz γ hγ hd)

/-- **The gauge transforms of a base are bases** with the same constant, over the transformed field
and with the form `Ad_u 𝐒`, for a gauge transformation with values in `G`. -/
theorem IsBaseRep.gauge {U W : Config N S.size} {A : Form1 N S.size}
    (h : IsBaseRep 𝔖 hG βd τ U A W) {u : Site S.size → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    IsBaseRep 𝔖 hG βd τ (U.gauge u) (AdF1 u A) (W.gauge u) where
  eq b hb := by
    simp only [Config.gauge, h.eq b hb, expMul, AdF1]
    rw [← Ad_smul, ← expU_conj]
    group
  form_mem b hb := GaugeGroup.Ad_mem_lieC_of_mem (hu _) (h.form_mem b hb)
  unitNorm_le x hx := (unitNorm_gauge _ (G.unitary _ (hu x))).trans_le (h.unitNorm_le x hx)
  current_le x hx := by
    have hJ : ‖fun μ ↦ current (S.spacing 0 : ℂ) hG (W.gauge u) μ x‖ =
        ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ :=
      Pi.norm_congr fun μ ↦ by
        rw [current_gauge_of_mem_carrier _ hG _ hu, AdF1, G.opNorm_Ad (hu x)]
    rw [hJ]
    exact h.current_le x hx
  gradIncrement_le x hx z hz γ hγ hd :=
    (congrArg _ (gradIncrement_gauge (G.unitary _ (hu x)) hγ)).trans_le
      (h.gradIncrement_le x hx z hz γ hγ hd)

/-- **The gauge transforms of a base are bases** over the transformed field, with the same constant,
for a gauge transformation with values in `G`. -/
theorem IsBase.gauge {U : SupportField G 𝔖.X} {W : Config N S.size} (h : IsBase 𝔖 hG βd τ U W)
    (u : Site S.size → G.carrier) :
    IsBase 𝔖 hG βd τ (U.gauge u) (W.gauge fun x ↦ (u x : GLN)) :=
  let ⟨_, hA⟩ := h
  ⟨_, (hA.gauge fun x ↦ (u x).2).congr (SupportField.eqOnBondsIn_extend_gauge U u).symm
    (.refl _ _)⟩

end WilsonLoop

end CoreLean

end
