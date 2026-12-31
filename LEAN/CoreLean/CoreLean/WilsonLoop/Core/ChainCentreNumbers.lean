module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainSecondConfig

/-!
# The numbers of the centres of the chain

The configurations of the chain (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-pair`)
are formed at centres with a radius of the polydisc and a bound of `thm:background-field`(ii).  The
averages of a minimiser at complex data are the data, and the transformation of a base is close to
`1`, if these numbers and the number `a^v_0` of `thm:minimiser` are small in terms of `G`, `r_G` and
`L` (`DomainSeq.exists_complexAverages_minimiserAt_eq`,
`LocalisedSetting.exists_norm_gauge_sub_one_le`).  The Core chooses `a^v_0` and the radius small
before the chain; here this choice is one hypothesis, `Label.ChainCentre.HasSmallNumbers`.

For `a^v_0` and for the centres the choice is possible.  The conclusion of `thm:minimiser` holds at
a smaller `a^v_0` (`MinimiserConstants.IsMinimalOrbit.exists_a₀v_le`), and a base of the background
field is one on every smaller polydisc with the same bound
(`DomainSeq.IsSupportBackgroundBase.mono`), so the hypotheses of the first and of the second
configuration on the centres hold with the same fields and a smaller radius.

This alone does not discharge the hypothesis.  A smaller radius changes the numbers `ν`, at which
`lem:collar-flow` and `lem:chain-link` are assumed, and a smaller `a^v_0` changes the constants `K`
of `thm:minimiser`, and with them the cube tests, the numbers of the stages and the constants of
`prop:free-data` and `prop:box-pair`.  The construction of the chain has to be carried out from the
beginning with the smaller `K` and with the numbers `ν.shrink a`, and the two lemmata have to be
supplied for these; this is the order of the Core, which fixes the numbers first.

## Main definitions

* `Label.ChainCentre.HasSmallNumbers`: `a^v_0`, the radii and the products `B₆ρ` are at most `a`.
* `MinimiserCentre.withRadius`, `Label.ChainCentre.withRadius`: a centre with another radius.
* `FlowNumbers.shrink`: the numbers `ν` with a radius `ρ ≤ a`, `B₆ρ ≤ a`.

## Main statements

* `Label.AreSmallOld.IsFirstCentre.withRadius`, `Label.AreSmallOld.IsSecondCentre.withRadius`: the
  hypotheses on the centres at a smaller radius.
* `Label.AreSmallOld.IsFirstCentre.shrink`: the hypotheses on both centres hold at `ν.shrink a`, and
  the numbers are small (`Label.AreSmallOld.IsFirstCentre.hasSmallNumbers`).

## References

* Core, `def:chain-pair`, `thm:minimiser`, `thm:background-field`(ii), `thm:support`,
  `prop:first-configuration`, `prop:second-configuration`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Centres with another radius -/

/-- **A centre with another radius of the polydisc** (Core, `thm:background-field`(ii)). -/
@[simps]
def MinimiserCentre.withRadius {S : Scales} (Z : MinimiserCentre G S) (ρ : ℝ) :
    MinimiserCentre G S :=
  { Z with radius := ρ }

/-- **A centre of the chain with another radius of the polydiscs** (Core, `def:chain-pair`). -/
@[simps]
def Label.ChainCentre.withRadius {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (Z : ℓ.ChainCentre G)
    (ρ : ℝ) : ℓ.ChainCentre G :=
  { Z with radius := ρ }

/-- **The numbers `ν` with a radius which is small in terms of `a`**: the radius `ρ` is at most the
given one, `ρ ≤ a` and `B₆ρ ≤ a` (`FlowNumbers.shrink_radius_le`,
`FlowNumbers.bound_mul_radius_shrink_le`, for `B₆ ≥ 0`). -/
@[simps]
def FlowNumbers.shrink (ν : FlowNumbers) (a : ℝ) : FlowNumbers :=
  { ν with radius := min ν.radius (a / (ν.bound + 1)) }

namespace FlowNumbers

variable {ν : FlowNumbers} {a : ℝ}

theorem shrink_radius_pos (hρ : 0 < ν.radius) (ha : 0 < a) (hB : 0 ≤ ν.bound) :
    0 < (ν.shrink a).radius :=
  lt_min hρ (by positivity)

theorem shrink_radius_le_radius : (ν.shrink a).radius ≤ ν.radius := min_le_left _ _

/-- The radius of `ν.shrink a` is at most `a`. -/
theorem shrink_radius_le (ha : 0 ≤ a) (hB : 0 ≤ ν.bound) : (ν.shrink a).radius ≤ a :=
  (min_le_right _ _).trans (div_le_self ha (by linarith))

/-- The product of the bound and the radius of `ν.shrink a` is at most `a`. -/
theorem bound_mul_radius_shrink_le (ha : 0 ≤ a) (hB : 0 ≤ ν.bound) :
    ν.bound * (ν.shrink a).radius ≤ a := by
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hB).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith

end FlowNumbers

variable [NeZero N] [CompactSpace G.carrier]

/-- **The regular data of a centre are those of the centre with a smaller radius** (Core,
`def:chain-pair`(ii)): the base of the background field restricts to a smaller polydisc, with the
same bound (`DomainSeq.IsSupportBackgroundBase.mono`). -/
theorem DomainSeq.IsRegularCentre.withRadius {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Y : Finset (Site S.size)} {a₀v a₁v ρ : ℝ} {Z : MinimiserCentre G S}
    (h : D.IsRegularCentre hr hG Y a₀v a₁v Z) (hρ : ρ ≤ Z.radius) :
    D.IsRegularCentre hr hG Y a₀v a₁v (Z.withRadius ρ) :=
  { h with isBase := h.isBase.mono hρ }

/-- **The centre of a reference field with a smaller radius** (Core, before
`eq:localised-minimiser`). -/
theorem LocalisedSetting.IsReferenceCentre.withRadius {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers} {ρ : ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} (h : 𝔖.IsReferenceCentre hr hG ν U Z) (hρ : ρ ≤ ν.radius) :
    𝔖.IsReferenceCentre hr hG { ν with radius := ρ } U (Z.withRadius ρ) where
  toIsRegularCentre := h.toIsRegularCentre.withRadius (hρ.trans h.radius_le)
  data_eq := h.data_eq
  radius_le := le_rfl
  bound_eq := h.bound_eq

/-! ### The centres of the first and of the second configuration -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The numbers of the centres of the chain are small**: the number `a^v_0` of `thm:minimiser`,
the radius `ρ` of the polydiscs of the configurations of the chain, and the products `B₆ρ` for them
and for the centre `Zr` of the reference field are at most `a`.

This is not a hypothesis of the propositions of the Core on the configurations of the chain, which
has fixed `a^v_0` and the radii `C_dε` of `thm:background-field` before (`thm:minimiser`,
`thm:background-field`, `def:chain-pair`), "small enough" in terms of `L` and `G`.  With `a` the
number of `DomainSeq.exists_complexAverages_minimiserAt_eq` and of
`LocalisedSetting.exists_norm_gauge_sub_one_le`, which depends on `G`, `r_G` and `L` only, it says
that they were chosen so.  The choice is possible for `a^v_0`
(`MinimiserConstants.IsMinimalOrbit.exists_a₀v_le`) and for the centres
(`AreSmallOld.IsFirstCentre.shrink`), but it changes the constants `K` of `thm:minimiser` and the
numbers `ν`: whoever uses the propositions forms the chain at the smaller constants, with
`lem:collar-flow` and `lem:chain-link` for them (see the module docstring). -/
structure ChainCentre.HasSmallNumbers (Z : ℓ.ChainCentre G) (Zr : MinimiserCentre G C.toScales)
    (a₀v a : ℝ) : Prop extends Z.HasSmallPolydisc a₀v a where
  bound_mul_radius_reference_le : Zr.bound * Zr.radius ≤ a

omit [NeZero N] [CompactSpace G.carrier] in
/-- The numbers of the centres with a larger bound. -/
theorem ChainCentre.HasSmallNumbers.mono {Z : ℓ.ChainCentre G} {Zr : MinimiserCentre G C.toScales}
    {a₀v a a' : ℝ} (h : Z.HasSmallNumbers Zr a₀v a) (ha : a ≤ a') : Z.HasSmallNumbers Zr a₀v a' :=
  ⟨h.toHasSmallPolydisc.mono ha, h.bound_mul_radius_reference_le.trans ha⟩

namespace AreSmallOld

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
  {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {t tΛ ρ a : ℝ}

/-- **The hypotheses of `prop:first-configuration` on the reference field and the centres hold at a
smaller radius** (Core), with the same fields. -/
theorem IsFirstCentre.withRadius (h : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t)
    (hρ : ρ ≤ ν.radius) : h𝒳.IsFirstCentre hL 𝔫 R s { ν with radius := ρ } Y z (Zr.withRadius ρ)
      (Z.withRadius ρ) t where
  nonneg := h.nonneg
  isReferenceField := h.isReferenceField
  chainStep_eq_one := h.chainStep_eq_one
  isReferenceCentre := h.isReferenceCentre.withRadius hρ
  isRegularCentre := h.isRegularCentre.withRadius (hρ.trans h.radius_le)
  radius_le := le_rfl
  bound_eq := h.bound_eq
  boxField_eq := h.boxField_eq

/-- **The hypotheses of `prop:second-configuration` on the reference field and the centres hold at a
smaller radius** (Core), with the same fields. -/
theorem IsSecondCentre.withRadius (h : h𝒳.IsSecondCentre hL 𝔫 R s ν Y z Zr Z t tΛ)
    (hρ : ρ ≤ ν.radius) (hρZ : ρ ≤ Z.radius) :
    h𝒳.IsSecondCentre hL 𝔫 R s { ν with radius := ρ } Y z (Zr.withRadius ρ) (Z.withRadius ρ) t
      tΛ where
  isReferenceField := h.isReferenceField
  isReferenceCentre := h.isReferenceCentre.withRadius hρ
  exists_isBoxFrame := h.exists_isBoxFrame
  isRegularCentre := h.isRegularCentre.withRadius hρZ
  cutReference_eq := h.cutReference_eq

/-- **Centres of the chain with small numbers** (Core, the choice of the radii of
`thm:background-field`): for `a^v_0 ≤ a` the centres of the first configuration, taken with the
radius of `ν.shrink a` (`IsFirstCentre.withRadius`), have the property `HasSmallNumbers`. -/
theorem IsFirstCentre.hasSmallNumbers (h : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t) (ha : 0 ≤ a)
    (ha₀ : ν.a₀v ≤ a) (hB : 0 ≤ ν.bound) :
    (Z.withRadius (ν.shrink a).radius).HasSmallNumbers (Zr.withRadius (ν.shrink a).radius) ν.a₀v
      a where
  a₀v_le := ha₀
  bound_mul_radius_reference_le :=
    (congrArg (· * _) h.isReferenceCentre.bound_eq).trans_le (FlowNumbers.bound_mul_radius_shrink_le
      ha hB)
  radius_le := FlowNumbers.shrink_radius_le ha hB
  bound_mul_radius_le :=
    (congrArg (· * _) h.bound_eq).trans_le (FlowNumbers.bound_mul_radius_shrink_le ha hB)

/-- **The centres of the chain with small numbers** (Core, the choice of the radii of
`thm:background-field`): for `a^v_0 ≤ a` the hypotheses of the first and of the second configuration
on the centres hold at the numbers `ν.shrink a`, with the same fields, and the numbers of the
centres are then small. -/
theorem IsFirstCentre.shrink {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
    {Zr₂ : MinimiserCentre G C.toScales} (h : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t)
    (h₂ : h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ z Zr₂ Z t tΛ)
    (ha : 0 ≤ a) (ha₀ : ν.a₀v ≤ a) (hB : 0 ≤ ν.bound) :
    h𝒳.IsFirstCentre hL 𝔫 R s (ν.shrink a) Y z (Zr.withRadius (ν.shrink a).radius)
        (Z.withRadius (ν.shrink a).radius) t ∧
      h𝒳.IsSecondCentre hL 𝔫 R s (ν.shrink a) Y₂ z (Zr₂.withRadius (ν.shrink a).radius)
        (Z.withRadius (ν.shrink a).radius) t tΛ ∧
      (Z.withRadius (ν.shrink a).radius).HasSmallNumbers (Zr.withRadius (ν.shrink a).radius)
        (ν.shrink a).a₀v a :=
  have hρ : (ν.shrink a).radius ≤ ν.radius := FlowNumbers.shrink_radius_le_radius
  ⟨h.withRadius hρ, h₂.withRadius hρ (hρ.trans h.radius_le), h.hasSmallNumbers ha ha₀ hB⟩

end AreSmallOld

end Label

end CoreLean.WilsonLoop
