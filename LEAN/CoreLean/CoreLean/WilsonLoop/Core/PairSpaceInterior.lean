module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.InteriorReading

/-!
# The spaces of pairs read the second entry at the interior bonds only

The conditions of the spaces `𝔘^c_j(X; α₀, α₁)` of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:pair-space`) on the second entry `𝐉` of a pair are that it has its
values in `𝔤^c` and that it is of local divergence form at the interior bonds of `X`
(`def:local-divergence-form`): "no condition is imposed on `𝐉` at the bonds of `X` which are not
interior".  So membership in the space depends on the second entry at the interior bonds only (the
remark after `def:regular-terms`), which is the hypothesis of
`RegularFamily.IsRegular.interiorLocalOn`.

## Main results

* `CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.congr_interior`,
  `CoreLean.WilsonLoop.HasDivergenceSize.congr_interior`: the divergence form and the size of a
  second entry read it at the interior bonds only.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.congr_U`: the conditions on the configuration read the
  configuration only.
* `CoreLean.WilsonLoop.pairSpace_interiorSaturated`: membership in `𝔘^c_j(X; α₀, α₁, γ₀)` depends on
  the second entry at the interior bonds only;
  `CoreLean.WilsonLoop.DensitySpaces.core_regularPairs_interiorSaturated`: so does membership in
  the spaces of the regular terms of the Core's spaces `DensitySpaces.core`.

## References

* Core `def:pair-space`, `def:local-divergence-form`, the remark after `def:regular-terms`,
  `def:derived-terms`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The divergence form reads the second entry at the interior bonds only**: forms of `J` are
forms of every `J'` which agrees with `J` at the interior bonds of `X`. -/
theorem SecondEntryForms.IsFormOf.congr_interior {n : ℕ} [NeZero n] {F : SecondEntryForms N n}
    {G : GaugeGroup N} {a : ℂ} {U : Config N n} {X : Finset (Site n)}
    {J J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hJ : ∀ b : bondsIn X, (b : Fin 4 × Site n) ∈ innerBondsIn X → J b = J' b)
    (h : F.IsFormOf G a U X J) : F.IsFormOf G a U X J' where
  K_mem := h.K_mem
  K_antisymm := h.K_antisymm
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  eq b hb := (hJ _ hb).symm.trans (h.eq b hb)

/-- **The size of a second entry is read at the interior bonds only** (Core,
`def:local-divergence-form`). -/
theorem HasDivergenceSize.congr_interior {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
    {X : Finset (Site S.size)} {j : ℕ} {β γ : ℝ} {J J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hJ : ∀ b : bondsIn X, (b : Fin 4 × Site S.size) ∈ innerBondsIn X → J b = J' b)
    (h : HasDivergenceSize G S U X j β γ J) : HasDivergenceSize G S U X j β γ J' :=
  let ⟨F, hF, hs⟩ := h; ⟨F, hF.congr_interior hJ, hs⟩

variable {C : CubeSystem} {G : GaugeGroup N} {Br : ℝ} {j : ℕ} {X : Finset (Site C.size)}
  {α₀ α₁ : ℝ} {q q' : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}

/-- Two pairs with the same configuration have the same configuration on the torus. -/
theorem PairOn.toConfig_congr (h : q.U = q'.U) : q.toConfig = q'.toConfig := by
  unfold PairOn.toConfig
  rw [h]

/-- **The conditions of `def:pair-space` on the configuration read the configuration only.** -/
theorem IsPairSpaceConfigRep.congr_U (hq : q.U = q'.U)
    (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') :
    IsPairSpaceConfigRep C G Br j α₀ α₁ q' U A' :=
  { h with
    eq := fun b ↦ hq ▸ h.eq b
    plaq_pair_le := fun x μ ν hμν hx ↦ PairOn.toConfig_congr hq ▸ h.plaq_pair_le x μ ν hμν hx }

/-- **Membership in the space of pairs depends on the second entry at the interior bonds only**
(Core, `def:pair-space`, `def:local-divergence-form`; the remark after `def:regular-terms`): a pair
with values in `G^c` and `𝔤^c` which agrees with a pair of `𝔘^c_j(X; α₀, α₁, γ₀)` at the interior
bonds of `X` lies in the space, with the same representative. -/
theorem pairSpace_interiorSaturated [NeZero N] (P : PairSpaceParams N C G) (j : ℕ)
    (X : Finset (Site C.size)) (α₀ α₁ γ₀ : ℝ) :
    PairOn.InteriorSaturated G (pairSpace P j X α₀ α₁ γ₀) := by
  rintro q ⟨U, A', hrep, hder⟩ q' hq' h
  refine ⟨U, A', ⟨hrep.toIsPairSpaceConfigRep.congr_U h.1, fun b ↦ (hq' b).2,
    hrep.size.congr_interior h.2⟩, ?_⟩
  rwa [← PairOn.toConfig_congr h.1]

/-- **The spaces of the regular terms of the Core's spaces are saturated** (Core, `def:pair-space`,
the remark after `def:regular-terms`): membership in `𝔘^c_j(X; ᾱ₀, ᾱ₁)` depends on the second
entry at the interior bonds only, the hypothesis of `RegularFamily.IsRegular.isRegularAlong`. -/
theorem DensitySpaces.core_regularPairs_interiorSaturated [NeZero N] [CompactSpace G.carrier]
    (P : PairSpaceParams N C G) (ĝ : ℕ → ℝ)
    (derivedOver : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj))
    (relicFamilies : (m : ℕ) → (S : Finset (Site C.size)) →
      Set (PolydiscFamily (PairOn N S × (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N C.size))))
    (c : DensityConstants C G) (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) :
    PairOn.InteriorSaturated G
      ((DensitySpaces.core P ĝ derivedOver relicFamilies).regularPairs c j hj X) :=
  pairSpace_interiorSaturated P j _ _ _ _

end WilsonLoop

end CoreLean
