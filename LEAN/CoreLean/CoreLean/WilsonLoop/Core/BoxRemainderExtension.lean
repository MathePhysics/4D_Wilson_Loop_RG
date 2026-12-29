module

public import CoreLean.WilsonLoop.Core.BoxDenominator
public import CoreLean.WilsonLoop.Core.BoxRemainderLocality
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.PairSpace

/-!
# The holomorphic extension of `I^r_X`: the last clause of `prop:box-denominator`

Core `prop:box-denominator` ends: `I` is a function of `V^out_n` with `‖I‖_∞ ≤ C₁₄ M⁵`, "which
extends to a holomorphic function with this bound and with `|Im I| ≤ π/3` when `V^out_n` is
replaced by the averages of the order `n` of a configuration `𝐔` with
`(𝐔, 𝐉) ∈ 𝔘^c_n(X; α_{0,n}, α_{1,n})`".  The bound for real fields is `box_denominator`.  This file
states the extension, with one number `C₁₄` for both.  `thm:r-operation` uses it for the analyticity
of the new terms.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxRemainderExtension`: a function of `𝐔` is such an extension on a
  set of pairs.
* `CoreLean.WilsonLoop.MinimiserConstants.HoldsInBoxRegime`: the regime of the proposition without
  the field `V_n` and its tests.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxExtensionConstants`: the numbers of the extension.

## Main statements

* `CoreLean.WilsonLoop.Label.IsBoxRemainderExtension.abs_boxRemainder_le`: at the averages of the
  gauge fields of the set, the extension bounds `I` itself.

The extension exists: `box_remainder_extension` and `box_denominator_extension` in
`Core/BoxDenominatorExtension.lean`.

## Implementation notes

* **A function of `𝐔`.**  The extension is a function of the configuration on the bonds of `X` and
  not of the second entry `𝐉`; it is holomorphic on the pairs in the sense of
  `PairOn.HolomorphicOn`, as the regular terms are (`RegularFamily.IsRegular`).
* **The real points.**  The value at a gauge field `U` is `I` at the averages `M^n(U)`.  `U` is a
  field on the whole torus which agrees with `𝐔` on the bonds of `X`.  The choice outside of `X`
  does not matter (`Label.IsSmallOld.boxRemainder_fieldAverage_congr`).
* **One number `C₁₄`.**  The bound of the extension is
  `½ d D (log 2π + max{|log κ''/2|, |log(C_H + 1)|})` plus an absolute constant, for the numbers
  `κ''`, `C_H` of the proof, thus at most `C M⁴ log M`.  As for the real bound it is absorbed in
  `M⁵` for `M` large.
* **No tests.**  The proposition takes `V_n` as in `prop:box-background`, that is, with the tests
  not zero.  The averages of a pair satisfy no test; their plaquettes are of the size `α_{0,n}`, not
  `ε_n`.  The proof uses `prop:free-data` with `O(α_{0,n} + α_{1,n})` in the place of `ε`, where
  the Core has `max{5 ε_n, C α_{1,n}}`.

## References

* Core, `prop:box-denominator` ("The extension"), `def:pair-space`, `prop:box-general`,
  `prop:free-data`(iii), `prop:relative-average-order`, `thm:r-operation`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

/-- **`I` is a holomorphic extension of `I^r_X` to the set `D` of pairs on `X`, with the bound `c`**
(Core, `prop:box-denominator`, the last clause, with `D = 𝔘^c_n(X; α_{0,n}, α_{1,n})` and
`c = C₁₄ M⁵`): `I` is a function of the configuration `𝐔` on the bonds of `X`, holomorphic on `D`,
equal to `I^r_X` at the averages of the order `n` of `𝐔` where `𝐔` is a gauge field, with
`|I| ≤ c` and `|Im I| ≤ π/3` on `D`. -/
structure IsBoxRemainderExtension {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
    (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
    (R : SignedPerm (Fin 4)) (s : ℝ) {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (D : Set (PairOn N ((C.pi n ℓ.ord_le).unionSites X))) (c : ℝ)
    (I : (bondsIn ((C.pi n ℓ.ord_le).unionSites X) → Matrix.GeneralLinearGroup (Fin N) ℂ) → ℂ) :
    Prop where
  /-- `I` is holomorphic on `D`. -/
  holomorphicOn : PairOn.HolomorphicOn G D fun q ↦ I q.U
  /-- At a gauge field `U`, `I` is `I^r_X` at the averages of the order `n` of `U`. -/
  eq_boxRemainder : ∀ q ∈ D, ∀ U : GField G C.size, (∀ b, q.U b = U b.1.1 b.1.2) →
    I q.U = ℓ.boxRemainder P X 𝔫 R s hG (fieldAverage C.toScales hr n ℓ.ord_le U)
  /-- `|I| ≤ c` on `D`. -/
  norm_le : ∀ q ∈ D, ‖I q.U‖ ≤ c
  /-- `|Im I| ≤ π/3` on `D`. -/
  abs_im_le : ∀ q ∈ D, |(I q.U).im| ≤ Real.pi / 3

namespace IsBoxRemainderExtension

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput}
  {D D' : Set (PairOn N ((C.pi n ℓ.ord_le).unionSites X))} {c c' : ℝ}
  {I : (bondsIn ((C.pi n ℓ.ord_le).unionSites X) → Matrix.GeneralLinearGroup (Fin N) ℂ) → ℂ}
  (h : ℓ.IsBoxRemainderExtension P X 𝔫 R s hr hG D c I)
include h

/-- An extension to a set of pairs is one to every smaller set, with every larger bound. -/
theorem mono (hD : D' ⊆ D) (hc : c ≤ c') :
    ℓ.IsBoxRemainderExtension P X 𝔫 R s hr hG D' c' I where
  holomorphicOn := h.holomorphicOn.mono hD
  eq_boxRemainder q hq := h.eq_boxRemainder q (hD hq)
  norm_le q hq := (h.norm_le q (hD hq)).trans hc
  abs_im_le q hq := h.abs_im_le q (hD hq)

/-- **The bound of `I^r_X` at the averages of a gauge field `U` with `(U, 𝐉) ∈ D`** (Core,
`prop:box-denominator`).  No test of the field enters. -/
theorem abs_boxRemainder_le {U : GField G C.size} {J : bondsIn ((C.pi n ℓ.ord_le).unionSites X) →
    Matrix (Fin N) (Fin N) ℂ} (hU : ⟨fun b ↦ (U b.1.1 b.1.2 :), J⟩ ∈ D) :
    |ℓ.boxRemainder P X 𝔫 R s hG (fieldAverage C.toScales hr n ℓ.ord_le U)| ≤ c := by
  have := h.norm_le _ hU
  rwa [h.eq_boxRemainder _ hU U fun _ ↦ rfl, Complex.norm_real, Real.norm_eq_abs] at this

end IsBoxRemainderExtension

end Label

variable [NeZero N]

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
  (eMc : ℕ)

/-- **A property `Φ` holds in the regime of `prop:box-denominator`, without a field `V_n`** (Core):
for every `M ≥ Mmin`, every `M₀ > 0` and all constants `a` of an admissible system with `p₀ > 0`, or
with `p₀ = 0` and `M₀ A₀ ≥ ρmin M`, there is `γ₀ > 0` such that `Φ` holds for every admissible
system with the block size `M` and reference couplings at most `γ₀`, every small and old `X` and
every isometry `r`.  It is the regime `HoldsInDenominatorRegime` with the same order of the
constants; there `Φ` depends on a field `V_n` whose tests do not vanish. -/
def HoldsInBoxRegime (Mmin : ℕ) (ρmin : ℕ → ℝ)
    (Φ : ∀ (S : ParameterSystem) (_ : StageNumbers S.toCubeSystem G) (n : ℕ)
      (ℓ : Label S.toCubeSystem n) (_ : ROperationParams) (_ : Finset (S.pi n ℓ.ord_le).Idx)
      (_ : SignedPerm (Fin 4)), Prop) : Prop :=
  ∀ M ≥ Mmin, ∀ M₀ > (0 : ℝ), ∀ a : AdmissibleConstants,
    0 < a.p₀ ∨ a.p₀ = 0 ∧ ρmin M ≤ M₀ * a.A₀ → ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ)
        (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx),
        S.M = M → P.M₀ = M₀ → Label.DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n →
        ℓ.IsSmallOld P.toOperationParams X → ∀ R : SignedPerm (Fin 4), Φ S 𝔫 n ℓ P X R

variable {K hr hG eMc} in
/-- The regime is smaller for larger thresholds, and `Φ` may be replaced by a consequence. -/
theorem HoldsInBoxRegime.mono {Mmin Mmin' : ℕ} {ρmin ρmin' : ℕ → ℝ}
    {Φ Ψ : ∀ (S : ParameterSystem) (_ : StageNumbers S.toCubeSystem G) (n : ℕ)
      (ℓ : Label S.toCubeSystem n) (_ : ROperationParams) (_ : Finset (S.pi n ℓ.ord_le).Idx)
      (_ : SignedPerm (Fin 4)), Prop}
    (h : K.HoldsInBoxRegime hr hG eMc Mmin ρmin Φ) (hM : Mmin ≤ Mmin') (hρ : ρmin ≤ ρmin')
    (hΦ : ∀ S 𝔫 n ℓ P X R, Φ S 𝔫 n ℓ P X R → Ψ S 𝔫 n ℓ P X R) :
    K.HoldsInBoxRegime hr hG eMc Mmin' ρmin' Ψ := fun M hM' M₀ hM₀ a ha ↦
  let ⟨γ₀, hγ₀, H⟩ := h M (hM.trans hM') M₀ hM₀ a
    (ha.imp_right fun h ↦ ⟨h.1, (hρ M).trans h.2⟩)
  ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P X hSM hP hn hX R ↦ hΦ _ _ _ _ _ _ _ (H S ĝ 𝔫 n ℓ P X hSM hP hn hX R)⟩

/-- **The numbers of the last clause of `prop:box-denominator`** (Core) at the numbers `K` of
`thm:minimiser`, the block size `M_c = L^{eMc}` and the number `c₉` of `prop:free-data`: a bound
`Cd` (the Core's `C₁₄`), and `Mmin`, `ρmin`, such that in the regime of the proposition `I^r_X` has
a holomorphic extension to `𝔘^c_n(X; α_{0,n}, α_{1,n})` with the bound `Cd M⁵` and with
`|Im I| ≤ π/3` (`Label.IsBoxRemainderExtension`).  The numbers `Q` of the spaces of pairs (`β_d`,
`B_r`, …) are arbitrary, and neither `γ₀` nor the extension depends on them: one function of `𝐔`
serves all these spaces.

The third radius of the space is `α_{0,n}`, by the convention of `def:pair-space`: "We write
`𝔘^c_j(X; α₀, α₁) := 𝔘^c_j(X; α₀, α₁, α₀)`". -/
structure IsBoxExtensionConstants (c₉ Cd : ℝ) (Mmin : ℕ) (ρmin : ℕ → ℝ) : Prop where
  /-- `I^r_X` has a holomorphic extension with the bound `Cd M⁵` in the regime. -/
  property : K.HoldsInBoxRegime hr hG eMc Mmin ρmin fun S 𝔫 n ℓ P X R ↦
    ∃ I, ∀ Q : PairSpaceParams N S.toCubeSystem G,
      ℓ.IsBoxRemainderExtension P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hr hG
        (pairSpace Q n ((S.pi n ℓ.ord_le).unionSites X) (S.α₀ n) (S.α₁ n) (S.α₀ n))
        (Cd * (S.M : ℝ) ^ 5) I

variable {K hr hG eMc} {c₉ Cd Cd' : ℝ} {Mmin Mmin' : ℕ} {ρmin ρmin' : ℕ → ℝ}

/-- The numbers of the extension may be enlarged. -/
theorem IsBoxExtensionConstants.mono (h : K.IsBoxExtensionConstants hr hG eMc c₉ Cd Mmin ρmin)
    (hC : Cd ≤ Cd') (hM : Mmin ≤ Mmin') (hρ : ρmin ≤ ρmin') :
    K.IsBoxExtensionConstants hr hG eMc c₉ Cd' Mmin' ρmin' :=
  ⟨h.property.mono hM hρ fun _ _ _ _ _ _ _ H ↦ H.imp fun _ hI Q ↦
    (hI Q).mono subset_rfl (by gcongr)⟩

/-- The numbers of the bound of `I^r_X` may be enlarged. -/
theorem IsBoxDenominatorConstants.mono (h : K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin)
    (hC : Cd ≤ Cd') (hM : Mmin ≤ Mmin') (hρ : ρmin ≤ ρmin') :
    K.IsBoxDenominatorConstants hr hG eMc c₉ Cd' Mmin' ρmin' where
  property M hM' M₀ hM₀ a ha :=
    let ⟨γ₀, hγ₀, H⟩ := h.property M (hM.trans hM') M₀ hM₀ a
      (ha.imp_right fun h ↦ ⟨h.1, (hρ M).trans h.2⟩)
    ⟨γ₀, hγ₀, fun S ĝ 𝔫 n ℓ P X V hSM hP hV R ↦
      have H := H S ĝ 𝔫 n ℓ P X V hSM hP hV R
      ⟨H.boxNormaliser_ne_zero, H.abs_boxRemainder_le.trans (by gcongr)⟩⟩

end MinimiserConstants

end CoreLean.WilsonLoop
