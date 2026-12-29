module

public import CoreLean.P3V2b
public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.WilsonLoop.Core.WalkTermFamilyProduct

/-!
# The walk families of a step at every radius, and the compression of the resolvent terms

Upstream states the walk families of the unit lattice at coordinate settings of a radius
`rM ≤ rMax` and does not state that the terms of the resolvent family are compressed by `1_S`.
This file has what turns such families into those of `StepWalks.lean`.

## Main statements

* `IsStepCoord.gammaS_eq`: `Γ_S(𝐔, 𝐉)` is the same at all coordinate settings of the step, of all
  radii.  Hence a family at the settings of one radius is one at the settings of every radius:
  `IsUnitFormWalks.changeRadius`, `IsSecondEntryWalks.changeRadius`,
  `IsShiftedResolventWalksOn.changeRadius`, `IsInvSqrtWalks.changeRadius`,
  `IsLogWalks.changeRadius`.
* `isCompressedBy_uipKR`, `WalkTermFamily.IsCompressedBy.resolvent`: the terms of upstream's
  families of `(x + Γ_S(𝐔, 0))^{-1}` and of `(x + Γ_S(𝐔, 𝐉))^{-1}` are compressed by `1_S`.
* `exists_le_uiwGr`: the end `γ_r` of the interval of the resolvents exceeds every given number, if
  the constant `C_U` is taken large.

## References

* Core, `def:unit-form`, `lem:unit-average-bond`, `lem:unit-form-walks`,
  `eq:unit-inverse-constants`, `lem:unit-inverse-walks`(iv), `lem:unit-second-entry`,
  `thm:unit-lattice`(v).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkFamilies WalkLocal
  RetainedUnit MultiscaleAverages

variable {N : ℕ}

/-! ### The compression of the terms of the resolvents -/

section Compression

variable {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {RW : ℕ}

/-- **The terms of the family of `(x + Γ_S(𝐔, 0))^{-1}` are compressed by `1_S`** (Core,
`lem:unit-inverse-walks`(iv); upstream's `uipKR`): each of them is restricted to `S` on both
sides. -/
theorem isCompressedBy_uipKR [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT T.L T.mT))} [Fact (T.IsWide ΩD)] {hD : GridDirichlet T hM hR ΩD} {I : Type}
    {ω : I → RWalk hD RW}
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N))
    (K : I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond T → Matrix (Fin N) (Fin N) ℂ)) (KΓ : ℕ) (Sbs : Set (LBond T)) (x : ℝ) (b : _ → ℝ) :
    (⟨_, uipW hD ω KΓ, b, uipKR hG hD 𝔔 K ω KΓ Sbs x⟩ : DataFamily hD RW N).IsCompressedBy
      (restrBonds Sbs) (restrBonds Sbs) := fun j Φ ↦ by
  dsimp only [uipKR]
  constructor
  · rw [← ContinuousLinearMap.comp_assoc, restr_idem]
  · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]

variable {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD}

/-- **The terms of the family of a perturbed inverse are compressed** (Core,
`lem:unit-second-entry`(iii)): if the terms `K` of a perturbation and the terms `K₀` of an inverse
are compressed by `R`, so are the terms `K₀` and the products of `K₀` with the chains of the
products `-K K₀` (upstream's family of `(x + Γ_S(𝐔, 𝐉))^{-1}` in `WalkFamilies.USEBody`). -/
theorem WalkTermFamily.IsCompressedBy.resolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F F₀ : WalkTermFamily hD RW N E E} {R : E →L[ℂ] E}
    (h : F.IsCompressedBy R R) (h₀ : F₀.IsCompressedBy R R) (b : _ → ℝ) :
    (⟨_, Sum.elim F₀.walk (prodW F₀.walk (serW (prodW F.walk F₀.walk))), b,
      Sum.elim F₀.term (prodK (ω := F₀.walk) (ω' := serW (prodW F.walk F₀.walk)) F₀.term
        (serK (ω := prodW F.walk F₀.walk)
          (prodK (ω := F.walk) (ω' := F₀.walk) (fun ι Φ ↦ -F.term ι Φ) F₀.term)))⟩ :
      WalkTermFamily hD RW N E E).IsCompressedBy R R := by
  have hneg : (⟨_, F.walk, F.bound, fun ι Φ ↦ -F.term ι Φ⟩ :
      WalkTermFamily hD RW N E E).IsCompressedBy R R := fun ι Φ ↦
    ⟨by rw [ContinuousLinearMap.comp_neg, (h ι Φ).1],
      by rw [ContinuousLinearMap.neg_comp, (h ι Φ).2]⟩
  exact h₀.union (h₀.comp (c := 1) ((hneg.comp (c := 1) h₀).chains (c := 1)))

end Compression

/-! ### The end of the interval of the resolvents -/

/-- **The end `γ_r` of the interval of the resolvents is as large as wanted** (Core,
`eq:unit-inverse-constants`; upstream's `uiwGr`), if the constant `C_U` of the family of
`Γ_S(𝐔, 0)` is replaced by a larger one, as it can be. -/
theorem exists_le_uiwGr (N : ℕ) [NeZero N] (R₀ : SeqDom) (CU γr : ℝ) {δU : ℝ} (hδ : 0 < δU) :
    ∃ C, CU ≤ C ∧ γr ≤ uiwGr N R₀ C δU := by
  have ha : 0 < 4 * √N * countND (200 * R₀.L) * R₀.toContSeq.c1 (1 / 2) (2 * δU) := by
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hc := c1_pos R₀ (α := 1 / 2) (δ := 2 * δU) (by norm_num) (by positivity)
    unfold countND
    positivity
  refine ⟨max CU ((γr - 1) / (4 * √N * countND (200 * R₀.L) *
    R₀.toContSeq.c1 (1 / 2) (2 * δU))), le_max_left _ _, le_max_of_le_left ?_⟩
  have h := (div_le_iff₀ ha).1 (le_max_right CU ((γr - 1) / (4 * √N * countND (200 * R₀.L) *
    R₀.toContSeq.c1 (1 / 2) (2 * δU))))
  linarith

/-! ### The change of the radius of the coordinate settings -/

section Radius

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {r r' : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **`Γ_S(𝐔, 𝐉)` does not depend on the coordinate setting of the step** (Core, `def:unit-form`):
its formula uses the reference configuration and the two sets of bonds of the setting, which are
those of the step.  The witnesses and the radius of `lem:unit-average-bond` only enter the
conditions on the setting. -/
theorem IsStepCoord.gammaS_eq {U : Config N (nn (hS S) S.mT S.k 0)}
    {σ : CoordSetting G (r0 (hS S) r) (hS S) S.mT S.k n}
    {τ : CoordSetting G (r0 (hS S) r') (hS S) S.mT S.k n}
    (hσ : IsStepCoord S n r U σ) (hτ : IsStepCoord S n r' U τ)
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    GammaS hG S n ΩD U J σ Sb = GammaS hG S n ΩD U J τ Sb := by
  have hc : σ.cset = τ.cset := Finset.coe_injective (hσ.cset_eq.trans hτ.cset_eq.symm)
  have hb : σ.bset = τ.bset := Finset.coe_injective (hσ.bset_eq.trans hτ.bset_eq.symm)
  have hv := hσ.vref_eq.trans hτ.vref_eq.symm
  cases σ
  cases τ
  cases hc
  cases hb
  cases hv
  rfl

variable {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {RW : ℕ}
  {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {aw B δ : ℝ}

/-- **A family of `lem:unit-form-walks`(i) at the settings of one radius is one at the settings of
every radius**, if the pairs of its expansions have a setting of the first radius
(`exists_isStepCoord`). -/
theorem IsUnitFormWalks.changeRadius {RX : ℕ} {F : DataFamily hD RW N}
    (h : IsUnitFormWalks hG Sb RX 𝔔 aw r B δ F)
    (hσ : ∀ U, IsWalkQuad G hD RW 𝔔 aw ⟨U, 0, 0, 0⟩ →
      ∃ σ : CoordSetting G (r0 (hS S) r) (hS S) S.mT S.k n, IsStepCoord S n r U σ) (r' : ℝ) :
    IsUnitFormWalks hG Sb RX 𝔔 aw r' B δ F where
  __ := h
  isExpansion U hU τ hτ := by
    obtain ⟨σ, hσ⟩ := hσ U hU
    rw [hτ.gammaS_eq hG hσ 0]
    exact h.isExpansion U hU σ hσ

/-- **A family of `lem:unit-second-entry`(ii) at the settings of one radius is one at the settings
of every radius**, if the quadruples of its expansions have a setting of the first radius
(`exists_isStepCoord`). -/
theorem IsSecondEntryWalks.changeRadius {F : DataFamily hD RW N}
    (h : IsSecondEntryWalks hG Sb 𝔔 aw r B δ F)
    (hσ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
      ∃ σ : CoordSetting G (r0 (hS S) r) (hS S) S.mT S.k n, IsStepCoord S n r Φ.U σ) (r' : ℝ) :
    IsSecondEntryWalks hG Sb 𝔔 aw r' B δ F where
  __ := h
  isExpansion Φ hΦ τ hτ := by
    obtain ⟨σ, hσ⟩ := hσ Φ hΦ
    rw [hτ.gammaS_eq hG hσ Φ.J, hτ.gammaS_eq hG hσ 0]
    exact h.isExpansion Φ hΦ σ hσ

/-- **A family of the shifted resolvents at the settings of one radius is one at the settings of
every radius** (Core, `lem:unit-second-entry`(iii), `thm:unit-lattice`(v)), if the quadruples of
its expansions have a setting of the first radius (`exists_isStepCoord`). -/
theorem IsShiftedResolventWalksOn.changeRadius {s : Set ℝ} {c : ℝ → ℂ} {B : ℝ → ℝ}
    {F : DataParamFamily hD RW N} (h : IsShiftedResolventWalksOn hG Sb 𝔔 aw r s c B δ F)
    (hσ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
      ∃ σ : CoordSetting G (r0 (hS S) r) (hS S) S.mT S.k n, IsStepCoord S n r Φ.U σ) (r' : ℝ) :
    IsShiftedResolventWalksOn hG Sb 𝔔 aw r' s c B δ F where
  __ := h
  isExpansion x hx Φ hΦ τ hτ := by
    obtain ⟨σ, hσ⟩ := hσ Φ hΦ
    rw [hτ.gammaS_eq hG hσ Φ.J]
    exact h.isExpansion x hx Φ hΦ σ hσ

/-- **A family of `lem:square-root-walks` at the settings of one radius is one at the settings of
every radius**, if the quadruples of its expansions have a setting of the first radius. -/
theorem IsInvSqrtWalks.changeRadius {F : DataFamily hD RW N}
    (h : IsInvSqrtWalks hG Sb 𝔔 aw r B δ F)
    (hσ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
      ∃ σ : CoordSetting G (r0 (hS S) r) (hS S) S.mT S.k n, IsStepCoord S n r Φ.U σ) (r' : ℝ) :
    IsInvSqrtWalks hG Sb 𝔔 aw r' B δ F where
  __ := h
  isExpansion Φ hΦ τ hτ := by
    obtain ⟨σ, hσ⟩ := hσ Φ hΦ
    rw [hτ.gammaS_eq hG hσ Φ.J]
    exact h.isExpansion Φ hΦ σ hσ

/-- **A family of `lem:logarithm-walks` at the settings of one radius is one at the settings of
every radius**, if the quadruples of its expansions have a setting of the first radius. -/
theorem IsLogWalks.changeRadius {γr : ℝ} {F : DataFamily hD RW N}
    (h : IsLogWalks hG Sb 𝔔 aw r γr B δ F)
    (hσ : ∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
      ∃ σ : CoordSetting G (r0 (hS S) r) (hS S) S.mT S.k n, IsStepCoord S n r Φ.U σ) (r' : ℝ) :
    IsLogWalks hG Sb 𝔔 aw r' γr B δ F where
  __ := h
  isExpansion Φ hΦ τ hτ := by
    obtain ⟨σ, hσ⟩ := hσ Φ hΦ
    rw [hτ.gammaS_eq hG hσ Φ.J]
    exact h.isExpansion Φ hΦ σ hσ

end Radius

end CoreLean.WilsonLoop
