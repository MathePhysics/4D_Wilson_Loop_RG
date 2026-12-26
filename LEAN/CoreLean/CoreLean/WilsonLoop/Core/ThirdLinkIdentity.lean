module

public import CoreLean.WilsonLoop.Core.ExpansionOfMinimiser
public import CoreLean.WilsonLoop.Core.ThirdLinkBase

/-!
# The identity of the third link — `lem:third-link-identity`

Core, `lem:third-link-identity` (`Continuum Limit Drafts/BALABAN_CORE.tex`), the first statement,
`eq:third-link-identity`: the background `U^{(0)}_n` of the term before the operation is
`(e^{ia₀𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})}U_{1,2})^w`, with the expansion field of the sequence of the
label at the base `U_{1,2}`, which is not critical for this sequence.

## Main statements

* `Label.RChoice.ChainHyp.exists_background_eq_gauge`: `eq:third-link-identity`, on the support `W⁺`
  of the label.  It is `HasCriticalExpansion.exists_gauge_eq_of_isMinimal` at the base `U_{1,2}`.

## Implementation notes

* **What the lemma has from its context** is a hypothesis: the order `n ≥ 1`, `thm:minimiser` for
  the sequence of the label and the cut sequence (`HU`, `HUc`), and `lem:critical-expansion` at the
  numbers of the setting (`hE`), which `exists_hasCriticalExpansion` proves, with the bound `hK` on
  its number `c'₄`.
* **The support of the operators** is a support of the sequence of the label whose set is `W`
  (`Label.exists_support_toDomainSeq_eq_support` has one).
* That `w` is the transformation of the gauged move, so that
  `U^{(0)}_n = 𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2})`, is
  `Label.RChoice.ChainHyp.background_eq_gauge_gaugedMove` (`Core/ThirdLinkGauged.lean`).
* The vanishing of `𝔟^{(0)}_{1,2}` away from the boxes is
  `Label.RChoice.ChainHyp.principalConstraintField_label_eq_zero` (`Core/ThirdLinkBase.lean`).

## References

* Core, `lem:third-link-identity`, `lem:critical-expansion`, `lem:axial-representative`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {G : GaugeGroup N}
  [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ B₃' : ℝ}

/-- The sequence of a label is one for the numbers `M₁`, `R₂` of the setting of the chain. -/
theorem fitsBlock_toDomainSeq_of_isOfMinimiser (h : 𝔟.IsOfMinimiser K') (ℓ : Label C n) :
    ℓ.toDomainSeq.FitsBlock C.L K'.eM₁ K'.R₂ := by
  have h₁ : K'.R₂ * C.L ^ K'.eM₁ ≤ C.L ^ C.eM :=
    h.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)
  refine ⟨rfl, h.eM₁_le_eM, h₁.trans (Nat.le_mul_of_pos_left _ (by norm_num)), ?_⟩
  refine lt_of_lt_of_le ?_ (h₁.trans (Nat.pow_le_pow_right C.L_pos C.eM_le_mT))
  have h₂ := K'.twentyOne_mul_le_R₂
  have h₃ := C.L_pos
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos C.L_pos _)

/-- **`lem:third-link-identity`**, `eq:third-link-identity` (Core): the background `U^{(0)}_n` of
the term is `(e^{ia₀𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})}U_{1,2})^w` on its support, for a gauge
transformation `w`. -/
theorem RChoice.ChainHyp.exists_background_eq_gauge
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L)
    {PN : PropagatorNumbers C.L K'.R₂} (hE : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K)
    {heM₁ : K'.eM₁ ≤ C.mT + C.k} (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂)
    (hW : W.sites = ℓ.support)
    (HU : ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃') :
    ∃ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) ∧
      ∀ b (hb : b ∈ bondsIn ℓ.supportPlus),
        (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
          ((AverageHolo.moveC (hρ.chainCutField 𝔟 hL V W₀).toConfig
            (aC ℓ.toDomainSeq.toSeqDom • ℓ.toDomainSeq.expansionForm 𝔟.hG ℓ.support
              (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)) (hρ.chainCutField 𝔟 hL V W₀)
              (2 * α₁) K.a₅
              ((hρ.labelDataOn 𝔟 hL V W₀ V₀).toLayer ℓ.toDomainSeq))).gauge w) b.1 b.2 := by
  have hV := H₀.isRegularData.mono H.ε₁_le_a₁v
  have hcut := AreSmallOld.restrict_chainCutField (h𝒳 := hρ) (𝔟 := 𝔟) (hL := hL) (V := V) (W₀ := W₀)
  have hmin : IsMinimal 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG 𝔟.a₀v V₀
      (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀) := by
    rw [background_of_ord_ne_zero _ _ hn]
    exact HU.isMinimal_measurableAxialMinimiser _ hV
  obtain ⟨v, u, -, -, hu, -, hUu⟩ := hE.exists_gauge_eq_of_isMinimal hK
    (ℓ.fitsBlock_toDomainSeq_of_isOfMinimiser H.isOfMinimiser) W (hW ▸ ℓ.support_subset_supportPlus)
    (ℓ.retainedBaseNeighbourhood_supportPlus le_rfl ℓ.toDomainSeq (fun _ ↦ Subset.rfl) PN
      (H.isOfMinimiser.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM))
      hW.subset)
    HU hα₀ hα₁ (H.isOfMinimiser.M₁_eq ▸ H.isSmall)
    (hcut.symm ▸ H.chainCutMember_mem_label) hV hmin
    H₀.background_mem
    (fun b hb h₀ h₁ ↦ H₀.apply_eq_chainCutField hn HUc H hmin.1.2 hb h₀ h₁) H₀.norm_sub_one_le
  rw [hW] at hUu
  refine ⟨fun x ↦ (v x : GLN)⁻¹ * u x, fun x ↦ mul_mem (inv_mem (v x).2) (hu x), fun b hb ↦ ?_⟩
  have h : (v b.2 : GLN) * (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) *
      (v (b.2 + unit _ b.1) : GLN)⁻¹ = _ := hUu b hb
  rw [Config.gauge] at h ⊢
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc (v b.2 : GLN)⁻¹, mul_assoc (v b.2 : GLN)⁻¹,
    AreSmallOld.labelDataOn, ← h]
  group

end Label

end WilsonLoop

end CoreLean
