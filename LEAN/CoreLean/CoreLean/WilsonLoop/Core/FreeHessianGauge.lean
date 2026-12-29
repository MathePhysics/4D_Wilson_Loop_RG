module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.WilsonLoop.Core.FreeHessianBase

/-!
# The base of the free Hessian in any gauge

Core `lem:free-hessian` assumes that `V^e` equals one on the tree of `lem:axial-poincare` for the
box of the points of `T^{(n)}` in `Z`, "after a gauge transformation, under which every statement is
covariant" (`prop:free-data`, `prop:box-denominator`, by `lem:problem-covariance`).

## Main statements

* `IsFreeHessianBase.gauge`: a gauge transformation of the configuration changes the pure gauge and
  the perturbation of the base, and keeps the bound.
* `CubeSystem.IsFreeDataRegion.exists_smul_eq_one_on_axialTree` puts a field into the tree gauge
  of `Z`.
* `CubeSystem.IsFreeDataRegion.exists_isFreeHessianBase_of_smul` gives the base at any field with
  small plaquettes in `Z` from that at a gauge transform of it.

## Implementation notes

The base refers to some pure gauge, which is arbitrary. So the covariance of the bracket is not
needed: the variation `δ` is not transformed, and its gauge condition may refer to another tree than
that of `Z`, as in `prop:box-denominator`.

## References

Core, `lem:free-hessian`, `prop:free-data`, `prop:box-denominator` (the exponent),
`lem:problem-covariance`, `lem:covariance`(ii), `lem:axial-poincare`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex WalkLocal RetainedVariational RelativeAverage
  BlockFormDirichlet PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

/-- **The base in another gauge** (Core `lem:free-hessian`, `lem:covariance`(ii)): if
`U^e = e^{i a₀ A} 1^w` on the support, then `(U^e)^v = e^{i a₀ Ad_v A} 1^{v w}`, with the same bound
of the perturbation. -/
theorem IsFreeHessianBase.gauge {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    {Ue : SupportedConfig S W N} {α : ℝ}
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Form1 N (SequenceAverages.N0 S)} (h : IsFreeHessianBase G S W Ue α w A)
    {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ x, v x ∈ G.carrier)
    (hv₁ : ∀ x ∉ W, v x = 1) :
    IsFreeHessianBase G S W (gaugeSupportedConfig S W v Ue) α (v * w) (AdF1 v A) where
  gauge_mem x := G.carrier.mul_mem (hv x) (h.gauge_mem x)
  gauge_one x hx := by rw [Pi.mul_apply, hv₁ x hx, h.gauge_one x hx, mul_one]
  real i x := G.Ad_mem_lie (hv x) (h.real i x)
  supported i x hx := by simp [AdF1, h.supported i x hx, Ad]
  norm_le := by
    have hg : oneC.gauge (v * w) = (oneC.gauge w).gauge v := (Config.gauge_gauge _ w v).symm
    rw [hg, landauFieldNorm_gauge _ _ hv]
    exact h.norm_le
  eq_move := by
    have hg : oneC.gauge (v * w) = (oneC.gauge w).gauge v := (Config.gauge_gauge _ w v).symm
    have hA : aC S • AdF1 v A = AdF v (aC S • A) := by
      funext i x
      simp only [AdF, AdF1, Pi.smul_apply, Ad_smul]
    rw [hg, hA, RelativeAverage.moveC_gauge, RetainedSmallField.restrictSupport_gauge, ← h.eq_move]

/-- A gauge transformation of a supported configuration only matters on the support. -/
theorem gaugeSupportedConfig_mulIndicator {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (U : SupportedConfig S W N) :
    gaugeSupportedConfig S W (W.mulIndicator u) U = gaugeSupportedConfig S W u U := by
  funext b
  rw [gaugeSupportedConfig_apply, gaugeSupportedConfig_apply, Set.mulIndicator_of_mem b.property.1,
    Set.mulIndicator_of_mem b.property.2]

/-- **The tree gauge of the outer box** (Core `prop:free-data`, "The gauge";
`prop:box-denominator`, the exponent): every field has a gauge transform which equals one on the
tree of `lem:axial-poincare` for the points of `T^{(n)}` in `Z`. -/
theorem CubeSystem.IsFreeDataRegion.exists_smul_eq_one_on_axialTree {C : CubeSystem} {n : ℕ}
    {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} (h : C.IsFreeDataRegion n hn Z Λ)
    (V : GField G (C.cellNum n)) :
    ∃ u : GaugeTransform G.carrier (C.cellNum n),
      ∀ b ∈ axialTree ((C.cells n hn).pointsIn Z), (u • V) b.1 b.2 = 1 := by
  obtain ⟨x, v, hv, -, he⟩ := h.exists_pointsIn_support_eq_box_le
  refine ⟨(axialRootedForest (x₀ := x) hv).transform V, fun b hb ↦ ?_⟩
  exact (axialRootedForest (x₀ := x) hv).smul_transform_apply_eq_one V
    (mem_coe.mpr (mem_union_left _ (he ▸ hb)))

variable [CompactSpace G.carrier]

/-- **`U_{n,Z}(V)` from `U_{n,Z}(V^u)`** (Core `lem:problem-covariance` with the uniqueness in
`thm:minimiser`): the two are gauge transforms of each other on the support, by a transformation
which is one off it. -/
theorem CubeTestParams.exists_freeSupported_eq_gauge {C : CubeSystem} {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)}
    {V : GField G (C.cellNum n)} {B₃ : ℝ}
    (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha : 0 ≤ P.a₁v)
    (u : GaugeTransform G.carrier (C.cellNum n)) (hd : P.IsFreeDefined 𝔱 n hn Z V)
    (hd' : P.IsFreeDefined 𝔱 n hn Z (u • V)) :
    ∃ v : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ x, v x ∈ G.carrier) ∧
      (∀ x ∉ Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size)), v x = 1) ∧
      P.freeSupported 𝔱 n hn Z V =
        gaugeSupportedConfig _ _ v (P.freeSupported 𝔱 n hn Z (u • V)) := by
  classical
  obtain ⟨w, hw⟩ := exists_freeMinimiser_smul_eq H ha u hd hd'
  let g (x : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom)) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ := w (x.cast (P.freeSeq n hn Z).size_eq_N0.symm)
  refine ⟨(Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size))).mulIndicator g⁻¹,
    fun x ↦ ?_, fun x hx ↦ Set.mulIndicator_of_notMem hx _, ?_⟩
  · rw [Set.mulIndicator_apply]
    split_ifs
    exacts [G.carrier.inv_mem (w _).2, G.carrier.one_mem]
  · have hg : P.freeSupported 𝔱 n hn Z (u • V) =
        gaugeSupportedConfig _ _ g (P.freeSupported 𝔱 n hn Z V) := by
      rw [freeSupported, hw]
      exact SupportField.toSupported_gauge _ _ _ w
    rw [gaugeSupportedConfig_mulIndicator, hg, gaugeSupportedConfig_inv_gaugeSupportedConfig]

/-- **The base of Core `lem:free-hessian` in any gauge**: a base at some gauge transform of `V`
gives one at `V`, with the same bound. With `exists_smul_eq_one_on_axialTree` it suffices to
construct the base at the fields which equal one on the tree of `Z`, as
`MinimiserConstants.IsMinimalOrbit.exists_free_hessian_base` does. -/
theorem CubeSystem.IsFreeDataRegion.exists_isFreeHessianBase_of_smul [NeZero N] {C : CubeSystem}
    {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
    {Z Λ : Finset (Site C.size)} {V : GField G (C.cellNum n)} {ε B₃ α : ℝ}
    (h : C.IsFreeDataRegion n hn Z Λ)
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (hV : C.PlaqSmallOn n hn Z ε V) (hε : ε ≤ P.a₁v) (u : GaugeTransform G.carrier (C.cellNum n))
    {w : Site (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Form1 N (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom)}
    (hb : IsFreeHessianBase G _ _ (P.freeSupported 𝔱 n hn Z (u • V)) α w A) :
    ∃ w' A', IsFreeHessianBase G _ _ (P.freeSupported 𝔱 n hn Z V) α w' A' := by
  obtain ⟨v, hv, hv₁, heq⟩ := CubeTestParams.exists_freeSupported_eq_gauge (𝔱 := 𝔱)
    H.minimalOrbit H.a₁v_nonneg u
    (h.isFreeDefined_of_plaqSmallOn H.toMinimiserUniquenessHyp hV hε)
    (h.isFreeDefined_of_plaqSmallOn H.toMinimiserUniquenessHyp
      ((Scales.plaqSmallOn_smul_iff u).2 hV) hε)
  rw [heq]
  exact ⟨_, _, hb.gauge hv hv₁⟩

end CoreLean.WilsonLoop
