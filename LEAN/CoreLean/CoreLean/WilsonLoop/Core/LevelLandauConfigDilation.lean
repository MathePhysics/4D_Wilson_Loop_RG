module

public import CoreLean.WilsonLoop.Core.LandauCriticalFieldDilation
public import CoreLean.WilsonLoop.Core.LevelLandauConfig
public import CoreLean.WilsonLoop.Core.TorusSequenceDilation

/-!
# The configuration in the Landau gauge in the two readings of the torus

The configuration `U^L_{j+1}(B)` in the Landau gauge of the level `j + 1` on the torus `𝕋_m` of the
chain for the step `n + 1` (`ZeroCouplingSetting.levelLandauConfig`) and the configuration of the
last level on the torus `𝕋_{m+n-j}` of the chain for the step `j + 1`
(`ZeroCouplingSetting.chainLandauConfig`) are the same field near `0`, transported along the
equality of the sizes of the two readings (`Scales.isDilation_torusChain`).  This is the analogue,
in the Landau gauge, of `ZeroCouplingSetting.levelMinimiser_eq_cast` for the moved minimiser in
the axial gauge: the change of units of [WL] `lem:infinite-volume`, which Supplement
`S-prop:one-loop-window`, Step 2, uses to compare the symbols of a level with the coset sums of the
window of the chain of that level.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.lbondSite_lbondEquiv`: the site of a dilated bond of the layers
  is the transported site.
* `CoreLean.WilsonLoop.DomainSeq.layerRows_comp_bondCastEquiv`: on two readings of the same
  lattices, the rows of the transported field are the rows of the field moved along the dilation
  of the bonds of the layers.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_levelLandauConfig_eq_cast`: in the regime,
  `U^L_{j+1}(B)` on `𝕋_m` of the step `n + 1` is the transport of `U(B)` on `𝕋_{m+n-j}` of the
  step `j + 1`, for the real fields `B` of `T^{(j+1)}` near `0`.

## Implementation notes

The configuration `U(B) = e^{ia₀𝓗(𝔟_B)}` is read from the chosen trivial Landau family of each
torus sequence; the two sequences are dilations of each other by `λ = L^{n-j}`
(`DomainSeq.isDilation_torus_toSeqDom_torusChain`), the rows of `B` are moved along the dilation
of the bonds (`DomainSeq.layerRows_comp_bondCastEquiv`), and the chosen family is covariant:
`𝓗' = λ⁻¹𝓗` with `a₀' = λa₀`, so that the configuration is the same field
(`RetainedVariational.exists_trivialLandauField_dilation`).

## References

* Core `thm:background-field`(ii), (iii), `eq:moved-minimiser`.
* [WL], the proof of `lem:infinite-volume` (the change of units); Supplement
  `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-- A transported site is heterogeneously equal to the site.  With it, two chains of transports
of a site to the same lattice are equal (`eq_of_heq`) without rewriting inside dependent
types. -/
theorem _root_.CoreLean.Site.cast_heq {n n' : ℕ} (h : n = n') (x : Site n) :
    HEq (x.cast h) x := by
  subst h
  rfl

namespace DomainSeq

variable {S S' : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT} {R R' : ℕ} [NeZero R]
  [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}

/-- The first end of a dilated bond of the layers, as a site of its lattice, is the transported
site: on two readings of the same lattices, `λy` read in the units of `S'` is `y` read in those
of `S` ([WL], the proof of `lem:infinite-volume`, the change of units; Core `def:weights`(i),
the bonds of the layers). -/
theorem lbondSite_lbondEquiv (hS : S.IsDilation S') (hD : D.toSeqDom.IsDilation D'.toSeqDom)
    (c : LBond D.toSeqDom) :
    D'.lbondSite (hD.lbondEquiv c) = (D.lbondSite c).cast (hS.cellNum_eq c.scale) := by
  unfold lbondSite
  exact eq_of_heq (((Site.cast_heq _ _).trans ((heq_of_eq (hD.crd_lbondEquiv c)).trans
    (Site.cast_heq _ _))).trans ((Site.cast_heq _ _).trans (Site.cast_heq _ _)).symm)

/-- **The rows of a transported field are the rows of the field moved along the dilation of the
bonds of the layers**: on two readings `S`, `S'` of the same lattices and two sequences of domains
whose upstream sequences are dilations of each other, the rows (`layerRows`) of the field
`B ∘ cast⁻¹` of `T'^{(j)}` are those of the field `B` of `T^{(j)}`, read at `λ⁻¹c`.  The rows
are not rescaled. -/
theorem layerRows_comp_bondCastEquiv (hS : S.IsDilation S')
    (hD : D.toSeqDom.IsDilation D'.toSeqDom) {G : GaugeGroup N} (hG : G.LieInput) (j : ℕ)
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D'.layerRows hG j (B ∘ Site.bondCastEquiv (hS.cellNum_eq j).symm) =
      D.layerRows hG j B ∘ hD.lbondEquiv.symm := by
  funext c'
  obtain ⟨c, rfl⟩ := hD.lbondEquiv.surjective c'
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hc : c.scale = j
  · subst hc
    rw [layerRows_apply_of_scale_eq (j := c.scale) (c := hD.lbondEquiv c) _ rfl,
      layerRows_apply_of_scale_eq _ rfl, Function.comp_apply, Site.bondCastEquiv_apply,
      lbondSite_lbondEquiv hS]
    exact congrArg (fun x ↦ LieSpace.val (B (c.1.2.2, x))) (eq_of_heq
      (((Site.cast_heq _ _).trans ((Site.cast_heq _ _).trans (Site.cast_heq _ _))).trans
        (Site.cast_heq _ _).symm))
  · rw [layerRows_apply_of_scale_ne _ (c := hD.lbondEquiv c) hc, layerRows_apply_of_scale_ne _ hc]

end DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The configuration in the Landau gauge of the level `j + 1` on `𝕋_m` of the step `n + 1` is
that of the window on `𝕋_{m+n-j}` of the step `j + 1`**, transported along the equality of the
sizes of the two readings (Core `thm:background-field`(ii), `eq:moved-minimiser`; [WL], the proof
of `lem:infinite-volume`, the change of units): in the regime, for the real fields `B` of
`T^{(j+1)}` near `0`, `U^L_{j+1}(B) = U(B)` read on the other chain.  The analogue in the Landau
gauge of `levelMinimiser_eq_cast`.

Near `0` only: the configurations are read from chosen trivial Landau families on two torus
sequences, which agree only on the real rows near `0`.

The proof: the dilation of the two readings is an isometry of the torus sequences
(`DomainSeq.isDilation_torus_toSeqDom_torusChain`) which moves the rows of `B` to those of the
transported field (`DomainSeq.layerRows_comp_bondCastEquiv`); the chosen trivial Landau family is
covariant, `𝓗' = λ⁻¹𝓗` with `λ = L^{n-j}`, which the scales `a₀' = λa₀` absorb in `e^{ia₀𝓗}`
(`RetainedVariational.exists_trivialLandauField_dilation`, from the dilation covariance of the
Landau critical fields, `RetainedVariational.LandauCriticalField.dilate`). -/
theorem eventually_levelLandauConfig_eq_cast [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∀ᶠ B in 𝓝 0, P.levelLandauConfig n m j hj B =
        (P.chainLandauConfig j (m + (n - j))
          (B ∘ Site.bondCastEquiv ((Scales.isDilation_torusChain hj).symm.cellNum_eq (j + 1)))).cast
          (Scales.isDilation_torusChain hj).symm.size_eq := by
  obtain ⟨Mc, hdil⟩ := exists_trivialLandauField_dilation G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, max Mc L, fun P _ h ↦ h⟩]
    with P hMc n m j hj
  set D := P.levelTorus n m j hj
  set D' := P.levelTorus j (m + (n - j)) j le_rfl
  have hD : D.toSeqDom.IsDilation D'.toSeqDom :=
    DomainSeq.isDilation_torus_toSeqDom_torusChain hj P.R le_rfl
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (j + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (j + 1)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually (hdil D.toSeqDom D'.toSeqDom rfl (le_of_max_le_left hMc)
    P.twentySeven_le_R hD)] with B hB
  obtain ⟨-, hU⟩ := hB fun c ↦ DomainSeq.lieRows_mem_lie _ c
  change (trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (j + 1) B)).cast D.size_eq_N0.symm =
    ((trivialLandauConfig D'.toSeqDom G.lieInput_of_compactSpace
      (D'.layerRows G.lieInput_of_compactSpace (j + 1) _)).cast D'.size_eq_N0.symm).cast _
  rw [DomainSeq.layerRows_comp_bondCastEquiv (Scales.isDilation_torusChain hj) hD, hU,
    Config.cast_cast, Config.cast_cast]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
