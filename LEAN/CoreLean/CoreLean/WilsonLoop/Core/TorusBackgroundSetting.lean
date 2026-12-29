module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationSetting
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.Polarisation

/-!
# The Gaussian integral at a torus background near the trivial data

## Main statements

* `eventually_torus_stepBackgroundField_gauge` compares the backgrounds for two choices of
  constants and transport rules on the same torus.
* `eventuallyEq_gaussianNormalisation_stepBackground` identifies the germs of the Gaussian
  integrals as functions of the data of the last layer.
* `polarisationBeta_log_gaussianNormalisation_stepBackground_eq` gives equality of their
  moments on the same torus.

## Implementation notes

For data close to the identity, each of the two minimisers belongs to both constraint sets.
The action inequalities then put them in one minimal orbit. The neighbourhood can depend on
the two settings and the torus because polarisation reads only the germ.

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`, `eq:beta-split`.
* Core `def:minimal`, `thm:minimiser`, `def:polarisation`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {L : ℕ} {r r' : ℝ} {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'}
  {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {p : ℕ} {hp : p ≤ S.k}

namespace MinimiserConstants

/-- **The minimiser of the layer data is minimal and arbitrarily regular near the identity**
(Core `thm:minimiser`(i)). The regularity of the data is tested on the plaquettes of the
single layer. -/
theorem IsMinimalOrbit.eventually_torus_axialMinimiser (H : K.IsMinimalOrbit hr hG)
    (hK : K.Fits (DomainSeq.torus S e he R p hp)) (𝔱 : TransportRule G S) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ W : GField G (S.cellNum p) in 𝓝 1,
      let D := DomainSeq.torus S e he R p hp
      let V : Data G S := Data.ofLayer p W
      let U := axialMinimiser hr D univ hG 𝔱 K.a₀v K.a₁v V
      IsRegularData hr D univ V K.a₁v ∧ IsMinimal hr D univ hG K.a₀v V U ∧
        U ∈ regularFields D univ hG α := by
  let ε := min K.a₁v (α / K.B₃)
  have hε : 0 < ε := lt_min K.a₁v_pos (div_pos hα K.B₃_pos)
  have hε₁ : ε ≤ K.a₁v := min_le_left _ _
  have hB : K.B₃ * ε ≤ α := (le_div_iff₀' K.B₃_pos).1 (min_le_right _ _)
  let D := DomainSeq.torus S e he R p hp
  have hV : ∀ᶠ W : GField G (S.cellNum p) in 𝓝 1,
      IsRegularData hr D univ (Data.ofLayer p W) ε := by
    apply DomainSeq.eventually_isRegularData_torus_ofLayer hr continuousAt_id _ hε
    rw [id_eq, Data.ofLayer_one]
    exact isRegularData_one hr _ _
  filter_upwards [hV] with W hW
  have hM := H.minimalOrbit_univ hK
  exact ⟨hW.mono hε₁, isMinimal_axialMinimiser hK.two_mul_L_le
    DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ hM K.a₁v_pos.le
    (hW.mono hε₁), regularFields_mono hB (axialMinimiser_mem_regularFields hK.two_mul_L_le
      DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ hM hε.le hε₁ hW)⟩

omit [NeZero R] [NeZero R'] in
/-- **A field admissible in one setting and regular in the other is admissible in both**
(Core `def:minimal`, `lem:average-domain`). The two constraints read the holomorphic averages
on the same layer bonds. -/
theorem Fits.mem_torus_constraintSet (hK : K.Fits (DomainSeq.torus S e he R p hp))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' p hp)) (hr' : G.IsLogRadius r')
    {V : Data G S} {U : SupportField G (univ : Finset (Site S.size))}
    (hU : U ∈ constraintSet hr (DomainSeq.torus S e he R p hp) univ hG K.a₀v V)
    (hU' : U ∈ regularFields (DomainSeq.torus S e' he' R' p hp) univ hG K'.a₀v) :
    U ∈ constraintSet hr' (DomainSeq.torus S e' he' R' p hp) univ hG K'.a₀v V := by
  rw [DomainSeq.containsLayerBlocks_univ.mem_constraintSet_iff_Mpow_LogM hr hK.two_mul_L_le
    hG K.a₀v_pos.le hK.a₀v_le_regAvgSmallConst] at hU
  rw [DomainSeq.containsLayerBlocks_univ.mem_constraintSet_iff_Mpow_LogM hr' hK'.two_mul_L_le
    hG K'.a₀v_pos.le hK'.a₀v_le_regAvgSmallConst]
  exact ⟨hU', hU.2⟩

end MinimiserConstants

open MinimiserConstants

/-- **Near the trivial layer data, the two step backgrounds agree up to a gauge
transformation** (Core `thm:minimiser`(ii)). Both are minimisers for the first problem
because each is admissible in the other problem and the action is the same. -/
theorem eventually_torus_stepBackgroundField_gauge (H : K.IsMinimalOrbit hr hG)
    (H' : K'.IsMinimalOrbit hr' hG) (hK : K.Fits (DomainSeq.torus S e he R p hp))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' p hp)) (𝔱 𝔱' : TransportRule G S) :
    ∀ᶠ W : GField G (S.cellNum p) in 𝓝 1,
      let V : Data G S := Data.ofLayer p W
      ∃ u ∈ (DomainSeq.torus S e he R p hp).detGauges G,
        stepBackgroundField hr' (DomainSeq.torus S e' he' R' p hp) univ hG 𝔱' K'.a₀v K'.a₁v V =
          (stepBackgroundField hr (DomainSeq.torus S e he R p hp) univ hG 𝔱
            K.a₀v K.a₁v V).gauge u := by
  filter_upwards [H.eventually_torus_axialMinimiser hK 𝔱 K'.a₀v_pos,
    H'.eventually_torus_axialMinimiser hK' 𝔱' K.a₀v_pos] with W h h'
  obtain ⟨hV, hU, hreg⟩ := h
  obtain ⟨_, hU', hreg'⟩ := h'
  have hmem := hK.mem_torus_constraintSet hK' hr' hU.1 hreg
  have hmem' := hK'.mem_torus_constraintSet hK hr hU'.1 hreg'
  have hle := isMinOn_iff.1 hU'.2 _ hmem
  have hm := (H.minimalOrbit_univ hK).isMinimal_orbit _ _ K.a₁v_pos.le le_rfl hV _ _ hU
    ⟨hmem', isMinOn_iff.2 fun X hX ↦ hle.trans (isMinOn_iff.1 hU.2 X hX)⟩
  obtain ⟨u, hu, hu'⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hm
  refine ⟨u, hu, ?_⟩
  dsimp only [stepBackgroundField]
  rw [hu']
  exact DomainSeq.containsΩOneBonds_univ.extend_gauge hu _ _

/-- **The normalisations at the two torus backgrounds agree near the trivial layer data**
([WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`). The first background is as
regular as needed for gauge invariance and for the comparison of the two radii. -/
theorem eventuallyEq_gaussianNormalisation_stepBackground [ConnectedSpace G.carrier]
    {n : ℕ} {hn : n + 1 ≤ S.k} (H : K.IsMinimalOrbit hr hG) (H' : K'.IsMinimalOrbit hr' hG)
    (hK : K.Fits (DomainSeq.torus S e he R (n + 1) hn))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' (n + 1) hn)) (𝔱 𝔱' : TransportRule G S) :
    (fun W ↦ gaussianNormalisation hG S e he R r n hn
      ((DomainSeq.torus S e he R (n + 1) hn).stepBackground hr hG 𝔱 K.a₀v K.a₁v
        (Data.ofLayer (n + 1) W))) =ᶠ[𝓝 1]
    (fun W ↦ gaussianNormalisation hG S e' he' R' r' n hn
      ((DomainSeq.torus S e' he' R' (n + 1) hn).stepBackground hr' hG 𝔱' K'.a₀v K'.a₁v
        (Data.ofLayer (n + 1) W))) := by
  obtain ⟨α, hα, hZ⟩ := exists_gaussianNormalisation_gauge_eq_of_mem_regularFields hG
    hr hr' he hK.two_mul_L_le hn
  filter_upwards [eventually_torus_stepBackgroundField_gauge H H' hK hK' 𝔱 𝔱',
    H.eventually_torus_axialMinimiser hK 𝔱 hα] with W horb h
  obtain ⟨u, _, hu⟩ := horb
  dsimp only [DomainSeq.stepBackground]
  rw [hu]
  refine (hZ _ ?_ he' R' u).symm
  rw [stepBackgroundField, SupportField.restrict_extend]
  exact h.2.2

/-- **The moment of the order zero family is independent of the setting on a fixed torus**
([WL] `lem:zero-coupling-family`, `eq:beta-split`). The two scale records may present the
same torus at different indices of the two chains. -/
theorem polarisationBeta_log_gaussianNormalisation_stepBackground_eq [ConnectedSpace G.carrier]
    {S' : Scales} (hS : S = S') {n : ℕ} {hn : n + 1 ≤ S.k} {hn' : n + 1 ≤ S'.k}
    {he' : e' ≤ S'.mT} (H : K.IsMinimalOrbit hr hG) (H' : K'.IsMinimalOrbit hr' hG)
    (hK : K.Fits (DomainSeq.torus S e he R (n + 1) hn))
    (hK' : K'.Fits (DomainSeq.torus S' e' he' R' (n + 1) hn'))
    (𝔱 : TransportRule G S) (𝔱' : TransportRule G S') :
    polarisationBeta (d := 2) (fun B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG ↦
      Real.log (gaussianNormalisation hG S e he R r n hn
        ((DomainSeq.torus S e he R (n + 1) hn).stepBackground hr hG 𝔱 K.a₀v K.a₁v
          (Data.ofLayer (n + 1) fun μ x ↦ LieSpace.expChart (B (μ, x)))))) =
    polarisationBeta (d := 2) (fun B : Fin 4 × Site (S'.cellNum (n + 1)) → LieSpace hG ↦
      Real.log (gaussianNormalisation hG S' e' he' R' r' n hn'
        ((DomainSeq.torus S' e' he' R' (n + 1) hn').stepBackground hr' hG 𝔱' K'.a₀v K'.a₁v
          (Data.ofLayer (n + 1) fun μ x ↦ LieSpace.expChart (B (μ, x)))))) := by
  subst S'
  let W : (Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) → GField G (S.cellNum (n + 1)) :=
    fun B μ x ↦ LieSpace.expChart (B (μ, x))
  have hc : Continuous W := continuous_pi fun μ ↦ continuous_pi fun x ↦
    LieSpace.continuous_expChart.comp (continuous_apply (μ, x))
  have hW : Tendsto W (𝓝 0) (𝓝 1) := hc.tendsto' _ _ (by funext μ x; simp [W])
  apply polarisationBeta_congr
  have h := eventuallyEq_gaussianNormalisation_stepBackground H H' hK hK' 𝔱 𝔱'
  filter_upwards [h.comp_tendsto hW] with B hB
  simpa only [Function.comp_apply, W] using congrArg Real.log hB

end CoreLean.WilsonLoop
