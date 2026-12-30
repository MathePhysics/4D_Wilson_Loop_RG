module

public import CoreLean.WilsonLoop.Core.ThirdPairRegular
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The configurations of a chain as joined pairs

Core, `def:evaluation-pairs`(ii), `lem:real-point`, `prop:chain-membership`(iii): the configuration of a chain at a complex pair, with its own current, is a pair over the critical gauge field of the
chain at the real point. The chain is holomorphic along the family which joins its argument to a real one, so that the explicit conditions along this family are all that has to be proved.

* `PairData.isJoined_of_family`: **a holomorphic family of configurations over one critical gauge field gives a pair which is joined to real pairs**.
* `StepFrame.isReadPair_of_family`: the condition `StepFrame.IsReadPair` for the terms which read the configuration.
-/

@[expose] public section

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The pair of a chain is joined to real pairs** (`def:evaluation-pairs`(ii)): the configurations `W_z`, holomorphic along the segment from `-i` to `i` and real near `0`, with their own currents and
with forms which satisfy the explicit conditions of the size `s` over one gauge field `U`, critical for a sequence of domains which contains the label. -/
theorem PairData.isJoined_of_family {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {α : ℕ → ℝ} (hComplex : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {s : PairSize} {j : ℕ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} (hU : selfRoot hG S j Ω X U ∈ criticalRoots hG S α) (h0 : Ω 0 = univ)
    (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) (hg : LayerGauges S G Q.Br Ω j X (fun i => ρ.gaugeFactor s * ρ.ρ₀ i) U) {W : ℂ → Config N (SequenceAverages.N0 S)} {F : ℂ → BaseForms N S}
    (hW : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z => (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hF : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt X F (y * Complex.I))
    (hreal : ∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W r μ x ∈ G.carrier) ∧ FormsReal G X (F r))
    (hE : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions S G Q.βd Ω j X (ρ.factor s j) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W (y * Complex.I)) (current (aC S) hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K
      (F (y * Complex.I)).ψ (F (y * Complex.I)).p) :
    PairData.IsJoined Q ρ (stepRoots hG S α) s ⟨j, Ω, X, W Complex.I, current (aC S) hG (W Complex.I), U⟩ := by
  refine ⟨F Complex.I, fun z => ⟨j, Ω, X, W z, current (aC S) hG (W z), U⟩, F, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun y hy => ⟨hW y hy, fun μ x => ?_, hF y hy⟩, ?_, fun y hy => ?_⟩
  · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG (hW y hy)) μ) x
  · filter_upwards [hreal] with r hr
    exact ⟨fun μ x => ⟨hr.1 μ x, current_mem_lie hG (SequenceAverages.a0 S) hr.1 μ x⟩, hr.2⟩
  · -- the root of the kind (ii)
    let r : Root S N := ⟨⟨j, Ω, X, W (y * Complex.I), current (aC S) hG (W (y * Complex.I)), U⟩, W (y * Complex.I), ⟨j, Ω, X, U, current (aC S) hG U, U⟩, U⟩
    have hr : r ∈ stepRoots hG S α := ⟨hU, rfl, rfl, fun _ _ _ => rfl⟩
    have hx : r.P.IsExplicit Q ρ s := ⟨hg, _, _, _, _, hE y hy⟩
    exact ⟨⟨r, false, r.R, ⟨.root hr ⟨le_rfl, h0, hanti, fun _ _ => subset_rfl, subset_rfl⟩, hx, baseCurrent_of_explicit hComplex hρ hx fun _ _ _ => rfl⟩⟩, hE y hy⟩

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The configuration of a chain is read by a term** whose set is `X`: the reduction of `prop:chain-membership`(iii) to the explicit conditions along the family, the regularity of the gauge field near
`X`, and the room near the anchors. The gauges (E2) follow from the regularity. -/
theorem StepFrame.isReadPair_of_family {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) {ℓ : Label C n} {s : PairSize} {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj : j ≤ n)
    (hjk : j ≤ Φ.D₀.toSeqDom.k) {X : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hΩ : ∀ l, Ω l = C.toScales.toTorus (ℓ.Ω l))
    {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hY : Y = C.toScales.toTorus (X ∩ ℓ.support)) {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hU : selfRoot Φ.c.hG Φ.D₀.toSeqDom j Ω Y U ∈ criticalRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr) (hUr : ∀ μ x, U μ x ∈ G.carrier)
    (hreg : IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j Ω
      (extSet Φ.D₀.toSeqDom (C.toScales.toTorus X) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j)) ∩
        latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) U)
    {W : ℂ → Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} {F : ℂ → BaseForms N Φ.D₀.toSeqDom}
    (hW : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z => (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hF : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt Y F (y * Complex.I))
    (hreal : ∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W r μ x ∈ G.carrier) ∧ FormsReal G Y (F r))
    (hE : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd Ω j Y (Φ.ρ.factor s j) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ (W (y * Complex.I)) (current (aC Φ.D₀.toSeqDom) Φ.c.hG (W (y * Complex.I))) U
      (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hroom : (⟨j, Ω, Y, W Complex.I, current (aC Φ.D₀.toSeqDom) Φ.c.hG (W Complex.I), U⟩ : PairData Φ.D₀.toSeqDom N).HasRoom Φ.Q₀ Φ.ρ n (Φ.ρ.θ * Φ.ρ.β / 8) {z | ∃ q ∈ 𝒬, z ∈ anchorSites Φ.D₀ Φ.Da q})
    {R : Config N C.size} (hR : ∀ μ x, W Complex.I μ (x.cast Φ.D₀.size_eq_N0) = R μ x) : Φ.IsReadPair ℓ s 𝒬 j X R := by
  have hg : LayerGauges Φ.D₀.toSeqDom G Φ.Q₀.Br Ω j Y (fun i => Φ.ρ.gaugeFactor s * Φ.ρ.ρ₀ i) U := by
    rw [hY]
    exact (hn.gauges ℓ hj hjk X (fun l _ => hΩ l) hUr hreg).mono_radii (zero_le_one.trans Φ.Q₀.one_le_Br) fun i _ => mul_le_mul_of_nonneg_right (by cases s with
      | strict => exact le_rfl
      | large => exact hΦ.valid.lt_one.le) (hΦ.valid.ρ₀_nonneg i)
  have h0 : Ω 0 = univ := (hΩ 0).trans ℓ.toDomainSeq.toSeqDom.Ω_zero
  have h1 : ∀ i < j, Ω (i + 1) ⊆ Ω i := fun i _ => ((hΩ (i + 1)).trans_subset (ℓ.toDomainSeq.toSeqDom.Ω_succ i)).trans_eq (hΩ i).symm
  have hJ := PairData.isJoined_of_family (Q := Φ.Q₀) (ρ := Φ.ρ) (α := Φ.αr) (s := s) hΦ.complex hΦ.valid hU h0 h1 hg hW hF hreal hE
  have e : W Complex.I = R.cast Φ.D₀.size_eq_N0 := funext fun μ => funext fun x => by
    have h1 := hR μ (x.cast Φ.D₀.size_eq_N0.symm)
    have h2 := Config.cast_apply_cast Φ.D₀.size_eq_N0 R μ (x.cast Φ.D₀.size_eq_N0.symm)
    rw [Site.cast_cast_symm] at h1 h2
    exact h1.trans h2.symm
  refine ⟨_, rfl, fun l _ => hΩ l, hY, hJ, hreg, hroom, fun b _ => (hR b.1 b.2).symm, fun b _ => ?_⟩
  change _ = current (aC Φ.D₀.toSeqDom) Φ.c.hG (W Complex.I) b.1 (b.2.cast Φ.D₀.size_eq_N0)
  rw [e, Φ.D₀.aC_toSeqDom]
  exact (current_cast Φ.D₀.size_eq_N0 (C.spacing 0 : ℂ) Φ.c.hG R b.1 b.2).symm

end CoreLean.WilsonLoop

end
