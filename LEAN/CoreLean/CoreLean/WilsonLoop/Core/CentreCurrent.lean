module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.LayerCurrents
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# The current of the centre of the third link

Core `thm:minimiser`, `lem:layer-gauge-condition` and `def:chain-pair`(v).
The sequence for criticality is the localised sequence.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedVariational RetainedSmallField
  LatticePaths SupportField Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
  {D : DomainSeq S e he R} {T I : Finset (Site S.size)} {m : ℕ} {α : ℕ → ℝ}

/-- Criticality with the inner data bound and the outer comparison bound
for the plaquettes of the third centre. The equality on the support is
`DomainSeq.IsCentreAt.restrict_field`. -/
theorem centreLayerCritical [CompactSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {a₀v a₁v B₃ ε : ℝ} {𝔱 : TransportRule G S}
    {V : Data G S} {U₁ : GField G S.size}
    (hmin : D.MinimiserHyp hr T hG a₀v a₁v B₃)
    (hcentre : restrict T U₁ = axialMinimiser hr D T hG 𝔱 a₀v a₁v V)
    (hV : IsRegularData hr D T V ε) (hε : 0 ≤ ε) (hε' : ε ≤ a₁v) (hB : 0 ≤ B₃)
    (hm : m ≤ S.k) (hi : ∀ i ≤ m, ∀ x ∈ I ∩ D.Ω i, B₃ * ε ≤ α i)
    (ho : ∀ i ≤ m, ∀ μ ν x, x ∉ I → plaqCorners x μ ν ⊆ T ∩ D.Ω i →
      CoreLean.hs ((plaq U₁.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α i * (S.spacing 0 / S.spacing i) ^ 2) :
    IsLayerCritical hG D.toSeqDom α m (Site.cast D.size_eq_N0 '' (T : Set (Site S.size)))
      (U₁.toConfig.cast D.size_eq_N0) := by
  have hcrit : IsCritical hr D T hG (B₃ * ε) V (restrict T U₁) := by
    rw [hcentre]
    exact hmin.toMinimiserUniquenessHyp.isCritical_axialMinimiser_of_le
      𝔱 hε hε' hV le_rfl
  refine ⟨hm, hmin.supportCollar, (LatticeKappa.isGField_cast D.size_eq_N0).2 U₁.isGField_toConfig,
    ?_, ?_⟩
  · intro i hil μ ν y hp
    obtain ⟨x, rfl⟩ : ∃ x : Site S.size, x.cast D.size_eq_N0 = y :=
      Site.cast_surjective D.size_eq_N0 y
    have hcorn : plaqCorners x μ ν ⊆ T ∩ D.Ω i := by
      apply plaqIn_coe_iff.1
      apply (plaqIn_image_cast D.size_eq_N0).1
      exact hp.mono fun z hz ↦ Site.mem_image_cast.2 (Finset.mem_inter.2
        ⟨Site.mem_image_cast.1 hz.1, D.mem_toSeqDom_toDomSeq_Ω.1 hz.2⟩)
    rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    by_cases hx : x ∈ I
    · have hpl : (plaqDev ((restrict T U₁).extend U₁) (x, μ, ν) : ℝ) ≤
          B₃ * ε * (S.spacing 0 / S.spacing i) ^ 2 :=
        plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg hB hε)
          hcrit.1.1 U₁ (hil.trans hm) hcorn
      rw [extend_restrict, coe_plaqDev] at hpl
      exact hpl.trans (mul_le_mul_of_nonneg_right
        (hi i hil x (Finset.mem_inter.2 ⟨hx, (Finset.mem_inter.1
          (plaqCorners_subset_iff.1 hcorn).1).2⟩)) (sq_nonneg _))
    exact ho i hil μ ν x hx hcorn
  · rw [← toSupported_restrict D.toSeqDom D.size_eq_N0 (D := T)]
    exact hcrit.supportedCriticalField

/-- The interior estimate of `lem:layer-gauge-condition` in the label,
at the depth of the minimal domain of the layer. -/
theorem centreLabelCurrent (hG : G.LieInput) (hc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
      (𝔟 : BoundaryParams C G) (Y T : Finset (Site C.size)),
      let A := ℓ.labelSeqOn 𝔟 Y
      C.L = L → 4 * C.L ≤ 27 * C.L ^ 𝔟.eMc → ∀ {α : ℕ → ℝ} {U : Config N C.size},
      IsLayerCritical hG A.toSeqDom α n (Site.cast A.size_eq_N0 '' (T : Set (Site C.size)))
        (U.cast A.size_eq_N0) → Monotone α → 0 ≤ α 0 →
      ∀ i ≤ n, α i ≤ c → ∀ μ x, x ∈ ℓ.Ω i →
      DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) Yᶜ {x} →
      (μ, x) ∈ innerBondsIn T →
      C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) hG U μ x‖ ≤ K * α i := by
  let P := exists_layer_current (N := N) hG hc L hL
  let c := Classical.choose P
  let K := Classical.choose (Classical.choose_spec P)
  refine ⟨c, max 1 K, (Classical.choose_spec (Classical.choose_spec P)).1, le_max_left _ _, ?_⟩
  intro C n ℓ 𝔟 Y T A hCL hRM α U hU hα h₀ i hi hic μ x hx hd hb
  have hxA : x ∈ A.Ω i := Finset.mem_inter.2 ⟨hx,
    subset_minimalSeq_Ω_of_distGE (S := C.toScales) (heMc := 𝔟.heMc) (hn := ℓ.ord_le)
      (X := Y) hi hd (Finset.mem_singleton_self x)⟩
  have hx' : x.cast A.size_eq_N0 ∈ A.toSeqDom.toDomSeq.Ω i :=
    A.mem_toSeqDom_toDomSeq_Ω.2 (by rwa [Site.cast_symm_cast])
  have hb' : IsInteriorBond A.toSeqDom (Site.cast A.size_eq_N0 '' (T : Set (Site C.size)))
      μ (x.cast A.size_eq_N0) := by
    rw [← A.ef_preimage_toTorus T]
    exact isInteriorBond_fineSet_cast (b := (μ, x)) (h := A.size_eq_N0) (S' := A.toSeqDom) (X := T) (X' := C.toTorus T)
      (A.ef_preimage_toTorus T) hb
  have hJ : sp A.toSeqDom.L A.toSeqDom.k i ^ 3 *
      ‖current (aC A.toSeqDom) hG (U.cast A.size_eq_N0) μ (x.cast A.size_eq_N0)‖ ≤ K * α i :=
    ((Classical.choose_spec (Classical.choose_spec P)).2.2 A.toSeqDom hCL hRM
      (α := α) (m := n) (W := Site.cast A.size_eq_N0 '' (T : Set (Site C.size)))
      (U := U.cast A.size_eq_N0) hU hα h₀ i hi hic).2 μ _ hx' hb'
  rw [A.sp_toSeqDom, aC, A.a0_toSeqDom, current_cast] at hJ
  exact hJ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h₀.trans (hα (Nat.zero_le i))))

/-- The plaquette input of `centreLayerCritical` outside the old region,
directly from the real comparison of `prop:third-configuration`. -/
theorem centreLayerCriticalOfComparison [CompactSpace G.carrier]
    {r : ℝ} {hr : G.IsLogRadius r} {a₀v a₁v B₃ ε : ℝ} {𝔱 : TransportRule G S}
    {V : Data G S} {U₁ : GField G S.size}
    (hmin : D.MinimiserHyp hr T hG a₀v a₁v B₃)
    (hcentre : restrict T U₁ = axialMinimiser hr D T hG 𝔱 a₀v a₁v V)
    (hV : IsRegularData hr D T V ε) (hε : 0 ≤ ε) (hε' : ε ≤ a₁v) (hB : 0 ≤ B₃)
    (hm : m ≤ S.k) (hi : ∀ i ≤ m, ∀ x ∈ I ∩ D.Ω i, B₃ * ε ≤ α i)
    {U : Config N S.size} {H : Form1 N S.size} {O : Finset (Site S.size)}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hU : LatticeKappa.IsGField G U) (hg : ∀ x, g x ∈ G.carrier)
    (heq : EqOnBondsIn O (U₁.toConfig.gauge g⁻¹) (expMul (S.spacing 0 : ℂ) H U))
    (ho : ∀ i ≤ m, ∀ μ ν x, x ∉ I → plaqCorners x μ ν ⊆ T ∩ D.Ω i →
      plaqCorners x μ ν ⊆ O ∧ ∃ t E : ℝ, 0 ≤ t ∧ Real.sqrt N * t ≤ 1 / 512 ∧
        E ≤ 1 / 512 ∧ t + 10 * E ≤ α i ∧ unitNorm U H (S.spacing i) x ≤ E ∧
        CoreLean.hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          t * (S.spacing 0 / S.spacing i) ^ 2) :
    IsLayerCritical hG D.toSeqDom α m (Site.cast D.size_eq_N0 '' (T : Set (Site S.size)))
      (U₁.toConfig.cast D.size_eq_N0) := by
  refine centreLayerCritical hmin hcentre hV hε hε' hB hm hi ?_
  intro i hil μ ν x hx hp
  rcases ho i hil μ ν x hx hp with ⟨hO, t, E, ht, ht', hE, hα, hH, hP⟩
  rw [← hs_plaq_gauge_sub_one (x := x) (u := g⁻¹) (G.carrier.inv_mem (hg x)),
    plaq_congr_of_bondsIn heq hO]
  exact (hs_plaq_expMul_sub_one_le (S := S) (A := H) hU (S.spacing_monotone (Nat.zero_le i))
    ht ht' hE hP hH).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))

omit [NeZero N] in
/-- In `def:term-pieces` a layer of the finer grid around the reading
set provides the cut-off margin and the depth for all the sites where a
plaquette or current can read a non-zero value of the cut-off. -/
theorem centreLabelDepth {C : CubeSystem} (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {n : ℕ} {X Y : Finset (Site C.size)} (g : CubeGrid C.size)
    (hs : g.side = C.L ^ (C.eM - 1) * C.L ^ n) (hY : g.enlargeSites 1 X ⊆ Y) :
    siteNbhd X (1 + 5 * C.L ^ n) ⊆ Y ∧
    ∀ i ≤ n, ∀ x ∈ siteNbhd X (2 + 4 * C.L ^ n),
      DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) Yᶜ {x} := by
  have hmc : 𝔟.eMc + 1 ≤ C.eM - 1 := by
    have h : 𝔟.eMc + 2 ≤ C.eM := 𝔟.eMc_add_two_le
    omega
  have hn : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
  have hw : 28 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ g.side := by
    rw [hs, ← mul_assoc, mul_comm 28]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hL).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right C.L_pos hmc))
  have hstep : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n :=
    Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hfull : siteNbhd X g.side ⊆ Y := by
    simpa only [mul_one] using (g.siteNbhd_subset_enlargeSites 1 X).trans hY
  refine ⟨(siteNbhd_mono (Finset.Subset.refl X) (by omega)).trans hfull, ?_⟩
  intro i hi x hx
  have hdepth : minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i ≤ 4 * (C.L ^ 𝔟.eMc * C.L ^ n) :=
    (minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le i).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hi))
  refine distGE_singleton_right_iff.2 fun z hz ↦ ?_
  by_contra h
  have hd : dinf z x ≤ minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i := by omega
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ X, dinf x y ≤ 2 + 4 * C.L ^ n := mem_siteNbhd.1 hx
  exact Finset.mem_compl.1 hz (hfull (mem_siteNbhd.2
    ⟨y, hy, (dinf_triangle z x y).trans (by omega)⟩))

end CoreLean.WilsonLoop
