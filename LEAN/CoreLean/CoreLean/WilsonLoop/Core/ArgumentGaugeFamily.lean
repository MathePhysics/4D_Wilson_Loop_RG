module

public import CoreLean.WilsonLoop.Core.BlockTransportLocal
public import CoreLean.WilsonLoop.Core.ExplicitOpen
public import CoreLean.WilsonLoop.Core.LocalisedPlaquettes

/-!
# The gauge of an argument along a family

Core, `lem:argument-gauge`, `eq:argument-gauge`: the gauge `u_𝐔` of the argument is holomorphic along a family of configurations over one gauge field at the sites of the blocks on which the form and the plaquettes are small, and it has values in `G` at the real members near zero.

* `DomainSeq.exists_argumentGauge_family`: this statement.
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational RetainedSmallField PairConcrete WalkLocal LatticePaths AverageHolo LatticeKappa ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The gauge of the argument along a family** (Core, `lem:argument-gauge`): there is `ρ > 0`, depending on `G` and `L` only, with the following property. Let `Δ` be the block of a site `x` of the layer `i`, `U` a gauge field, and `V(z)` a family of configurations which is holomorphic on the segment from
`-i` to `i` on the bonds of `Δ` and real at the real points near zero. Let the plaquettes of `U` in `Δ` be at most `ρ(a₀/a_i)²`, those of `V(0)` at most half of this, and let `V` be `e^{ia₀A}U` on the segment, with `a_i|A| ≤ ρ`. Then `u_V` is holomorphic at `x` on the segment and has values in `G` at the real points near zero. -/
theorem DomainSeq.exists_argumentGauge_family (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {V : ℂ → Config N S.size} {U : Config N S.size} {A : ℂ → Form1 N S.size}
      (i : ℕ) (hi : i ≤ S.k) (y : (S.cells i hi).Idx), ∀ x ∈ (S.cells i hi).sites y, D.toDomSeq.sc x = i → IsGField G U → (∀ᶠ r : ℝ in 𝓝 0, IsGField G (V r)) →
      (∀ μ ν z, μ ≠ ν → plaqCorners z μ ν ⊆ (S.cells i hi).sites y → hs ((plaq U μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ * (S.spacing 0 / S.spacing i) ^ 2) →
      (∀ μ ν z, μ ≠ ν → plaqCorners z μ ν ⊆ (S.cells i hi).sites y → hs ((plaq (V 0) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ / 2 * (S.spacing 0 / S.spacing i) ^ 2) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn ((S.cells i hi).sites y), AnalyticAt ℂ (fun z ↦ (V z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (t * Complex.I) ∧
        V (t * Complex.I) b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • A (t * Complex.I) b.1 b.2) * U b.1 b.2 ∧ S.spacing i * ‖A (t * Complex.I) b.1 b.2‖ ≤ ρ) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ (blockChainTransport D.toSeqDom ((V z).cast D.size_eq_N0) (x.cast D.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ)) (t * Complex.I)) ∧
        ∀ᶠ r : ℝ in 𝓝 0, blockChainTransport D.toSeqDom ((V r).cast D.size_eq_N0) (x.cast D.size_eq_N0) ∈ G.carrier := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ, hρ, H⟩ := exists_local_blockChainTransport G G.isClosed_mats ((L - 1) / 2) hL
  refine ⟨ρ, hρ, ?_⟩
  intro S hS e he R _ D V U A i hi y x hx hxi hU hVr hPU hPV hV
  subst hS
  obtain ⟨p, hp⟩ : ∃ p, p = determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) := ⟨_, rfl⟩
  have hxp : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val := hp ▸ mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  obtain ⟨hsc, hxp'⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hxp
  obtain rfl : p.val.1 = i := hsc.symm.trans hxi
  obtain rfl : D.bptSite p = y := (CubeGrid.mem_sites.1 hxp').symm.trans (CubeGrid.mem_sites.1 hx)
  have hcorner {μ ν : Fin 4} {z : Site S.size} (hz : PlaqIn (D.toSeqDom.ef ⁻¹' D.toSeqDom.Δy p.val) μ ν (z.cast D.size_eq_N0)) : plaqCorners z μ ν ⊆ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hz
    simp only [← Site.cast_add_unit] at h₁ h₂ h₃
    simp only [plaqCorners, insert_subset_iff, singleton_subset_iff]
    exact ⟨(D.ef_mem_Δy_iff p).1 h₀, (D.ef_mem_Δy_iff p).1 h₁, (D.ef_mem_Δy_iff p).1 h₂, (D.ef_mem_Δy_iff p).1 h₃⟩
  have hbond {μ : Fin 4} {z : Site S.size} (hz : D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) (hz' : D.toSeqDom.ef (z.cast D.size_eq_N0 + unit _ μ) ∈ D.toSeqDom.Δy p.val) : (μ, z) ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)) := by
    rw [← Site.cast_add_unit] at hz'
    exact mem_bondsIn.2 ⟨(D.ef_mem_Δy_iff p).1 hz, (D.ef_mem_Δy_iff p).1 hz'⟩
  have hplaq {W : Config N S.size} (hW : ∀ μ ν z, μ ≠ ν → plaqCorners z μ ν ⊆ (S.cells p.val.1 p.2.1).sites (D.bptSite p) → hs ((plaq W μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2)
      (μ ν : Fin 4) (z : Site (SequenceAverages.N0 D.toSeqDom)) (hμν : μ ≠ ν) (hz : PlaqIn (D.toSeqDom.ef ⁻¹' D.toSeqDom.Δy p.val) μ ν z) :
      hs ((plaq (W.cast D.size_eq_N0) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ * (a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k p.val.1) ^ 2 := by
    obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
    rw [D.a0_toSeqDom, D.sp_toSeqDom, hs_plaq_cast]
    exact hW μ ν z hμν (hcorner hz)
  have hgf {W : Config N S.size} (hW : IsGField G W) : IsGField G (W.cast D.size_eq_N0) := fun μ z ↦ by
    obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
    rw [Config.cast_apply_cast]
    exact hW μ z
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · refine (H D.toSeqDom rfl p (U.cast D.size_eq_N0) ρ (hgf hU) hρ.le le_rfl fun μ ν z hμν hz ↦ hplaq hPU μ ν z hμν hz).2 (W := fun z ↦ (V z).cast D.size_eq_N0) (e₀ := (t : ℂ) * Complex.I) (A := Form1.cast D.size_eq_N0 (A (t * Complex.I))) ?_ ?_ ?_ _ hxp
    · intro μ z hz hz'
      obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
      simp only [Config.cast_apply_cast]
      exact (hV t ht (μ, z) (hbond hz hz')).1
    · intro μ z hz hz'
      obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
      change (V (t * Complex.I)).cast D.size_eq_N0 μ (z.cast D.size_eq_N0) = expU (Complex.I • (aC D.toSeqDom • Form1.cast D.size_eq_N0 (A (t * Complex.I)) μ (z.cast D.size_eq_N0))) * U.cast D.size_eq_N0 μ (z.cast D.size_eq_N0)
      rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, smul_smul, show aC D.toSeqDom = (S.spacing 0 : ℂ) from congrArg Complex.ofReal D.a0_toSeqDom]
      exact (hV t ht (μ, z) (hbond hz hz')).2.1
    · intro μ z hz hz'
      obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
      rw [Form1.cast_apply_cast, D.sp_toSeqDom]
      exact (hV t ht (μ, z) (hbond hz hz')).2.2
  · -- the plaquettes of the real members near zero
    have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
    obtain ⟨V', hV'⟩ : ∃ V' : ℝ → Config N S.size, ∀ r μ z, V' r μ z = if (μ, z) ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)) then V r μ z else 1 := ⟨_, fun _ _ _ ↦ rfl⟩
    have hc : ContinuousAt V' 0 := continuousAt_pi.2 fun μ ↦ continuousAt_pi.2 fun z ↦ Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2 (by
      by_cases hb : (μ, z) ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p))
      · have h := (hV 0 ⟨by norm_num, by norm_num⟩ (μ, z) hb).1.continuousAt
        rw [h0] at h
        refine (h.comp_of_eq (f := fun r : ℝ ↦ (r : ℂ)) (x := 0) Complex.continuous_ofReal.continuousAt Complex.ofReal_zero).congr (.of_forall fun r ↦ ?_)
        exact congrArg Units.val ((hV' r μ z).trans (ite_eq_left hb)).symm
      · refine (continuousAt_const (y := (1 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun r ↦ ?_)
        exact congrArg Units.val ((hV' r μ z).trans (ite_eq_right hb)).symm)
    have heq (r : ℝ) : EqOnBondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)) (V r) (V' r) := fun b hb ↦ ((hV' r b.1 b.2).trans (ite_eq_left hb)).symm
    have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ μ ν z, μ ≠ ν → plaqCorners z μ ν ⊆ (S.cells p.val.1 p.2.1).sites (D.bptSite p) → hs ((plaq (V r) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2 := by
      refine eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun z ↦ eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hz ↦ ?_
      have hcp : ContinuousAt (fun r ↦ hs ((plaq (V' r) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1)) 0 :=
        continuous_hs.continuousAt.comp ((Units.continuous_val.continuousAt.comp ((RetainedUnit.continuous_hol (N := N) (plaqPath μ ν z)).continuousAt.comp hc)).sub continuousAt_const)
      have h₁ := hPV μ ν z hμν hz
      rw [← Complex.ofReal_zero, plaq_congr_of_bondsIn (heq 0) hz] at h₁
      have h₂ : 0 < (S.spacing 0 / S.spacing p.val.1) ^ 2 := pow_pos (div_pos (S.spacing_pos _) (S.spacing_pos _)) 2
      refine (eventually_le_of_lt hcp h₁ (mul_lt_mul_of_pos_right (half_lt_self hρ) h₂)).mono fun r hr ↦ ?_
      rw [plaq_congr_of_bondsIn (heq r) hz]
      exact hr
    filter_upwards [hVr, hev] with r h₁ h₂
    exact (H D.toSeqDom rfl p ((V r).cast D.size_eq_N0) ρ (hgf h₁) hρ.le le_rfl fun μ ν z hμν hz ↦ hplaq h₂ μ ν z hμν hz).1 _ hxp

end CoreLean.WilsonLoop

end
