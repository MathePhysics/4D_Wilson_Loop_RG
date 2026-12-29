module

public import CoreLean.WilsonLoop.Core.AxialTransformUnique

/-!
# A gauge of a field in the axial gauge which makes it small

Let a gauge field `F` be in the axial gauge on a block of a sequence of domains, and let `v` be a
gauge transformation with values in `G` on the block with `F^v = e^{ia₀A}` for a small form `A`.
Then `v` is nearly constant on the block: `‖v(z)v(x)⁻¹ - 1‖ ≤ K a_j‖A‖_∞`.  For
`u = v(z)v⁻¹` the transform `(e^{ia₀A})^u = F^{v(z)}` is the transform of `F` by a constant, which
is in the axial gauge of the block as `F` is, and `u(z) = 1`, so that `u` is the transformation of a
small move of the trivial configuration into the axial gauge
(`DomainSeq.exists_axialOnBlock_gaugedMove_and_norm_le`).  This is the step "it remains to bound the
last factor" of the proof of `eq:box-first-gauge` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:boundary-field-second`).

## Main statements

* `CoreLean.RetainedVariational.axialOnBlock_one`: the trivial configuration is in the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.axialOnBlock_gauge_const`: a field in the axial gauge, transformed
  by a constant.
* `CoreLean.WilsonLoop.DomainSeq.exists_norm_gauge_mul_inv_sub_one_le`: the bound.

## References

* Core, `lem:boundary-field-second`, `eq:box-first-gauge`, `eq:axial-gauge`, `lem:gauged-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- The trivial configuration is in the axial gauge on every block.  The home of this statement is
next to upstream's `axialOnBlock_of_inAxialGauge_oneC`; it is here so as not to change that file. -/
theorem RetainedVariational.axialOnBlock_one {N : ℕ} [NeZero N] (S : Lattices.SeqDom)
    (p : SequenceIndex.BPt S) :
    RetainedGaugedBound.AxialOnBlock S p (1 : Config N (SequenceAverages.N0 S)) :=
  axialOnBlock_of_inAxialGauge_oneC S 1 (RetainedGauge.InAxialGauge.refl S .mean _) p

namespace WilsonLoop.DomainSeq

open Finset Lattices SeqDom SequenceIndex RetainedGauge RetainedVariational AverageHolo
  RetainedGaugedBound

variable {N : ℕ} [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **A field in the axial gauge, transformed by a constant** (Core, the proof of
`eq:box-first-gauge`: "the transform of `U` by a constant, which satisfies the equations
`eq:axial-gauge` for the chains of the block as `U` does"), for a field with small plaquettes on the
domains of the sequence. -/
theorem axialOnBlock_gauge_const {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {D : DomainSeq S e he R} {F : GField G S.size} {t : ℝ}
    (ht : 0 ≤ t) (htc : t ≤ regAvgSmallConst G r S.L)
    (hF : ∀ i, 1 ≤ i → i ≤ S.k → D.HasSmallPlaquettes i F t)
    (hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr F) {g : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hg : g ∈ G.carrier) (p : BPt D.toSeqDom) :
    AxialOnBlock D.toSeqDom p ((F.toConfig.gauge fun _ ↦ g).cast D.size_eq_N0) := by
  have hch : D.MeanChains hr (F.gauge fun _ ↦ ⟨g, hg⟩) :=
    meanChains_of_plaqDev_le ht htc fun i hi hik x μ κ hx ↦ by
      rw [plaqDev_gauge]
      exact hF i hi hik x μ κ hx
  have h := (hch.isAxialGauge_iff_axialOnBlock (hG := hG)).1 (hax.gauge fun _ _ _ ↦ rfl) p
  rwa [GField.toConfig_gauge] at h

/-- **A gauge in which a field in the axial gauge is small is nearly constant on a block** (Core,
the proof of `eq:box-first-gauge`): there are `ρ > 0` and `K > 0`, depending on `G` and `L` only,
with the following property.  Let `F` be a configuration whose transforms by constants of `G` are in
the axial gauge on a block of the scale `a_j` of a sequence of domains, let `v` have its values in
`G` on the block, and let `F^v = e^{ia₀A}` on its bonds, for a form `A` with values in `𝔤ᶜ` and
`a_j‖A‖ ≤ t ≤ ρ`.  Then `‖v(z)v(x)⁻¹ - 1‖ ≤ K t` for the sites `z` and `x` of the block. -/
theorem exists_norm_gauge_mul_inv_sub_one_le (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (p : BPt D.toSeqDom) {F : Config N S.size}
      {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size} {t : ℝ},
      0 ≤ t → t ≤ ρ →
      (∀ g ∈ G.carrier, AxialOnBlock D.toSeqDom p ((F.gauge fun _ ↦ g).cast D.size_eq_N0)) →
      (∀ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), v x ∈ G.carrier) →
      (∀ b ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)),
        A b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ t) →
      EqOnBondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)) (F.gauge v)
        (moveC 1 (((S.spacing 0 : ℝ) : ℂ) • A)) →
      ∀ z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p),
      ∀ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p),
        ‖((v z * (v x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          K * t := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := exists_axialOnBlock_gaugedMove_and_norm_le G L
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro S hS e he R _ D p F v A t ht htρ hF hv hA hFv z hz x hx
  have hone : (1 : GField G S.size).toConfig = 1 := GField.toConfig_one
  refine ((h hS D 1 A t ht htρ p (fun q _ ↦ ?_) hA ?_).2 (fun x ↦ v z * (v x)⁻¹) (fun x hx X ↦ ?_)
    ?_ z hz (mul_inv_cancel _) x hx).1
  · rw [plaqDev_one, NNReal.coe_zero]
    positivity
  · rw [hone]
    rw [Config.cast_one]
    exact axialOnBlock_one _ p
  · -- the adjoint action of an element of `G`
    have hu : v z * (v x)⁻¹ ∈ G.carrier := mul_mem (hv z hz) (inv_mem (hv x hx))
    have h₁ := CStarRing.norm_of_mem_unitary (G.unitary _ hu)
    have h₂ := CStarRing.norm_of_mem_unitary (G.unitary _ (inv_mem hu))
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans ?_)
    rw [h₁, h₂]
    linarith [norm_nonneg X]
  · -- the transform of `F` by the constant `v(z)`
    refine axialOnBlock_congr (hF _ (hv z hz)) (agreesOnDeterminingBlock_cast fun b hb ↦ ?_)
    rw [hone]
    simp only [Config.gauge]
    rw [← hFv b hb]
    simp only [Config.gauge]
    group

end WilsonLoop.DomainSeq

end CoreLean
