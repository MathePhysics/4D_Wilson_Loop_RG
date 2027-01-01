module

public import CoreLean.WilsonLoop.Core.FormGalerkin
public import CoreLean.WilsonLoop.Core.LocalCubeShift
import CoreLean.WalkCubeOps

/-!
# Local cubes with arbitrary centre

## Main statements

* `cubeSpec_ρ_one_add_le` bounds the gap between the first two radii from below.
* `cubeSpec_RM` identifies the separation width of the local sequence.
* `mem_tcube_of_dist_le` allows a further displacement of one grid side, and
  `mem_tcube_of_dinf_le` states this in fine steps.
* `exists_scalarDefect_sources_of_onLocalCubes` gives the two scalar sources
  uniformly in the centre, enlargement and thresholds.

## Implementation notes

The scalar source estimate uses `IsLocalShift.cubeShift_margin` at the last
possible layer of run B, with index `j + 2`.
All inclusions use the torus metric, so they require no injectivity of a covering box.

## References

Core `def:walk-cubes`, `eq:local-sequence`, Supplement `def:two-local-sequences`,
`prop:scalar-defect`, `prop:data-operators`, `prop:form-defect`.
-/

public section

noncomputable section

namespace CoreLean

open Lattices WalkLocal SFBounds

namespace WalkLocal

variable (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

/-- Core `eq:local-sequence`. The ball of index zero is wider than that of index one by at least a
spacing of `T^{(1)}`, hence by more than a block of the first average. -/
theorem cubeSpec_ρ_one_add_le (hj₀ : 0 < j) :
    (cubeSpec S e m b hme heM j hj c).ρ 1 + sp S.L S.k 1 ≤
      (cubeSpec S e m b hme heM j hj c).ρ 0 := by
  have h0 := Lattices.sp_pos (k := S.k) S.Lpos 0
  have hp : (S.L : ℝ) ≤ (S.L : ℝ) ^ e := by
    exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) S.L
  have hsp : sp S.L S.k 1 = S.L * sp S.L S.k 0 := by simp [sp]
  rw [← cubeSpec_ρ_one_add S hme heM hj c hj₀, hsp]
  nlinarith [mul_le_mul_of_nonneg_right hp h0.le]

/-- The separation width of the local sequence in Core `def:walk-cubes`(ii) is `L ^ e`. -/
theorem cubeSpec_RM :
    (cubeSpec S e m b hme heM j hj c).toSeqDom.toContSeq.RM = (S.L : ℝ) ^ e := by
  change ((S.L ^ (e - m) * S.L ^ m : ℕ) : ℝ) = _
  rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ e), Nat.cast_pow]

/-- A site within one grid side of the Dirichlet target belongs to the sixth
further enlargement (Supplement `prop:form-defect`, Core `def:walk-cubes`(ii)). -/
theorem mem_tcube_of_dist_le (x x' : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ (cubeSpec S e m b hme heM j hj c).tgt 0)
    (hd : dist (S.ef x') (S.ef x) ≤ sM S j) :
    x' ∈ tcube S j c (b + 6) := by
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall] at hx
  have hxc : dist (S.ef x) c ≤ ((b : ℝ) + 6) * sM S j :=
    hx.trans (cubeSpec_ρ_zero_le S hme heM hj c)
  change dist (S.ef x') c ≤ ((↑(b + 6) : ℝ) + 1) * sM S j
  push_cast
  linarith [dist_triangle (S.ef x') (S.ef x) c]

/-- A site within `M = L^mM` fine steps of the Dirichlet target belongs to the sixth further
enlargement (Supplement `prop:form-defect`, Core `def:walk-cubes`(ii)). -/
theorem mem_tcube_of_dinf_le (x x' : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ (cubeSpec S e m b hme heM j hj c).tgt 0)
    (hd : Blocks.dinf x' x ≤ S.L ^ S.mM) : x' ∈ tcube S j c (b + 6) := by
  refine mem_tcube_of_dist_le S hme heM hj c x x' hx ?_
  rw [WalkFamilies.dist_ef_le_dinf, sM]
  have h₀ : eta S.L S.k ≤ sp S.L S.k j := by
    simpa [sp] using S.sp_mono (Nat.zero_le j)
  have h₁ : (Blocks.dinf x' x : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hd
  exact mul_le_mul h₁ h₀ (eta_pos S.Lpos).le (by positivity)

end WalkLocal

namespace WilsonLoop

/-- Supplement `prop:scalar-defect` on the local cubes of `prop:data-operators`.
The same threshold and constant work at every centre and enlargement `b`,
given smallness on the corresponding `b + 9` cubes in `OnLocalCubes`. -/
theorem exists_scalarDefect_sources_of_onLocalCubes {N : ℕ} [NeZero N]
    (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ (m₀ e₀ d₀ : ℕ) (δ₀ : ℝ),
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun _ t U D ↦ t.HasScalarDefectSources U D aa β C := by
  obtain ⟨α, hα, hsrc⟩ := SeqDom.IsLocalShift.exists_scalarDefectSources_of_margin N
    (max 1 ((L - 1) / 2)) (le_max_left ..)
  refine ⟨α, hα, fun aa β ha hβ ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hsrc aa β ha hβ
  refine ⟨C, hC, ?_⟩
  intro _ _ _ _ S hSL s e m b hme heM j hj hj₀ c U _ _ _ _ _ _ hs _
  have hh : SequenceAverages.hS S = max 1 ((L - 1) / 2) := by
    rw [← hSL]
    exact (max_eq_right (one_le_hS S S.three_le_L)).symm
  have hsep : S.L ≤ S.L ^ (e - m) * S.L ^ m := by
    rw [← pow_add]
    exact Nat.le_self_pow (by omega) _
  exact h (cubeSpec S e m b hme heM j hj c).toSeqDom hh (s.cubeShift b hme heM hj c hj₀)
    (hn_of_mM s.fine (by change 2 ≤ S.mM; omega)) hsep G (j + 1) _ U hs
    (s.cubeShift_sc_le b hme heM hj c hj₀) (s.cubeShift_margin b hme heM hj c hj₀) _

end WilsonLoop

end CoreLean
