module

public import CoreLean.WilsonLoop.Core.ArgRangedTerms
public import CoreLean.WilsonLoop.Core.LabelBoundarySetting

@[expose] public section

/-!
# The geometry of the boundary terms of a label

Core, `lem:boundary-geometry`, for `prop:boundary-potentials-pairs`: the hypotheses `TermGeometry` on the sets, the layers, and the number of the old boundary and relic terms
hold for the terms of a label. They do not depend on the pair and on the functions of the terms, so they hold at every argument of a step.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators
open Cubes Blocks

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn : n + 1 ≤ C.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw}

/-- **The terms of a label have the geometry of `lem:boundary-geometry`**; only the count (iv) of the near terms is supposed. The terms `τb i` are given by the data `τ i` for the
indices of the sum. -/
theorem Label.termGeometry (ℓ : Label C n) (hL : 15 ≤ C.L) (hR : ∀ i ≤ n + 1, 11 ≤ C.R i)
    (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (ℓ.Z n)) (hΛ : ℓ.Λ n ⊆ D.Ω n)
    {ι : Type*} {T : Finset ι} {τb : ι → BoundaryTerm N D.toSeqDom n (Nat.le_of_succ_le hn)} (τ : ∀ i ∈ T, TermData N D ℓ hn)
    (hτ : ∀ i hi, τb i = (τ i hi).toTerm hL (hR _ le_rfl) hΩ) {near : ι → Prop} (hnear : ∀ i hi, near i → (τ i hi).near) (hfarn : ∀ i hi, ¬ near i → ¬ (τ i hi).near)
    {w : ι → ℝ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ} (hw : ∀ i ∈ T, 0 ≤ w i)
    (hcount : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) i).Idx),
      ∑ t ∈ T.filter near with max (τb t).lay (τb t).idx.1 = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) (τb t).idx.1) (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) i) (τb t).idx.2,
          w t * Real.exp (-((kappaC + 1) * (τb t).idx.size)) ≤ Nc i)
    (hinj : ∀ i ∈ T, ∀ i' ∈ T, ¬ near i → ¬ near i' → (τb i).idx = (τb i').idx → i = i')
    (hfar : ∀ i ∈ T, ¬ near i → w i ≤ B₀) (hB₀ : 0 ≤ B₀) :
    TermGeometry (S := D.toSeqDom) hmw' hC T τb near w (4 * reach C n) Nc B₀ where
  layer i hi x hx := by
    rw [hτ i hi] at hx ⊢
    obtain ⟨y, rfl⟩ := exists_cast_eq D x
    have h0 : y ∈ (τ i hi).dom := Scales.emb_mem_toTorus.1 (DomainSeq.ef_cast_eq_emb D y ▸ hx)
    have h1 := (τ i hi).dom_subset h0
    exact DomainSeq.oldScale_le_topLayer hmw' hC h1
  w_nonneg := hw
  d₀_pos := by
    have := pow_le_reach (C := C) (n := n)
    omega
  ball x z hz hd := ball_subset ℓ hΩ hΛ x z hz hd
  near_dist i hi hn' := by
    rw [hτ i hi]
    exact (τ i hi).near_dist hΩ (hnear i hi hn')
  inner_dist i hi := by
    rw [hτ i hi]
    exact (τ i hi).inner_dist hΩ
  near_count := hcount
  far_size i hi hn' := by
    rw [hτ i hi]
    have h1 := (τ i hi).far_size hR (hfarn i hi hn')
    rw [CubeGrid.linSize_eq_size _ (τ i hi).isConn] at h1
    have h2 : ((τ i hi).toTerm hL (hR _ le_rfl) hΩ).idx.size = _ :=
      CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) (τ i hi).scale) (X := (τ i hi).X) (τ i hi).isConn
    rw [h2]
    exact h1
  far_inj := hinj
  far_w := hfar
  B₀_nonneg := hB₀

end CoreLean.WilsonLoop

end
