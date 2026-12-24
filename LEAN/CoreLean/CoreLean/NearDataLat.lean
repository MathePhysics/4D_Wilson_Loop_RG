module

public import CoreLean.NearDataGeom

@[expose] public section

/-! # `lem:near-data-differences`: the translations by `a_je_μ` and the sites of `𝖡_c`

* `ef_mul_unit_mem_TL`, `ef_neg_mem_TL`, `ef_add_mem_TL`: the translations `a_je_μ = L^ja₀e_μ` of the fine lattice are
  points of `T^{(j)}`, and so are their negatives and sums (`LatC` is a group);
* `region_site_dist`: the sites of the region `𝖡_c` of a layer bond `c = (J, p, μ)` lie within `(3/2)a_J` of `p`
  (`bond_region_distance`).
* `ef_mul_unit_mem_TL`, `ef_neg_mem_TL`, `ef_add_mem_TL`, `region_site_dist`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge LevelsBridge
  AxialStraightLattice

variable {N : ℕ}

/-- **`a_je_μ ∈ T^{(j)}`.** -/
theorem ef_mul_unit_mem_TL (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) :
    S.ef ((S.L ^ j) • unit (SequenceAverages.N0 S) μ) ∈ S.TL j := by
  intro ν
  have hlt : S.L ^ j < SequenceAverages.N0 S := by
    rw [N0_eq S]
    have h1 : S.L ^ j ≤ S.L ^ (S.mT + S.k) := Nat.pow_le_pow_right S.Lpos (by omega)
    have h2 : 0 < S.L ^ (S.mT + S.k) := pow_pos S.Lpos _
    omega
  show (((((S.L ^ j • unit (SequenceAverages.N0 S) μ) ν).val : ℝ) * eta S.L S.k : ℝ) :
    AddCircle (ellT S.L S.mT)) ∈ _
  by_cases h : ν = μ
  · subst h
    have e : ((S.L ^ j • unit (SequenceAverages.N0 S) ν) ν) = ((S.L ^ j : ℕ) : ZMod (SequenceAverages.N0 S)) := by
      simp [unit, Pi.single_eq_same]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨1, ?_⟩
    unfold sp
    push_cast
    ring_nf
  · have e : ((S.L ^ j • unit (SequenceAverages.N0 S) μ) ν) = 0 := by simp [unit, Pi.single_eq_of_ne h]
    rw [e, ZMod.val_zero]
    exact ⟨0, by simp⟩

theorem ef_neg_mem_TL (S : SeqDom) {j : ℕ} {t : Site (SequenceAverages.N0 S)} (ht : S.ef t ∈ S.TL j) :
    S.ef (-t) ∈ S.TL j := by
  have e : S.ef (-t) = -S.ef t := Lattices.emb_neg S.Lpos (N0_eq S) t
  rw [e]
  intro ν
  have h0 : (0 : AddCircle (ellT S.L S.mT)) ∈ LatC (ellT S.L S.mT) (sp S.L S.k j) := ⟨0, by simp⟩
  have := latC_sub h0 (ht ν)
  simpa using this

theorem ef_add_mem_TL (S : SeqDom) {j : ℕ} {t t' : Site (SequenceAverages.N0 S)} (ht : S.ef t ∈ S.TL j)
    (ht' : S.ef t' ∈ S.TL j) : S.ef (t + t') ∈ S.TL j := by
  have e : S.ef (t + t') = S.ef t + S.ef t' := Lattices.emb_add S.Lpos (N0_eq S) t t'
  rw [e]
  exact fun ν => latC_add (ht ν) (ht' ν)

/-- **The sites of `𝖡_c` lie within `(3/2)a_J` of `p`.** -/
theorem region_site_dist (T : SeqDom) {J : ℕ} (hJ : J ≤ T.k) {p : Tor (ellT T.L T.mT)} (hp : p ∈ T.TL J)
    (μ : Fin 4) : ∀ b ∈ regionBonds T J p μ, dist (T.ef b.2) p ≤ 3 / 2 * sp T.L T.k J ∧
      dist (T.ef (b.2 + unit _ b.1)) p ≤ 3 / 2 * sp T.L T.k J + a0 T := by
  intro b hb
  obtain ⟨x, r₀, r₁, hbx⟩ := hb
  have hlev : levelPoint T J (crd T J p) = p := RetainedGauge.levelPoint_crd T hJ hp
  have h1 := RetainedVariational.bond_region_distance T hJ μ (crd T J p) x r₀ false
  simp only [Bool.false_eq_true, ↓reduceIte, hlev] at h1
  rw [← hbx] at h1
  refine ⟨h1, ?_⟩
  have h2 := WalkFamilies.dist_ef_add_unit (S := T) b.2 b.1
  linarith only [dist_triangle (T.ef (b.2 + unit _ b.1)) (T.ef b.2) p, h1, h2]

end RetainedSmallField
end CoreLean

end
