module

public import CoreLean.SequenceIndex
public import CoreLean.WilsonLoop.Lattice.ConfigCast

@[expose] public section

/-!
# Additions to upstream's lattices of the continuum torus

Lemmas in upstream's namespaces `CoreLean.Lattices` (`CoreLean/LatticesTorus.lean`,
`CoreLean/SequencesTorus.lean`) and `CoreLean.SequenceIndex` (`CoreLean/SequenceIndex.lean`)
which upstream does not state and which our bridges to upstream's sequences of domains
(`Core/SeqDomBridge.lean`) and layer bonds (`Core/LayerBondBridge.lean`) use.  They are kept
together so that they can be offered upstream.  The file depends on our folder only through
`Lattice/ConfigCast.lean` (the transport `CoreLean.Site.cast` of a site along an equality of
sizes), itself an addition to upstream's namespaces.

## Main results

* `CoreLean.Lattices.le_setDist`: a lower bound of the distances of the points of two nonempty
  sets bounds their distance `setDist`.
* `CoreLean.Lattices.sp_eq_natCast_mul_eta`, `CoreLean.Lattices.natCast_pow_mul_sp`: the spacings
  `a_j = L^j a₀` as natural multiples of `a₀` and of each other (Core, `def:lattices`).
* `CoreLean.Lattices.emb_cast`: the point of the torus of a site does not move under
  `CoreLean.Site.cast`.
* `CoreLean.Lattices.setDist_le_of_mem_closure`,
  `CoreLean.Lattices.mem_closure_compl_of_not_subset`: the distance of two sets is at most the
  distance of points of their closures, and a point of a cell outside a union of cells of the same
  lattice lies in the closure of its complement.
* `CoreLean.Lattices.coe_val_mul_eta`: the coordinate `u a₀` of a residue `u` modulo `N` is
  `t a₀` for any integer representative `t` of `u`.
* `CoreLean.SequenceIndex.step_eq_single`: upstream's step `a_j e_μ` is `Pi.single μ a_j`.
-/

noncomputable section

namespace CoreLean

open Lattices

namespace Lattices

variable {p : ℝ}

/-- A lower bound of the distances of the points of two nonempty sets bounds their distance
`setDist`. -/
theorem le_setDist {A B : Set (Tor p)} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) : d ≤ setDist A B := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  refine le_csInf ⟨_, x, hx, y, hy, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- The spacing `a_j = L^j a₀` as a natural multiple of `a₀`. -/
theorem sp_eq_natCast_mul_eta (L k j : ℕ) : sp L k j = ((L ^ j : ℕ) : ℝ) * eta L k := by
  rw [sp, Nat.cast_pow]

/-- `L^a a_j = a_{a + j}`: the additive form of upstream's `CoreLean.Lattices.sp_sub`. -/
theorem natCast_pow_mul_sp (L k a j : ℕ) : ((L ^ a : ℕ) : ℝ) * sp L k j = sp L k (a + j) := by
  rw [sp, sp, Nat.cast_pow, pow_add, mul_assoc]

/-- The point of the torus of a site does not change under the transport of the site along an
equality of sizes. -/
theorem emb_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N') (L k m : ℕ) (x : Site N) :
    emb L k m (x.cast h) = emb L k m x := by
  subst h
  rfl

/-- The coordinate `u a₀` of the torus of a residue `u` modulo `N = ℓ_𝕋 / a₀` is `t a₀` for any
integer representative `t` of `u`. -/
theorem coe_val_mul_eta {N L k m : ℕ} [NeZero N] (hL : 0 < L) (hN : N = 2 * L ^ (m + k))
    {u : ZMod N} {t : ℤ} (ht : (t : ZMod N) = u) :
    (((u.val : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) =
      (((t : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul]
  have e : (u.val : ℝ) - t = ((u.val - t : ℤ) : ℝ) := by push_cast; ring
  rw [e, coe_mul_eq_zero_iff (eta_pos hL) (ellT_eq_N hL hN), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ht, ZMod.natCast_zmod_val, sub_self]

/-- **The distance of two sets is at most the distance of points of their closures**: for `x` in
the closure of `A` and `y ∈ B`, `setDist A B ≤ dist x y` (compare `Metric.infDist_closure`). -/
theorem setDist_le_of_mem_closure {A B : Set (Tor p)} {x y : Tor p} (hx : x ∈ closure A)
    (hy : y ∈ B) : setDist A B ≤ dist x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha, hax⟩ := Metric.mem_closure_iff.1 hx ε hε
  have h1 := setDist_le (A := A) ha hy
  have h2 := dist_triangle a x y
  rw [dist_comm] at hax
  linarith

/-- **A point of a cell outside a union of cells is a limit of points of the complement**: if the
closed cube of side `s` centred at a point `c` of `Lat p s` does not lie in a union `Y` of such
cubes, every point `x` of it lies in the closure of `Yᶜ`: the points of the segment from `x` to `c`
other than `x` lie in the interior of the cube of `c`, which meets no other cube of the lattice.
With `setDist_le_of_mem_closure` this gives upstream's
`CoreLean.RetainedSmallField.setDist_le_of_not_cell` (in `CoreLean/RetainedPairSpaceLayers.lean`,
a file which does not build at upstream `e1ddd5e`), which should become a corollary of these two
lemmas once it builds; the argument is upstream's. -/
theorem mem_closure_compl_of_not_subset {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M)
    (hp : p = M * s) {C : Set (Tor p)} (hC : C ⊆ Lat p s) {c x : Tor p} (hc : c ∈ Lat p s)
    (hcY : ¬ cell s c ⊆ ⋃ c' ∈ C, cell s c') (hx : x ∈ cell s c) :
    x ∈ closure (⋃ c' ∈ C, cell s c')ᶜ := by
  have hcC : c ∉ C := fun h ↦ hcY (Set.subset_biUnion_of_mem (u := fun c ↦ cell s c) h)
  have hw : ∀ ν, ∃ w : ℝ, ((w : ℝ) : AddCircle p) = (x - c) ν ∧ |w| ≤ s / 2 := fun ν ↦ by
    obtain ⟨w, hw, hwn⟩ := exists_rep ((x - c) ν)
    exact ⟨w, hw.symm, hwn ▸ (coord_le _ ν).trans (mem_cell.1 hx)⟩
  choose w hw hws using hw
  -- the points `q t = c + (1 - t)(x - c)` of the segment from `x` to `c`
  let q : ℝ → Tor p := fun t ↦ c + fun ν ↦ (((1 - t) * w ν : ℝ) : AddCircle p)
  have hqc (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : ‖q t - c‖ < s / 2 := by
    simp only [q, add_sub_cancel_left]
    refine (pi_norm_lt_iff (by positivity)).2 fun ν ↦ (norm_coe_le _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
    have := hws ν
    have := abs_nonneg (w ν)
    nlinarith
  have hqY (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : q t ∉ ⋃ c' ∈ C, cell s c' := fun hmem ↦ by
    obtain ⟨c', hc', hqc'⟩ := Set.mem_iUnion₂.1 hmem
    have h1 := cells_inter hs hM hp (hC hc') hc (fun h ↦ hcC (h ▸ hc')) hqc'
      (mem_cell.2 (hqc t ht0 ht1).le)
    linarith [h1.2, hqc t ht0 ht1]
  have hqx (t : ℝ) (ht0 : 0 ≤ t) : dist (q t) x ≤ t * (s / 2) := by
    rw [dist_eq_norm]
    have e : q t - x = fun ν ↦ ((-(t * w ν) : ℝ) : AddCircle p) := by
      funext ν
      have h1 : (q t - x) ν = (((1 - t) * w ν : ℝ) : AddCircle p) - (x - c) ν := by
        simp only [q, Pi.sub_apply, Pi.add_apply]
        abel
      rw [h1, ← hw ν, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ (norm_coe_le _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (hws ν) ht0
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ⟨q (min 1 (ε / s)), hqY _ (by positivity)
    (min_le_left _ _), ?_⟩
  have h1 : min 1 (ε / s) * (s / 2) ≤ ε / s * (s / 2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have h2 : ε / s * (s / 2) = ε / 2 := by field_simp
  rw [dist_comm]
  linarith [hqx (min 1 (ε / s)) (by positivity)]

end Lattices

namespace SequenceIndex

/-- Upstream's step `a_j e_μ` is `Pi.single μ a_j`. -/
theorem step_eq_single (S : SeqDom) (j : ℕ) (μ : Fin 4) :
    step S j μ = Pi.single μ ((sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  funext ν
  simp [step, Pi.single_apply]

end SequenceIndex

end CoreLean
