module

public import CoreLean.P3B14b
public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.RetainedSupportInner
public import CoreLean.RetainedUnitFormTrivialReblock
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# The inner domain of a support

## Main statements

* `gridDirichlet_inner` supplies the grid hypothesis for the Dirichlet problem on
  the inner domain.
* `retained_support_inner_wide_of_collar` gives width using the collar at any
  separation `R₂'` with `27 + 5 R₁ ≤ R₂' L`.
* `six_of_mem_nearD_retainedSupportInner`: near the inner domain the support determines
  the six plaquettes of every bond, and so the current.
* `CubeTestParams.retainedSupportWideCollar_freeSeq` and
  `CubeTestParams.isWide_retainedSupportInner_freeSeq`: the collar of `Z` and the width of
  its inner domain for the minimal sequence with free data.
* `CubeTestParams.trivLandau_retainedSupportInner_freeSeq`: the Dirichlet operators of
  `thm:landau-operators` on this inner domain at the trivial pair.

## Implementation notes

Apply upstream's `retained_support_inner_grid` at the new block size. Reblocking
preserves the underlying torus and the fine spacing. The two statements on `Z` read the
collar from `CubeTestParams.freeSeqSupport` once, for the users who only have the set `Z`.

## References

Core, `def:support`, `thm:support`, `thm:landau-operators`, `sec:free-data`,
`lem:free-hessian`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Lattices LatticePaths RetainedUnit WalkLocal RetainedVariational

/-- At block size `L^m` the inner domain is already a union of cells of the walk grid
(Core `def:support`, `thm:landau-operators`). -/
theorem gridDirichlet_inner (S : SeqDom) (m R₁ : ℕ) (hm : m ≤ S.mM)
    (W : Set (Tor (ellT S.L S.mT))) :
    let T := retainedBaseReblock S m hm (retained_base_cells hm)
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R),
      WalkBridge.GridDirichlet T hM hR (retainedSupportInner S m R₁ W) := by
  intro T hM hR
  have hR' : 12 * T.L ≤ (retainedBaseReblock T T.mM le_rfl (retained_base_cells le_rfl)).R := by
    change 12 * T.L ≤ T.R * T.L ^ (T.mM - T.mM)
    simpa using hR
  refine gridDirichlet_reblock T T.mM le_rfl le_rfl le_rfl _ (Or.inr ?_) hM hR'
  have he : ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0 =
      (S.L : ℝ) ^ m * SequenceAverages.a0 S := by
    simp [T, retainedBaseReblock, sp, SequenceAverages.a0]
  rw [he]
  exact retained_support_inner_grid S m R₁ W

open SequenceAverages Set

/-- **Width of the inner domain from a strict collar** (Core `def:support`,
`thm:support`). In upstream's `retained_support_inner_wide` it suffices that
`R₂' L ≥ 27 + 5 R₁`. In units of the block side, reserve `21 + 5 R₁` for the
distance to the exterior, one for the cell and at most five for the neighbourhood
of `Ω₁`. This allows the strict collar at `R₂ - 1` in `lem:free-hessian`. -/
theorem retained_support_inner_wide_of_collar (S : SeqDom) (m R₁ R₂' : ℕ)
    (hm : 1 ≤ m) (hR : 27 + 5 * R₁ ≤ R₂' * S.L) (W : Set (Tor (ellT S.L S.mT)))
    (hW : RetainedSupportWideCollar S m R₂' W) :
    S.IsWide (retainedSupportInner S m R₁ W) := by
  let a := sp S.L S.k m
  have ha : 0 < a := sp_pos S.Lpos m
  have hR' : 27 + 5 * (R₁ : ℝ) ≤ R₂' * (S.L : ℝ) := by exact_mod_cast hR
  have hsize : (21 + 5 * (R₁ : ℝ)) * a + a + 5 * sp S.L S.k 1 ≤
      (R₂' : ℝ) * S.L ^ m * sp S.L S.k 1 := calc
    _ ≤ (27 + 5 * (R₁ : ℝ)) * a := by
      have hsp : sp S.L S.k 1 ≤ a := S.sp_mono hm
      linarith only [hsp]
    _ ≤ ((R₂' : ℝ) * S.L) * a := mul_le_mul_of_nonneg_right hR' ha.le
    _ = _ := by simp only [a, sp, pow_one]; ring
  right
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨c, hc, hxc⟩ := cells_cover ha x
  have hfar (z) (hz : z ∈ cell a c) (u) (hu : u ∉ W) :
      (21 + 5 * (R₁ : ℝ)) * a < dist z u := by
    have ht := dist_triangle4 u z x y
    rw [dist_comm u z] at ht
    linarith only [hsize, hW u hu y hy, ht, RetainedSmallField.cell_dist_le S hz hxc, hxy]
  refine mem_iUnion₂.mpr ⟨c, ⟨hc, ?_, fun z hz u hu ↦ (hfar z hz u hu).le⟩, hxc⟩
  intro z hz
  by_contra hn
  have h := hfar z hz z hn
  rw [dist_self] at h
  exact (not_lt_of_ge (by positivity)) h

/-- **The plaquettes of the bonds near the inner domain** (Core `def:support`): on the
sites within one step of the inner domain, the six plaquettes of every bond are in the
support, since the inner domain is at a distance of at least `21` steps from the complement. -/
theorem six_of_mem_nearD_retainedSupportInner (S : SeqDom) (m R₁ : ℕ)
    (W : Set (Tor (ellT S.L S.mT))) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SFBounds.nearD S (S.ef ⁻¹' retainedSupportInner S m R₁ W)) (i : Fin 4) :
    SupportCont.Six (PlaqIn (S.ef ⁻¹' W)) i x := by
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hy
  obtain ⟨hcube, hyc⟩ := Set.mem_iUnion.mp hc
  have ha := a0_pos S
  have hlarge : 21 * a0 S ≤ (21 + 5 * (R₁ : ℝ)) * ((S.L : ℝ) ^ m * a0 S) :=
    mul_le_mul (by simp) (le_mul_of_one_le_left ha.le
      (one_le_pow₀ (by exact_mod_cast S.Lpos))) ha.le (by positivity)
  have hdist : dist (S.ef x) (S.ef y) ≤ a0 S := by
    rw [WalkFamilies.dist_ef_le_dinf]
    change _ * a0 S ≤ _
    exact mul_le_of_le_one_left ha.le (by exact_mod_cast hxy)
  have hmem (z) (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) : S.ef z ∈ W := by
    by_contra hn
    have hfar := hcube.2.2 _ hyc (S.ef z) hn
    rw [dist_comm] at hfar
    linarith only [hfar, hlarge, hdist, hz, ha, dist_triangle (S.ef z) (S.ef x) (S.ef y)]
  have hplaq (ν : Fin 4) (z) (hz : z ∈ ({x, x - unit _ ν} : Finset _)) :
      PlaqIn (S.ef ⁻¹' W) ν i z := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := RetainedGauge.current_stencil_in_ball (S := S) x i ν hz
    exact ⟨hmem _ h₀, hmem _ h₁, hmem _ h₂, hmem _ h₃⟩
  exact fun ν _ ↦ ⟨hplaq ν _ (by simp), hplaq ν _ (by simp)⟩

namespace CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} (P : CubeTestParams C G) {n : ℕ}
  {hn : n ≤ C.k} {Z : Finset (Site C.size)} {m R₂ : ℕ}

/-- **The collar of `Z`** (Core `def:support`(i), `sec:free-data`): for the minimal sequence
with free data and any block size `L^m` with `(R₂ + 1) L^m ≤ M_c`, the complement of `Z` is
at a distance greater than `R₂ L^m a₁` from `Ω₁`. -/
theorem retainedSupportWideCollar_freeSeq (hM₁ : 0 < P.M₁)
    (hMc : (R₂ + 1) * C.L ^ m ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂)
    (hZ : (C.pi n hn).IsUnion Z) :
    RetainedSupportWideCollar (P.freeSeq n hn Z).toSeqDom m R₂ (C.toScales.toTorus Z) := by
  have hm : m ≤ C.mT + C.k := by
    have := le_of_mul_pow_le_pow (by have := C.three_le_L; omega) (Nat.succ_pos R₂) hMc
    have := P.heMc
    omega
  exact (P.freeSeqSupport (heM₁ := hm) (Nat.succ_pos R₂) hM₁ hMc hM₂
    hZ).retainedSupportWideCollar (Nat.lt_succ_self R₂)

/-- **The inner domain of `Z` is wide** (Core `def:support`, `thm:support`) under the
relation `27 + 5 R₁ ≤ R₂ L` between the setback and the collar. -/
theorem isWide_retainedSupportInner_freeSeq {R₁ : ℕ} (hm : 1 ≤ m)
    (hR : 27 + 5 * R₁ ≤ R₂ * C.L) (hM₁ : 0 < P.M₁)
    (hMc : (R₂ + 1) * C.L ^ m ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂)
    (hZ : (C.pi n hn).IsUnion Z) :
    (P.freeSeq n hn Z).toSeqDom.IsWide
      (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z)) :=
  retained_support_inner_wide_of_collar (P.freeSeq n hn Z).toSeqDom m R₁ R₂ hm hR _
    (P.retainedSupportWideCollar_freeSeq hM₁ hMc hM₂ hZ)

/-- **The Landau operators on the inner domain of `Z` at the trivial pair** (Core
`thm:landau-operators`, `sec:free-data`): the conclusion of the theorem, formed at the block size
`L^m`, for the inner domain of the minimal sequence with free data. -/
theorem trivLandau_retainedSupportInner_freeSeq [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {M₀ R₀ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem P.hG C.L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv)
    {R₁ : ℕ} (hm : 1 ≤ m) (hM : M₀ ≤ C.L ^ m) (hR : 27 + 5 * R₁ ≤ R₂ * C.L) (hM₁ : 0 < P.M₁)
    (hMc : (R₂ + 1) * C.L ^ m ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂)
    (hR₀ : R₀ * C.L ^ m ≤ 27 * C.L ^ P.eMc) (hϱ : ϱb ≤ ((27 * C.L ^ P.eMc : ℕ) : ℝ))
    (h10 : 10 * C.L ^ m < C.L ^ C.mT) (hZ : (C.pi n hn).IsUnion Z) :
    TrivLandau P.hG (P.freeSeq n hn Z).toSeqDom
      (retainedSupportInner (P.freeSeq n hn Z).toSeqDom m R₁ (C.toScales.toTorus Z)) :=
  have hme : m ≤ P.eMc :=
    le_of_mul_pow_le_pow (by have := C.three_le_L; omega) (Nat.succ_pos R₂) hMc
  trivial_landau_reblock P.hG hT (P.freeSeq n hn Z).toSeqDom m hme rfl hM hR₀ hϱ h10 _
    (P.isWide_retainedSupportInner_freeSeq hm hR hM₁ hMc hM₂ hZ)
    (gridDirichlet_inner (P.freeSeq n hn Z).toSeqDom m R₁ hme _)

end CubeTestParams

end CoreLean.WilsonLoop
