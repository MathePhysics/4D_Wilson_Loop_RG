module

public import CoreLean.WilsonLoop.Core.DataKernelBounds
import CoreLean.WilsonLoop.Core.DataKernelComparison
import CoreLean.WilsonLoop.Core.LocalCubeWide
import CoreLean.WilsonLoop.Core.TwoRunScalarGalerkin

/-!
# The data defect of two runs

## Main definitions

* `HasDataDefectBound`: the two data inverses differ by `C L^{-β min(j, j')} ℓ^{-4} e^{-δd/27}`.

## Main statements

* `HasDataKernelBounds.hasDataDefectBound` sums the kernel bounds of a local shift.
* `exists_hasDataKernelBounds_of_le_four` gives the kernel bounds on the local cubes with the
  scalar Galerkin estimate inserted.
* `exists_hasDataDefectBound` is the bound of the data defect on the same cubes.

## Implementation notes

The smallness threshold and the largest rate precede the exponent `β`, as in Supplement
`def:two-local-sequences`. The constant depends on both the exponent and the rate.

## References

Supplement `prop:data-operators`(iii), `eq:data-defect-core`, `eq:data-identity-core`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds
  SmallFieldBlocks WalkLocal WilsonLoop Real

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace Lattices.SeqDom.IsLocalShift

/-- Supplement `eq:data-defect-core` for a local shift: the difference of the two data inverses at
the data `y`, `z` of run A, in operator norm on matrices. -/
def HasDataDefectBound (s : S.IsLocalShift) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 s.fine)) (D : Set (Site (SequenceAverages.N0 s.fine)))
    (δ β C : ℝ) : Prop :=
  ∀ y ∈ BD S s.dir, ∀ z ∈ BD S s.dir, ∀ u v, s.fine.ef u = S.ef y → s.fine.ef v = S.ef z →
    ∀ Z : Mat,
    ‖blockSiteInverse hG s.fine D U (Pi.single v Z) u -
      blockSiteInverse hG S s.dir (firstAverage (fun _ ↦ True) logM U) (Pi.single z Z) y‖ ≤
    C * (S.L : ℝ) ^ (-β * (min (S.toDomSeq.sc y) (S.toDomSeq.sc z) : ℕ)) /
      sp S.L S.k (S.toDomSeq.sc y) ^ 4 * exp (-(δ / 27 * S.dF y z)) * ‖Z‖

variable {s : S.IsLocalShift} {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set (Site (SequenceAverages.N0 s.fine))} {δ β B₀ F : ℝ}

open Classical in
/-- Run B's retained data on its first domain are the retained data of run A, if its Dirichlet
domain is wide (Supplement `prop:data-operators`(ii)). -/
theorem dataSites_filter_eq (s : S.IsLocalShift) {D : Set (Site (SequenceAverages.N0 s.fine))}
    (hD : WideDom s.fine D) :
    (dataSites s.fine D).filter (· ∈ s.E) = dataSites S s.dir := by
  ext x
  refine Finset.mem_filter.trans ⟨fun ⟨hx, hE⟩ ↦ ?_, fun hx ↦
    ⟨s.dataSites_subset hD hx, ((mem_dataSites_iff s.sub).mp hx).2⟩⟩
  refine (mem_dataSites_iff s.sub).mpr ⟨?_, hE⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_ | j, hj, hΓ⟩ :=
    s.fine.mem_BF.mp ((s.fine.mem_detB_iff w).mp (BD_sub s.fine D hw))
  · exact absurd hE hΓ.2
  · rw [s.fine_Γ_succ] at hΓ
    exact S.mem_BF.mpr ⟨j, Nat.le_of_succ_le_succ hj, hΓ.1⟩

/-- Supplement `prop:data-operators`(iii): the sum of the two products of kernels gives
`eq:data-defect-core`, if the separation of the sequence satisfies the two width conditions of
`eq:data-operator-conditions`. -/
theorem HasDataKernelBounds.hasDataDefectBound (h : s.HasDataKernelBounds hG U D δ β B₀ F)
    (hD : WideDom s.fine D) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hB : 0 < B₀) (hF : 0 < F)
    (hr : S.toContSeq.r1 (1 / 3) (δ / 81) ≤ S.toContSeq.RM)
    (hw : 2 ^ 10 * log S.L ≤ δ * S.toContSeq.RM) :
    s.HasDataDefectBound hG U D δ β (dataDefectConstant S.L N δ β B₀ F) := by
  classical
  intro y hy z hz u v hu hv Z
  obtain ⟨H, E, T', Δ, K, C, P, bounds, hentry⟩ := h y hy z hz
  have hsep (w) (hw : w ∉ s.E) (y) (hy : y ∈ S.Ω 1) :
      S.toContSeq.RM * sp S.L S.k 0 < dist y w := by
    have hk : 0 < S.k := by
      by_contra hk
      rw [S.Ω_top 1 (by omega)] at hy
      exact hy
    rw [dist_comm]
    exact (s.sep hk ⟨w, hw⟩ ⟨y, hy⟩).trans_le (setDist_le hw hy)
  have hb (x) (hx : x ∈ dataSites s.fine D) : x ∈ Lattices.T S.L (S.k + 1) S.mT 0 := by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    exact s.fine.ef_mem_TL0 w
  exact (hentry u v hu hv Z).trans (mul_le_mul_of_nonneg_right
    (data_defect_sum_le_sites S s.E hsep hδ hβ.1 hβ.2 hB hF hr hw
      (fun _ ↦ (mem_dataSites_iff s.sub).mp) hb (s.dataSites_filter_eq hD)
      (Finset.mem_image_of_mem _ hy) (Finset.mem_image_of_mem _ hz) bounds) (norm_nonneg Z))

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

variable [CompactSpace G.carrier]

/-- Supplement `prop:data-operators`(ii), (iii), before summation, on the local cubes with the
enlargements `b ≤ 4` of Core `def:walk-cubes`(ii). The constant `B₀` of one run precedes the
exponent and the rate. The coefficient `F` is that of `eq:scalar-galerkin-bound`. -/
theorem exists_hasDataKernelBounds_of_le_four (hG : G.LieInput) (L : ℕ) (hodd : Odd L)
    (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ B₀ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < B₀ ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ F : ℝ, 0 < F ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasDataKernelBounds hG U D δ β B₀ F := by
  obtain ⟨m₁, e₁, d₁, a₁, r₁, ha₁, hr₁, h₁⟩ := exists_scalarGalerkin_bound_of_le_four hG L hodd hL
  obtain ⟨m₂, e₂, d₂, a₂, r₂, B₀, ha₂, hr₂, hB, h₂⟩ := exists_hasDataKernelBounds hG L hodd hL
  refine ⟨max m₁ m₂, max e₁ e₂, max d₁ d₂, min a₁ a₂, min r₁ r₂, B₀, lt_min ha₁ ha₂,
    ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans hr₁.2⟩, hB, fun β hβ δ hδ ↦ ?_⟩
  obtain ⟨F, hF, h₁⟩ := h₁ β hβ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have h₂ := h₂ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ β hβ F hF
  refine ⟨F, hF, ?_⟩
  intro S hS s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hu hv hb
  exact h₂.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
    S hS s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hu hv
    (h₁.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (min_le_left _ _)
      S hS s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hu hv hb).retained

/-- Supplement `eq:data-defect-core` on the local cubes with the enlargements `b ≤ 4` of Core
`def:walk-cubes`(ii), at every exponent below one and every rate up to a common one. -/
theorem exists_hasDataDefectBound (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁, ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasDataDefectBound hG U D δ β C := by
  obtain ⟨m₀, e₀, d₀, α, δ₁, B₀, hα, hδ₁, hB, h⟩ :=
    exists_hasDataKernelBounds_of_le_four hG L hodd hL
  refine ⟨m₀, max e₀ 2, d₀, α, δ₁, hα, hδ₁, fun β hβ δ hδ ↦ ?_⟩
  obtain ⟨F, hF, h⟩ := h β hβ δ hδ
  refine ⟨dataDefectConstant L N δ β B₀ F,
    dataDefectConstant_pos (by omega) hδ.1 hB hF, ?_⟩
  intro S hS s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hu hv hb
  have hk := h.mono le_rfl (le_max_left _ _) le_rfl le_rfl
    S hS s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hu hv hb
  obtain ⟨⟨_, hΩ, hB'⟩, -⟩ := onLocalCubes_isSmallNear G L (by omega) α δ
    S hS s e m b hme heM j hj hj₀ c U (Nat.zero_le _) ((le_max_right _ _).trans he)
    (Nat.zero_le _) hT hw hl hu hv
  subst hS
  have hRM := cubeSpec_RM S hme heM hj c (b := b)
  exact hk.hasDataDefectBound (hΩ ▸ hB'.wide) ⟨hδ.1, hδ.2.trans hδ₁.2⟩ hβ hB hF
    (((le_max_right _ _).trans hw).trans_eq hRM.symm)
    (hl.trans_eq (congrArg (δ * ·) hRM.symm))

end WilsonLoop

end CoreLean
