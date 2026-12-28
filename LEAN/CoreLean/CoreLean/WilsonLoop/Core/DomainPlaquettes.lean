module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BondRegion

/-!
# Small plaquettes on the domains of a sequence

## Main definitions

* `DomainSeq.HasSmallPlaquettesOn` is the plaquette condition of `eq:plaquette-regular`
  on a set of sites at every order.

## Main statements

* `HasSmallPlaquettesOn.isRegularData_averages` gives regularity on smaller domains.
* `HasSmallPlaquettesOn.plaqDev_le_of_subset_Ω_pred` gives the bound one order higher.

## Implementation notes

The set need only contain the blocks used for the averages. The current bound of
`regularFields` is unnecessary.

## References

Core, `def:regular-fields`(i), `lem:two-minimisers`(i), `lem:deviation-test-action`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.DomainSeq

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R e' R' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {X W : Finset (Site S.size)} {U : GField G S.size} {α : ℝ}

/-- The plaquette part of `eq:plaquette-regular` on `X ∩ Ω_j` for all orders `j ≤ k`,
in both orientations. -/
def HasSmallPlaquettesOn (D : DomainSeq S e he R) (X : Finset (Site S.size))
    (U : GField G S.size) (α : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ x μ ν, plaqCorners x μ ν ⊆ X ∩ D.Ω j →
    (plaqDev U (x, μ, ν) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2

namespace HasSmallPlaquettesOn

/-- Restrict the set of sites and the sequence of domains (`lem:two-minimisers`(i)). -/
theorem mono (h : D.HasSmallPlaquettesOn X U α) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hW : W ⊆ X) :
    D'.HasSmallPlaquettesOn W U α :=
  fun j hj _ _ _ hx ↦ h j hj _ _ _ (hx.trans (inter_subset_inter hW (hΩ j)))

/-- It suffices to test the positive plaquettes through the last layer
(`eq:plaquette-regular`). -/
theorem of_mem_Ω {n : ℕ} (hn : D.Ω (n + 1) = ∅) (hα : 0 ≤ α)
    (h : ∀ i ≤ n, ∀ p ∈ plaquettesIn (X ∩ D.Ω i),
      (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) :
    D.HasSmallPlaquettesOn X U α := by
  intro i _ x μ ν hx
  have hi : i ≤ n := by
    by_contra! hlt
    have := D.Ω_anti hlt (mem_inter.1 (hx (mem_plaqCorners_self x μ ν))).2
    exact notMem_empty _ (hn ▸ this)
  exact plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (h i hi) hx

/-- Any extension of a regular field has the plaquette bound on its support
(`def:regular-fields`(i)). -/
theorem of_mem_regularFields {hG : G.LieInput} (hα : 0 ≤ α) {F : SupportField G X}
    (h : F ∈ regularFields D X hG α) (B : GField G S.size) :
    D.HasSmallPlaquettesOn X (F.extend B) α :=
  fun _ hj _ _ _ hx ↦ plaqDev_extend_le_of_mem_regularFields D hG hα h B hj hx

/-- The plaquette bound of a regular restriction (`def:regular-fields`(i)). -/
theorem of_restrict_mem_regularFields {hG : G.LieInput} (hα : 0 ≤ α)
    (h : SupportField.restrict X U ∈ regularFields D X hG α) :
    D.HasSmallPlaquettesOn X U α := by
  simpa only [SupportField.extend_restrict] using of_mem_regularFields hα h U

/-- Passing from `Ω_{i-1}` to units of order `i` costs at most `L²`, including at order zero
(Core, `lem:deviation-test-action`, the sequence of the cube). -/
theorem plaqDev_le_of_subset_Ω_pred (h : D.HasSmallPlaquettesOn X U α) (hα : 0 ≤ α)
    {i : ℕ} (hi : i ≤ S.k) {x : Site S.size} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ X ∩ D.Ω (i - 1)) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ α * (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 := by
  refine (h _ ((Nat.sub_le i 1).trans hi) _ _ _ hx).trans ?_
  cases i with
  | zero =>
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hα (one_le_pow₀ (Nat.one_le_cast.2 S.L_pos))) (sq_nonneg _)
  | succ i =>
    rw [Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul i]
    exact le_of_eq (by ring)

/-- On the two blocks of a layer bond the bound loses at most a factor `L²`
(`lem:layer-bonds`(ii)). -/
theorem plaqLeOnBlocks (h : D.HasSmallPlaquettesOn X U α) (hα : 0 ≤ α)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) (hbX : S.bondCells hi b ⊆ X) :
    S.PlaqLeOnBlocks hi b U (α * (S.L : ℝ) ^ 2) :=
  Scales.plaqLeOnBlocks_iff.2 fun _ _ _ hx ↦ h.plaqDev_le_of_subset_Ω_pred hα hi
    (hx.trans (subset_inter hbX (D.bondCells_subset_Ω_pred hRM hi hb)))

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- Regularity of the averages on a smaller sequence and support
(Core, `lem:two-minimisers`(i)). -/
theorem isRegularData_averages (h : D.HasSmallPlaquettesOn X U α) (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R' * S.L ^ e') (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hWX : W ⊆ X)
    (hW : D'.HasCollar W) (hα : 0 ≤ α) (hc : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L) :
    IsRegularData hr D' W (Data.averages hr U) (2 * ((S.L : ℝ) ^ 2 * α)) :=
  WilsonLoop.isRegularData_averages hr D' hRM hW hα hc (h.mono hΩ hWX)

end HasSmallPlaquettesOn

end CoreLean.WilsonLoop.DomainSeq
