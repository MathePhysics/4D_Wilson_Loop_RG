module

public import CoreLean.ProductExp
public import CoreLean.WilsonLoop.FixedVolumeGap.Sheet

/-!
# Products of elements of the sheet

The algebra of the sheets `V_δ`, the connected components of `1` in `π⁻¹{s < δ}`, used in [FV] §4
(upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:226) to show that the current `j = dz` of the
lifted plaquette products vanishes on a three-cell with six unmarked faces.  The square root of
the plaquette weight is a distance to `1` (`√s(V) = |V - 1|/√2` for a unitary `V`, upstream's
`CoreLean.plaquette_norm`), so it is subadditive; hence a product of `k` elements of `V_δ` lies in
`V_{k²δ}`, the product of the connected sets containing `1` being connected.  For small `δ` the
only element of the kernel `Γ` in `V_δ` is `1` (`π` is injective on `V_δ`).  [FV] phrases the same
smallness with a bi-invariant metric ("within one seventh of the separation of distinct centres
from its nearest centre"); here the factor is the `k² = 36` of a product of six factors.

## Main statements

* `CoreLean.WilsonLoop.sqrt_wilsonTerm_mul_le`: `√s(gh) ≤ √s(g) + √s(h)`.
* `CoreLean.GaugeGroup.UniversalCover.inv_mem_sheet`,
  `CoreLean.GaugeGroup.UniversalCover.mul_mem_sheet`: `V_δ⁻¹ = V_δ`, and
  `V_δ V_{δ'} ⊆ V_{(√δ + √δ')²}`.
* `CoreLean.GaugeGroup.UniversalCover.list_prod_mem_sheet`: a product of `k ≥ 1` elements of
  `V_δ` lies in `V_{k²δ}`.
* `CoreLean.GaugeGroup.UniversalCover.exists_eq_zero_of_ι_mem_sheet`: for small `δ`, `γ ∈ Γ` lies
  in `V_δ` only for `γ = 0`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The square root of the plaquette weight is the Hilbert–Schmidt distance to `1`, up to the
factor `1/√2`: `s(V) = |V - 1|²/2` for a unitary `V` (upstream's `CoreLean.plaquette_norm`). -/
theorem sqrt_wilsonTerm_eq [NeZero N] (g : G.carrier) :
    √(wilsonTerm g) = √(1 / 2) * hs (((g : GLN) : Mat) - 1) := by
  rw [wilsonTerm, plaquette_norm (NeZero.pos N) _ (G.unitary g g.2),
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (show 0 ≤ hs _ from Real.sqrt_nonneg _)]

/-- **The square root of the plaquette weight is subadditive**: `√s(gh) ≤ √s(g) + √s(h)`, as
`|gh - 1| ≤ |g - 1| + |h - 1|` for unitary `h`.  For `N = 0` every weight is `1`. -/
theorem sqrt_wilsonTerm_mul_le (g h : G.carrier) :
    √(wilsonTerm (g * h)) ≤ √(wilsonTerm g) + √(wilsonTerm h) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wilsonTerm, ntr]
  have : NeZero N := ⟨hN.ne'⟩
  rw [sqrt_wilsonTerm_eq, sqrt_wilsonTerm_eq, sqrt_wilsonTerm_eq, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have e : ((g * h : G.carrier) : GLN).val - 1 =
      (((g : GLN) : Mat) - 1) * ((h : GLN) : Mat) + (((h : GLN) : Mat) - 1) := by
    simp only [Subgroup.coe_mul, Units.val_mul]
    noncomm_ring
  rw [e]
  refine (hs_add_le _ _).trans (le_of_eq ?_)
  congr 1
  simpa using hs_unitary_mul 1 _ (((g : GLN) : Mat) - 1) (Submonoid.one_mem _) (G.unitary h h.2)

end WilsonLoop

namespace GaugeGroup.UniversalCover

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover) {δ δ' : ℝ}

/-- The sheet `V_δ`, when nonempty, contains `1`. -/
theorem one_mem_sheet_of_mem {h : c.cover.carrier} (hh : h ∈ c.sheet δ) : 1 ∈ c.sheet δ :=
  mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, hh⟩)

/-- A connected set containing `1` over `{s < δ}` lies in the sheet `V_δ`. -/
theorem subset_sheet {s : Set c.cover.carrier} (hs : IsPreconnected s) (h1 : 1 ∈ s)
    (hsub : ∀ h ∈ s, wilsonTerm (c.proj h) < δ) : s ⊆ c.sheet δ :=
  hs.subset_connectedComponentIn h1 hsub

/-- **The sheet is closed under inversion**: inversion fixes `1` and preserves `π⁻¹{s < δ}`
(`wilsonTerm_inv`). -/
theorem inv_mem_sheet {h : c.cover.carrier} (hh : h ∈ c.sheet δ) : h⁻¹ ∈ c.sheet δ := by
  refine c.subset_sheet (isPreconnected_connectedComponentIn.image _ continuous_inv.continuousOn)
    ⟨1, c.one_mem_sheet_of_mem hh, inv_one⟩ ?_ ⟨h, hh, rfl⟩
  rintro _ ⟨k, hk, rfl⟩
  simpa using c.sheet_subset δ hk

@[simp]
theorem inv_mem_sheet_iff {h : c.cover.carrier} : h⁻¹ ∈ c.sheet δ ↔ h ∈ c.sheet δ :=
  ⟨fun hh ↦ by simpa using c.inv_mem_sheet hh, c.inv_mem_sheet⟩

/-- **Products of sheets**: `V_δ V_{δ'} ⊆ V_{(√δ + √δ')²}`.  The product of the two connected
sets containing `1` is connected and contains `1`, and `√s` is subadditive
(`sqrt_wilsonTerm_mul_le`). -/
theorem mul_mem_sheet {h h' : c.cover.carrier} (hh : h ∈ c.sheet δ) (hh' : h' ∈ c.sheet δ') :
    h * h' ∈ c.sheet ((√δ + √δ') ^ 2) := by
  refine c.subset_sheet ((isPreconnected_connectedComponentIn.prod
    isPreconnected_connectedComponentIn).image _ continuous_mul.continuousOn)
    ⟨(1, 1), ⟨c.one_mem_sheet_of_mem hh, c.one_mem_sheet_of_mem hh'⟩, mul_one 1⟩ ?_
    ⟨(h, h'), ⟨hh, hh'⟩, rfl⟩
  rintro _ ⟨⟨k, k'⟩, ⟨hk, hk'⟩, rfl⟩
  have h₁ : wilsonTerm (c.proj k) < δ := c.sheet_subset δ hk
  have h₂ : wilsonTerm (c.proj k') < δ' := c.sheet_subset δ' hk'
  have hlt : √(wilsonTerm (c.proj (k * k'))) < √δ + √δ' := by
    rw [map_mul]
    exact (sqrt_wilsonTerm_mul_le _ _).trans_lt (add_lt_add
      (Real.sqrt_lt_sqrt (wilsonTerm_nonneg _) h₁) (Real.sqrt_lt_sqrt (wilsonTerm_nonneg _) h₂))
  calc wilsonTerm (c.proj (k * k')) = √(wilsonTerm (c.proj (k * k'))) ^ 2 :=
        (Real.sq_sqrt (wilsonTerm_nonneg _)).symm
    _ < (√δ + √δ') ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero

/-- **A product of `k ≥ 1` elements of the sheet `V_δ` lies in `V_{k²δ}`** (`mul_mem_sheet`). -/
theorem list_prod_mem_sheet {l : List c.cover.carrier} (hl : l ≠ [])
    (h : ∀ g ∈ l, g ∈ c.sheet δ) : l.prod ∈ c.sheet (l.length ^ 2 * δ) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons g t ih =>
    have hg := h g List.mem_cons_self
    have hδ : 0 ≤ δ := (wilsonTerm_nonneg _).trans (c.sheet_subset δ hg).le
    rcases eq_or_ne t [] with rfl | ht
    · simpa using hg
    have hm := c.mul_mem_sheet hg (ih ht fun g hg ↦ h g (List.mem_cons_of_mem _ hg))
    rw [Real.sqrt_mul' _ hδ, Real.sqrt_sq (by positivity)] at hm
    rw [List.prod_cons]
    convert hm using 2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linear_combination -(↑t.length + 1) ^ 2 * Real.sq_sqrt hδ

/-- **For small `δ`, the kernel meets the sheet `V_δ` only in `1`**: `π` is injective on `V_δ`
(`exists_injOn_sheet`), and `ι γ` lies over `1`. -/
theorem exists_eq_zero_of_ι_mem_sheet :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ γ : c.Γ, c.ι γ ∈ c.sheet δ → γ = 0 := by
  obtain ⟨δ₀, hδ₀, h⟩ := c.exists_injOn_sheet
  refine ⟨δ₀, hδ₀, fun δ hδ γ hγ ↦ ?_⟩
  have := h δ hδ hγ (c.one_mem_sheet_of_mem hγ) (by rw [proj_ι, map_one])
  rwa [← c.ι_zero, ι_inj] at this

end GaugeGroup.UniversalCover

end CoreLean
