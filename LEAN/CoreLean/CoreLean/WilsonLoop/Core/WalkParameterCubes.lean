module

public import CoreLean.WalkProductDist

@[expose] public section

/-!
# The cubes of `π_n` which carry the parameters of a walk — `def:parameter-operators`,
`lem:walk-expansion-parameters`(ii)

In the setting of the Core's `def:parameter-operators` (`Continuum Limit Drafts/BALABAN_CORE.tex`,
§12.1), the cubes of the grid `π_n` of side `Ma_n` which are not contained in the centre `Y_c` form
the set `σ₀`, and a walk `ω` has the parameter `s_ω = Π s(Δ)` over the cubes `Δ ∈ σ₀` which meet
`X(ω)` (`eq:parameter-operator`).  Upstream states these as `WalkFamilies.paramCubes`,
`WalkFamilies.walkParam` and `WalkFamilies.YSigma` (`CoreLean/WalkLemmaStatements.lean`), the
cubes being the closed cells `cell (Ma_n) c` at the points `c` of the lattice of spacing `Ma_n`,
and `s_ω` a `finprod`.  This file gives them their basic API.

## Main definitions

* `WalkFamilies.walkParamCubes m n Y_c ω`: the cubes `Δ ∈ σ₀` meeting `X(ω)`, the factors of
  `s_ω`.

## Main statements

* `WalkFamilies.finite_lat_piSide`, `WalkFamilies.finite_paramCubes`: the grid `π_n` has finitely
  many cubes (its side `L^{m+n}η` is a multiple of the fine spacing `η`).
* `WalkFamilies.walkParam_eq_prod_cubes`, `WalkFamilies.walkParam_ne_zero_iff`,
  `WalkFamilies.norm_walkParam`: `s_ω` is the finite product of the `s(Δ)`, `Δ` meeting `X(ω)`;
  it vanishes iff one of them does.
* `WalkFamilies.norm_walkParam_le_prod_max`: `|s_ω| ≤ Π_{Δ ∈ σ₀} max(1, |s(Δ)|)` for every walk.
* `WalkFamilies.walkParam_one`: `s_ω = 1` at the parameters `1` (`lem:walk-expansion-parameters`
  (iii)).
* `WalkFamilies.RWalk.X_subset_YSigma`: `lem:walk-expansion-parameters`(ii), the support: if `s`
  vanishes on the cubes of `σ₀ \ σ`, then every walk with `s_ω ≠ 0` has `X(ω) ⊆ Y(σ)`.

## Implementation notes

The cells `cell a c = {z | |z - c|_∞ ≤ a/2}` are closed, so that two of them may share boundary
points; `s_ω` takes every cell containing a point of `X(ω)`.  The support statement uses only that
the cells of the lattice cover the torus (`Lattices.cells_cover`).

## References

* Core, `def:parameter-operators`(i),(iii), `eq:parameter-operator`,
  `lem:walk-expansion-parameters`(ii),(iii).
-/

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-! ### The cubes of `π_n` -/

/-- The side `Ma_n = L^m a_n` of the cubes of `π_n` is `L^{m+n}` times the fine spacing `η`. -/
theorem piSide_eq_sp (m n : ℕ) :
    piSide (S := S) m n = ((S.L ^ (m + n) : ℕ) : ℝ) * sp S.L S.k 0 := by
  simp only [piSide, RetainedSmallField.gridSide, sp, pow_zero, one_mul, pow_add]
  push_cast
  ring

theorem piSide_pos (m n : ℕ) : 0 < piSide (S := S) m n := by
  rw [piSide_eq_sp]
  have := Lattices.sp_pos (k := S.k) S.Lpos 0
  have : (0 : ℝ) < ((S.L ^ (m + n) : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
  positivity

/-- **The grid `π_n` has finitely many cubes**: its centres lie in the fine lattice `T^{(0)}`. -/
theorem finite_lat_piSide (m n : ℕ) : (Lat (ellT S.L S.mT) (piSide (S := S) m n)).Finite :=
  (S.finite_TL (Nat.zero_le _)).subset (lat_subset (piSide_eq_sp m n))

/-- **`σ₀` is finite.** -/
theorem finite_paramCubes (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) :
    (paramCubes (S := S) m n Yc).Finite :=
  (finite_lat_piSide m n).subset fun _ hc ↦ hc.1

/-! ### The parameter of a walk -/

/-- **The cubes of `σ₀` which meet `X(ω)`** (`eq:parameter-operator`): the cubes `Δ` of `π_n` not
contained in the centre `Y_c` with a site of `X(ω)` in `Δ`; their parameters are the factors of
`s_ω`. -/
def walkParamCubes (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (ω : RWalk hD RW) :
    Set (Tor (ellT S.L S.mT)) :=
  {c | c ∈ paramCubes (S := S) m n Yc ∧ ∃ x ∈ ω.X, S.ef x ∈ cell (piSide (S := S) m n) c}

theorem walkParamCubes_subset (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (ω : RWalk hD RW) :
    walkParamCubes m n Yc ω ⊆ paramCubes (S := S) m n Yc :=
  fun _ hc ↦ hc.1

theorem finite_walkParamCubes (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (ω : RWalk hD RW) :
    (walkParamCubes m n Yc ω).Finite :=
  (finite_paramCubes m n Yc).subset (walkParamCubes_subset m n Yc ω)

theorem walkParam_eq_finprod (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT)))
    (s : Tor (ellT S.L S.mT) → ℂ) (ω : RWalk hD RW) :
    walkParam m n Yc s ω = ∏ᶠ c ∈ walkParamCubes m n Yc ω, s c :=
  rfl

/-- **`s_ω` is a finite product**: `s_ω = Π_{Δ ∈ σ₀, Δ ∩ X(ω) ≠ ∅} s(Δ)`. -/
theorem walkParam_eq_prod_cubes (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT)))
    (s : Tor (ellT S.L S.mT) → ℂ) (ω : RWalk hD RW) :
    walkParam m n Yc s ω = ∏ c ∈ (finite_walkParamCubes m n Yc ω).toFinset, s c :=
  finprod_mem_eq_finite_toFinset_prod _ _

/-- `|s_ω| = Π_{Δ ∈ σ₀, Δ ∩ X(ω) ≠ ∅} |s(Δ)|`. -/
theorem norm_walkParam (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT)))
    (s : Tor (ellT S.L S.mT) → ℂ) (ω : RWalk hD RW) :
    ‖walkParam m n Yc s ω‖ = ∏ c ∈ (finite_walkParamCubes m n Yc ω).toFinset, ‖s c‖ := by
  rw [walkParam_eq_prod_cubes, norm_prod]

/-- **`|s_ω|` is bounded uniformly in the walk**: `|s_ω| ≤ Π_{Δ ∈ σ₀} max(1, |s(Δ)|)`, `σ₀` being
finite. -/
theorem norm_walkParam_le_prod_max (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT)))
    (s : Tor (ellT S.L S.mT) → ℂ) (ω : RWalk hD RW) :
    ‖walkParam m n Yc s ω‖ ≤ ∏ c ∈ (finite_paramCubes m n Yc).toFinset, max 1 ‖s c‖ := by
  rw [norm_walkParam]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ le_max_right _ _).trans
    (Finset.prod_le_prod_of_subset_of_one_le₀
      (Set.Finite.toFinset_subset_toFinset.2 (walkParamCubes_subset m n Yc ω))
      (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) fun _ _ _ ↦ le_max_left _ _)

/-- **`s_ω ≠ 0` iff the parameter of every cube of `σ₀` meeting `X(ω)` is nonzero.** -/
theorem walkParam_ne_zero_iff {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))}
    {s : Tor (ellT S.L S.mT) → ℂ} {ω : RWalk hD RW} :
    walkParam m n Yc s ω ≠ 0 ↔ ∀ c ∈ walkParamCubes m n Yc ω, s c ≠ 0 := by
  rw [walkParam_eq_prod_cubes, Finset.prod_ne_zero_iff]
  simp only [Set.Finite.mem_toFinset]

/-- **At the parameters `1`, every walk has the parameter `1`** (Core,
`lem:walk-expansion-parameters`(iii)). -/
@[simp]
theorem walkParam_one (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (ω : RWalk hD RW) :
    walkParam m n Yc (fun _ ↦ 1) ω = 1 :=
  finprod_mem_one _

/-! ### The support: `lem:walk-expansion-parameters`(ii) -/

/-- **A term with a nonvanishing parameter lies in `Y(σ)`** (Core,
`lem:walk-expansion-parameters`(ii), first sentence): if `s` vanishes on the cubes of `σ₀` outside
`σ` and `s_ω ≠ 0`, then `X(ω) ⊆ Y(σ)`.  Every site of `X(ω)` lies in a cube of `π_n`; that cube is
contained in the centre, or it belongs to `σ₀` and meets `X(ω)`, so that `s(Δ) ≠ 0` and `Δ ∈ σ`. -/
theorem RWalk.X_subset_YSigma {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))}
    {s : Tor (ellT S.L S.mT) → ℂ} {ω : RWalk hD RW}
    (hσ : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) (hω : walkParam m n Yc s ω ≠ 0) :
    ω.X ⊆ YSigma (S := S) m n Yc σ := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := cells_cover (piSide_pos (S := S) m n) (S.ef x)
  change S.ef x ∈ Yc ∪ ⋃ c ∈ σ, cell (piSide (S := S) m n) c
  by_cases hY : cell (piSide (S := S) m n) c ⊆ Yc
  · exact Or.inl (hY hxc)
  have hpc : c ∈ paramCubes (S := S) m n Yc := ⟨hc, hY⟩
  have hcσ : c ∈ σ := by
    by_contra h
    exact walkParam_ne_zero_iff.1 hω c ⟨hpc, x, hx, hxc⟩ (hσ c hpc h)
  exact Or.inr (Set.mem_biUnion hcσ hxc)

end CoreLean.WalkFamilies
