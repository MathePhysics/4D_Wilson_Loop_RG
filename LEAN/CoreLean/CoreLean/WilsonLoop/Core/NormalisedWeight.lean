module

public import CoreLean.WilsonLoop.Core.SmallOldComponents
public import CoreLean.WilsonLoop.Proof.PlaquetteTest
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.SmoothStep

/-!
# The weight of the plaquettes of the normalised weight of the box

The weight of the box of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:normalised-weight`, `def:box-weight`) carries the action `A(ζ_X, U)` with the plaquette `p`
weighted by `ζ_X(p) = θ(dist_∞(p, X^c)/(M R_n a_n))`, for a fixed smooth step `θ` from `0` on
`[0, 3/2]` to `1` on `[5/2, ∞)`.  This file defines the distance of a plaquette to a set of sites,
the cut-off weight `p ↦ θ(dist_∞(p, D^c)/u)` of a set `D` of sites for an arbitrary profile `θ` and
unit `u` (the Core forms the same weight again with `Z''_{h+1}` and the unit `a_h` in
`prop:wilson-terms`), and the Core's `θ` and `ζ_X`.  The action weighted by `ζ_X` is
`CoreLean.WilsonLoop.plaquetteAction` (`Lattice/WeightedAction.lean`).

## Main definitions

* `CoreLean.WilsonLoop.plaqInfDinf p S`: the `ℓ^∞`-distance from the corners of the plaquette `p`
  to the set `S` of sites.
* `CoreLean.WilsonLoop.plaqCutoff θ D u p`: `θ(dist_∞(p, D^c)/u)`, and `1` if `D` is the whole
  lattice.
* `CoreLean.WilsonLoop.boxWeightStep`: `θ`, the smooth step `Real.smoothStep (3/2) (5/2)`.
* `CoreLean.WilsonLoop.Label.boxActionWeight`: `ζ_X`.

## Main statements

* `exists_plaqInfDinf_eq`: the distance from a plaquette to a nonempty set is attained.
* `plaqCutoff_mem_Icc`, `plaqCutoff_eq_zero_of_dinf_le`, `plaqCutoff_eq_one_of_forall_le`: the
  cut-off weight lies in `[0, 1]`, vanishes at the plaquettes with a corner close to the
  complement, and is one at the plaquettes far from it.
* `Label.boxActionWeight_mem_Icc`, `Label.boxActionWeight_eq_zero_of_dinf_le`,
  `Label.boxActionWeight_eq_one_of_forall_le`: the same for `ζ_X`, with the distances
  `3/2 M R_n a_n` and `5/2 M R_n a_n`.

## Implementation notes

* **The distance of a plaquette.**  The Core's `dist_∞(p, X^c)` is the distance of the square `p`
  to the complement of `X` in the continuum torus; here it is the least `ℓ^∞`-distance, in units of
  `a₀`, from a corner of `p` to a site of `T^{(0)}` outside `X` (`plaqInfDinf`).  The two differ by
  at most one lattice unit `a₀`, against the unit `M R_n a_n` of the profile.
* **The whole lattice.**  The distance to the empty set is `⊤`, and the weight is then `1`, the
  limit of `θ` at `∞`.
* `θ` is defined on `ℝ`, the Core's on `[0, ∞)`; only its values on `[0, ∞)` enter.

## References

* Core, `sec:normalised-weight`, `def:box-weight`, `prop:wilson-terms`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### The distance of a plaquette to a set -/

section Plaquette

variable {n : ℕ}

/-- **The `ℓ^∞`-distance from a plaquette to a set of sites**: the least distance from a corner of
the plaquette `p = (x, μ, ν)` to a site of `S` (`⊤` for the empty set). -/
def plaqInfDinf (p : Site n × Fin 4 × Fin 4) (S : Finset (Site n)) : ℕ∞ :=
  (plaqCorners p.1 p.2.1 p.2.2).inf fun c ↦ infDinf c S

theorem le_plaqInfDinf_iff {p : Site n × Fin 4 × Fin 4} {S : Finset (Site n)} {d : ℕ∞} :
    d ≤ plaqInfDinf p S ↔ ∀ c ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ S, d ≤ dinf c y := by
  simp only [plaqInfDinf, Finset.le_inf_iff, le_infDinf_iff]

/-- **The distance from a plaquette to a nonempty set is attained**, at a corner and a site of
the set. -/
theorem exists_plaqInfDinf_eq (p : Site n × Fin 4 × Fin 4) {S : Finset (Site n)}
    (hS : S.Nonempty) :
    ∃ c ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ y ∈ S, plaqInfDinf p S = dinf c y := by
  obtain ⟨c, hc, hcd⟩ := Finset.exists_mem_eq_inf (plaqCorners p.1 p.2.1 p.2.2)
    ⟨p.1, mem_plaqCorners_self _ _ _⟩ fun c ↦ infDinf c S
  obtain ⟨y, hy, hyd⟩ := exists_infDinf_eq c hS
  exact ⟨c, hc, y, hy, hcd.trans hyd⟩

theorem plaqInfDinf_le {p : Site n × Fin 4 × Fin 4} {S : Finset (Site n)} {c y : Site n}
    (hc : c ∈ plaqCorners p.1 p.2.1 p.2.2) (hy : y ∈ S) : plaqInfDinf p S ≤ dinf c y :=
  (Finset.inf_le hc).trans (infDinf_le hy)

/-- **The cut-off weight of a set `D` of sites** with the profile `θ` and the unit `u` (Core,
`sec:normalised-weight`: `ζ_X(p) = θ(dist_∞(p, X^c)/(M R_n a_n))`): `θ(dist_∞(p, D^c)/u)`, and
`1` if `D` contains every site. -/
def plaqCutoff [NeZero n] (θ : ℝ → ℝ) (D : Finset (Site n)) (u : ℝ)
    (p : Site n × Fin 4 × Fin 4) : ℝ :=
  ENat.recTopCoe 1 (fun d : ℕ ↦ θ (d / u)) (plaqInfDinf p Dᶜ)

variable [NeZero n] {θ : ℝ → ℝ} {D : Finset (Site n)} {u : ℝ} {p : Site n × Fin 4 × Fin 4}

theorem plaqCutoff_of_eq_coe {d : ℕ} (h : plaqInfDinf p Dᶜ = d) : plaqCutoff θ D u p = θ (d / u) :=
  by simp [plaqCutoff, h]

theorem plaqCutoff_of_eq_top (h : plaqInfDinf p Dᶜ = ⊤) : plaqCutoff θ D u p = 1 := by
  simp [plaqCutoff, h]

/-- The cut-off weight lies in `[0, 1]` if the profile does. -/
theorem plaqCutoff_mem_Icc (hθ : ∀ t, θ t ∈ Set.Icc (0 : ℝ) 1) :
    plaqCutoff θ D u p ∈ Set.Icc (0 : ℝ) 1 := by
  cases h : plaqInfDinf p Dᶜ using ENat.recTopCoe with
  | top => simp [plaqCutoff_of_eq_top h]
  | coe d => exact plaqCutoff_of_eq_coe h ▸ hθ _

/-- **The cut-off weight vanishes at a plaquette with a corner within `a u` of a site off `D`**, if
the profile vanishes on `(-∞, a]`. -/
theorem plaqCutoff_eq_zero_of_dinf_le {a : ℝ} (hθ : ∀ t ≤ a, θ t = 0) (hu : 0 < u) {c y : Site n}
    (hc : c ∈ plaqCorners p.1 p.2.1 p.2.2) (hy : y ∉ D) (h : (dinf c y : ℝ) ≤ a * u) :
    plaqCutoff θ D u p = 0 := by
  have hle := plaqInfDinf_le hc (Finset.mem_compl.2 hy)
  cases hp : plaqInfDinf p Dᶜ using ENat.recTopCoe with
  | top => simp [hp] at hle
  | coe d =>
    rw [plaqCutoff_of_eq_coe hp]
    refine hθ _ ((div_le_iff₀ hu).2 (le_trans ?_ h))
    rw [hp] at hle
    exact_mod_cast hle

/-- **The cut-off weight is one at a plaquette whose corners are at least `b u` from the sites off
`D`**, if the profile is one on `[b, ∞)`. -/
theorem plaqCutoff_eq_one_of_forall_le {b : ℝ} (hθ : ∀ t, b ≤ t → θ t = 1) (hu : 0 < u)
    (h : ∀ c ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∉ D, b * u ≤ dinf c y) :
    plaqCutoff θ D u p = 1 := by
  cases hp : plaqInfDinf p Dᶜ using ENat.recTopCoe with
  | top => exact plaqCutoff_of_eq_top hp
  | coe d =>
    rw [plaqCutoff_of_eq_coe hp]
    refine hθ _ ((le_div_iff₀ hu).2 ?_)
    rcases (Dᶜ).eq_empty_or_nonempty with hD | hD
    · simp [plaqInfDinf, hD] at hp
    obtain ⟨c, hc, y, hy, hcy⟩ := exists_plaqInfDinf_eq p hD
    rw [hcy, Nat.cast_inj] at hp
    exact hp ▸ h c hc y (Finset.mem_compl.1 hy)

end Plaquette

/-! ### The weight `ζ_X` of the box -/

/-- **The profile `θ` of the normalised weight** (Core, `sec:normalised-weight`): a `C^∞` function
with values in `[0, 1]` which vanishes on `[0, 3/2]` and equals one on `[5/2, ∞)`.  The Core fixes
some such function "once and for all"; this is the smooth step `Real.smoothStep (3/2) (5/2)`. -/
def boxWeightStep : ℝ → ℝ := Real.smoothStep (3 / 2) (5 / 2)

theorem boxWeightStep_mem_Icc (t : ℝ) : boxWeightStep t ∈ Set.Icc (0 : ℝ) 1 :=
  Real.smoothStep_mem_Icc _ _ t

theorem boxWeightStep_eq_zero_of_le {t : ℝ} (ht : t ≤ 3 / 2) : boxWeightStep t = 0 :=
  Real.smoothStep_eq_zero_of_le (by norm_num) ht

theorem boxWeightStep_eq_one_of_le {t : ℝ} (ht : 5 / 2 ≤ t) : boxWeightStep t = 1 :=
  Real.smoothStep_eq_one_of_le (by norm_num) ht

/-- `θ` is `C^∞`. -/
theorem contDiff_boxWeightStep {k : ℕ∞} : ContDiff ℝ k boxWeightStep :=
  Real.contDiff_smoothStep _ _

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The weight `ζ_X` of the plaquettes** (Core, `sec:normalised-weight`):
`ζ_X(p) = θ(dist_∞(p, X^c)/(M R_n a_n))` for a plaquette `p` of `T^{(0)}`, the distance in units
of `a₀` (`plaqCutoff`); it vanishes at the plaquettes not in `X`. -/
def boxActionWeight (X : Finset (C.pi n ℓ.ord_le).Idx) (p : Site C.size × Fin 4 × Fin 4) : ℝ :=
  plaqCutoff boxWeightStep ((C.pi n ℓ.ord_le).unionSites X) ((C.M * C.R n * C.L ^ n : ℕ) : ℝ) p

variable {ℓ} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The unit `M R_n L^n` of `ζ_X` (the length `M R_n a_n` in units of `a₀`) is positive. -/
theorem boxActionWeight_unit_pos : (0 : ℝ) < (C.M * C.R n * C.L ^ n : ℕ) :=
  Nat.cast_pos.2 (C.one_le_M_mul_R_mul_pow n)

theorem boxActionWeight_mem_Icc (p : Site C.size × Fin 4 × Fin 4) :
    ℓ.boxActionWeight X p ∈ Set.Icc (0 : ℝ) 1 :=
  plaqCutoff_mem_Icc boxWeightStep_mem_Icc

/-- **`ζ_X` vanishes at the plaquettes with a corner within `3/2 M R_n a_n` of a site off `X`**, in
particular at the plaquettes not in `X`. -/
theorem boxActionWeight_eq_zero_of_dinf_le {p : Site C.size × Fin 4 × Fin 4}
    {c y : Site C.size} (hc : c ∈ plaqCorners p.1 p.2.1 p.2.2)
    (hy : y ∉ (C.pi n ℓ.ord_le).unionSites X)
    (h : (dinf c y : ℝ) ≤ 3 / 2 * (C.M * C.R n * C.L ^ n : ℕ)) :
    ℓ.boxActionWeight X p = 0 :=
  plaqCutoff_eq_zero_of_dinf_le (fun _ ↦ boxWeightStep_eq_zero_of_le)
    boxActionWeight_unit_pos hc hy h

/-- **`ζ_X` is one at the plaquettes whose corners are at least `5/2 M R_n a_n` from the sites off
`X`.** -/
theorem boxActionWeight_eq_one_of_forall_le {p : Site C.size × Fin 4 × Fin 4}
    (h : ∀ c ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X,
      5 / 2 * (C.M * C.R n * C.L ^ n : ℕ) ≤ (dinf c y : ℝ)) :
    ℓ.boxActionWeight X p = 1 :=
  plaqCutoff_eq_one_of_forall_le (fun _ ↦ boxWeightStep_eq_one_of_le)
    boxActionWeight_unit_pos h

end Label

end WilsonLoop

end CoreLean
