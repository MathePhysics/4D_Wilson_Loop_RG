module

public import CoreLean.WilsonLoop.FixedVolumeGap.SheetMul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Matrix.HermitianExp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Matrix.TracePower
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The preimage of `{s < δ}` is the union of the translates of the sheet

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:226) assigns to every unmarked
plaquette `p` the element `z_p ∈ Γ` nearest to its lifted product.  With the sheets of
`CoreLean.GaugeGroup.UniversalCover.sheet`, this is the statement that every `h ∈ G̃` over
`{s < δ}` lies on a translate `γ V_δ`, `γ ∈ Γ`, for small `δ`
(`UniversalCover.exists_ι_inv_mul_mem_sheet`); for small `δ` the translate is unique
(`UniversalCover.exists_eq_of_mem_sheet`).

The reason is that `{s < δ}` is connected for small `δ`: every `g ∈ G` near `1` is `g = e^{iA}`
with `A ∈ 𝔤`, `‖A‖ < π` (Core `lem:logarithm`(ii), `GaugeGroup.IsLogRadius`), and along the
one-parameter subgroup `t ↦ e^{itA}`, `t ∈ [0, 1]`, the plaquette weight
`s(e^{itA}) = N⁻¹ Σ_k (1 - cos(t λ_k))` increases (`re_ntr_exp_I_smul_le`, `λ_k` the eigenvalues
of `A`, `|λ_k| ≤ π`); so `g` is joined to `1` inside `{s ≤ s(g)}`
(`GaugeGroup.exists_joinedIn_wilsonTerm_le`).  Lifting the path to the cover from `h`
(`IsCoveringMap.exists_path_lifts`) ends at some `ι γ` over `1`, and `(ι γ)⁻¹` times the lifted
path joins `(ι γ)⁻¹ h` to `1` over `{s < δ}`.

## Main statements

* `CoreLean.WilsonLoop.re_ntr_exp_I_smul_le`: `Re tr e^{iX} ≤ Re tr e^{itX}` for Hermitian `X`,
  `‖X‖ ≤ π`, `|t| ≤ 1`.
* `CoreLean.GaugeGroup.exists_joinedIn_wilsonTerm_le`: in a compact gauge group, every `g` with
  small `s(g)` is joined to `1` inside `{s ≤ s(g)}`.
* `CoreLean.GaugeGroup.UniversalCover.exists_ι_inv_mul_mem_sheet`: for small `δ`, every `h ∈ G̃`
  with `s(π h) < δ` lies on a translate `ι(γ) V_δ`.
-/

@[expose] public section

noncomputable section

open NormedSpace Topology Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The real part of the normalised trace of `e^{zX}`, `X` Hermitian, in terms of the
eigenvalues. -/
theorem re_ntr_exp_smul {X : Mat} (hX : X.IsHermitian) (z : ℂ) :
    (ntr (exp (z • X))).re = (N : ℝ)⁻¹ * ∑ k, (Complex.exp (z * hX.eigenvalues k)).re := by
  rw [ntr, hX.trace_exp_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]

/-- **The plaquette weight increases along a one-parameter subgroup**: for a Hermitian `X` with
`‖X‖ ≤ π` and `|t| ≤ 1`, `Re tr e^{iX} ≤ Re tr e^{itX}`.  With the eigenvalues `λ_k` of `X`,
`|λ_k| ≤ π`, the two sides are `N⁻¹ Σ_k cos λ_k` and `N⁻¹ Σ_k cos(t λ_k)`, and `cos` decreases
in `|λ|` on `[0, π]`. -/
theorem re_ntr_exp_I_smul_le {X : Mat} (hX : X.IsHermitian) (hXn : ‖X‖ ≤ Real.pi) {t : ℝ}
    (ht : |t| ≤ 1) :
    (ntr (exp (Complex.I • X))).re ≤ (ntr (exp ((Complex.I * t) • X))).re := by
  rw [re_ntr_exp_smul hX, re_ntr_exp_smul hX]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hk := (hX.abs_eigenvalues_le_l2_opNorm k).trans hXn
  have e (θ : ℝ) : (Complex.exp (θ * Complex.I)).re = Real.cos θ :=
    Complex.exp_ofReal_mul_I_re θ
  rw [show Complex.I * (hX.eigenvalues k : ℂ) = ((hX.eigenvalues k : ℝ) : ℂ) * Complex.I by ring,
    show Complex.I * (t : ℂ) * (hX.eigenvalues k : ℂ) = ((t * hX.eigenvalues k : ℝ) : ℂ) *
      Complex.I by push_cast; ring, e, e, ← Real.cos_abs (hX.eigenvalues k),
    ← Real.cos_abs (t * _)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hk ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

end WilsonLoop

namespace GaugeGroup

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The sets `{s < δ}` are path connected near `1`** ([FV] §4, fv:226, for the nearest centre
of an unmarked plaquette): in a compact gauge group, every `g` with `s(g) < δ₀` is joined to `1`
inside `{s ≤ s(g)}`, by the one-parameter subgroup `t ↦ e^{i(1 - t)A}` with `g = e^{iA}`,
`A ∈ 𝔤`, `‖A‖ < π` (Core `lem:logarithm`(ii)), along which `s` decreases
(`re_ntr_exp_I_smul_le`). -/
theorem exists_joinedIn_wilsonTerm_le [CompactSpace G.carrier] :
    ∃ δ₀ > 0, ∀ g : G.carrier, wilsonTerm g < δ₀ →
      JoinedIn {h | wilsonTerm h ≤ wilsonTerm g} g 1 := by
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  have hU : {g : G.carrier | ‖((g : GLN) : Mat) - 1‖ < r} ∈ 𝓝 1 := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    simpa using hr.pos
  obtain ⟨δ₀, hδ₀, hsub⟩ := exists_wilsonTerm_lt_subset hU
  refine ⟨δ₀, hδ₀, fun g hg ↦ ?_⟩
  obtain ⟨A, hA, hπ, hexp, -, -⟩ := hr.chart g g.2 (hsub hg).le
  -- the one-parameter subgroup from `g` to `1`
  let f : ℝ → G.carrier := fun t ↦ ⟨expU ((Complex.I * (1 - t : ℝ)) • A), hA.2 (1 - t)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_expU.comp ?_) _
    fun_prop
  have hf0 : f 0 = g := Subtype.ext (Units.ext (by simp [f, hexp]))
  have hf1 : f 1 = 1 := Subtype.ext (Units.ext (by simp [f]))
  refine ⟨⟨⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩, hf0, hf1⟩, fun t ↦ ?_⟩
  change wilsonTerm (f t) ≤ wilsonTerm g
  simp only [wilsonTerm, f, expU_val, ← hexp]
  refine sub_le_sub_left (re_ntr_exp_I_smul_le hA.1 hπ.le ?_) _
  rw [abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

namespace UniversalCover

variable (c : G.UniversalCover)

/-- The gauge group is compact, as the image of its compact cover. -/
theorem compactSpace (c : G.UniversalCover) : CompactSpace G.carrier :=
  isCompact_univ_iff.1 (by
    rw [← c.surjective_proj.range_eq]
    exact isCompact_range c.continuous_proj)

/-- **Every element of the cover over `{s < δ}` lies on a translate `ι(γ) V_δ` of the sheet**,
for small `δ` ([FV] §4, fv:226: `z_p`, the centre nearest to the lifted product of an unmarked
plaquette).  The projection `g = π h` is joined to `1` inside `{s ≤ s(g)}`
(`GaugeGroup.exists_joinedIn_wilsonTerm_le`); lifting the path from `h`
(`IsCoveringMap.exists_path_lifts`) ends at some `ι γ` over `1`, and `(ι γ)⁻¹` times the lifted
path joins `(ι γ)⁻¹ h` to `1` over `{s < δ}`. -/
theorem exists_ι_inv_mul_mem_sheet :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ h : c.cover.carrier, wilsonTerm (c.proj h) < δ →
      ∃ γ : c.Γ, (c.ι γ)⁻¹ * h ∈ c.sheet δ := by
  have := c.compactSpace
  obtain ⟨δ₀, hδ₀, hjoin⟩ := exists_joinedIn_wilsonTerm_le (G := G)
  refine ⟨δ₀, hδ₀, fun δ hδ h hh ↦ ?_⟩
  obtain ⟨p, hp⟩ := hjoin _ (hh.trans_le hδ)
  obtain ⟨Γ', hΓ', hΓ'0⟩ := c.isCoveringMap_proj.exists_path_lifts p.toContinuousMap h
    (by simp)
  have hproj (t) : c.proj (Γ' t) = p t := congrFun hΓ' t
  obtain ⟨γ, hγ⟩ := c.exists_ι_eq_iff.2 ((hproj 1).trans p.target)
  refine ⟨γ, c.subset_sheet ((isPreconnected_range Γ'.continuous).image
    (fun k ↦ (c.ι γ)⁻¹ * k) (by fun_prop)) ⟨Γ' 1, ⟨1, rfl⟩, by simp [hγ]⟩ ?_
    ⟨h, ⟨0, hΓ'0⟩, rfl⟩⟩
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [map_mul, map_inv, proj_ι, inv_one, one_mul, hproj]
  exact (hp t).trans_lt hh

end UniversalCover

end GaugeGroup

end CoreLean
