module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
public import CoreLean.WilsonLoop.GaugeGroup.ExpChartGenerates
public import CoreLean.WilsonLoop.GaugeGroup.LieDifferential

/-!
# Characters near one — `det π = 1`, `|χ(U) - 1| ≤ (3/5) ‖π(U) - 1‖²`

[WL] `lem:near-one` ("Characters near One") states, for an irreducible unitary representation `π`
of the compact connected simple group `G`, of dimension `n_π` and with the normalised character
`χ`:

* `Tr π_*(Y) = 0` for `Y ∈ 𝔤` (`CoreLean.WilsonLoop.UnitaryRep.trace_complexDifferential`, in
  `GaugeGroup/LieDifferential.lean`);
* `det π(U) = 1` for `U ∈ G`;
* `|χ(U) - 1| ≤ (3/5) h²` if `h = ‖π(U) - 1‖ ≤ 2/n_π` (`eq:near-one`).

This file proves the second and the third claims.  The determinant is `1` on the exponentials,
`det π(e^{iX}) = det e^{dπ(iX)} = e^{Tr dπ(iX)} = 1`, which generate the connected group `G`; this
holds for every continuous unitary representation `π : UnitaryRep G n`, irreducible or not.  The
third claim is `Matrix.norm_trace_sub_card_le` for the special unitary matrix `π(U)`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.det_apply_expChart_eq_one_of_derivedSeries`:
  `det π(e^{iX}) = 1` for `X ∈ 𝔤`, if `𝔤` is perfect.
* `CoreLean.WilsonLoop.UnitaryRep.det_apply_eq_one_of_derivedSeries`,
  `CoreLean.WilsonLoop.UnitaryRep.det_apply_eq_one`: **`det π(g) = 1` for every continuous unitary
  representation `π`** of a compact connected `G` with perfect `𝔤`, for instance a simple one.
* `CoreLean.WilsonLoop.Irrep.det_toHom_eq_one`: **[WL] `lem:near-one`, the second claim**,
  `det π(U) = 1`.
* `CoreLean.WilsonLoop.UnitaryRep.subsingleton_of_le_one`, `Irrep.toHom_eq_one_of_dim_eq_one`:
  a representation of dimension at most one is trivial ([WL], proof of `lem:near-one`: "if
  `n_π = 1`, then `π = det π = 1`").
* `CoreLean.WilsonLoop.Irrep.norm_character_sub_one_le_pi_sq_mul_sq`:
  `|χ(U) - 1| ≤ (π²/18) h²` if `h ≤ 1` and `n_π h < 6`.
* `CoreLean.WilsonLoop.Irrep.norm_character_sub_one_le_sq`: **[WL] `lem:near-one`, the third
  claim** (`eq:near-one`): `|χ(U) - 1| ≤ (3/5) h²` if `h ≤ 2/n_π`.

## Implementation notes

* The norm `h = ‖π(U) - 1‖` is the operator norm (`Matrix.Norms.L2Operator`), as in
  `lem:flat-holonomy`.
* The determinant needs neither irreducibility nor simplicity: only that `Tr dπ = 0`, which holds
  when `𝔤` is perfect, `⁅𝔤, 𝔤⁆ = 𝔤` (the `_of_derivedSeries` statements), and connectedness.
* The bound on `|χ(U) - 1|` is proved with the angle bound `|ω_j| ≤ (π/3) h` instead of [WL]'s
  `1.05 h`, so that the constant is `π²/18 < 3/5` and the condition on `h` is `h ≤ 1`,
  `n_π h < 6` (`Irrep.norm_character_sub_one_le_pi_sq_mul_sq`); [WL]'s statement follows.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:near-one` and its proof, `eq:near-one`,
  `eq:near-one-sum`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace UnitaryRep

variable {n : ℕ} (π : UnitaryRep G n)

/-! ### The determinant -/

/-- **`det π(e^{iX}) = 1` for `X ∈ 𝔤`, if `𝔤` is perfect** ([WL], proof of `lem:near-one`):
`det π(e^{iX}) = det e^{dπ(iX)} = e^{Tr dπ(iX)}` (`Matrix.det_exp`), and `Tr dπ(iX) = 0`
(`UnitaryRep.trace_differentialₗ_of_derivedSeries`). -/
theorem det_apply_expChart_eq_one_of_derivedSeries (hG : G.LieInput)
    (hL : LieAlgebra.derivedSeries ℝ (GaugeGroup.LieSpace hG) 1 = ⊤)
    (X : GaugeGroup.LieSpace hG) :
    (π (GaugeGroup.LieSpace.expChart X) : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  have h := π.apply_expChart_smul hG X 1
  rw [one_smul, one_smul] at h
  rw [h, det_exp, π.trace_differentialₗ_of_derivedSeries hG hL, NormedSpace.exp_zero]

/-- **`det π(g) = 1` for every continuous unitary representation `π`** of a compact connected `G`
with perfect `𝔤` ([WL] `lem:near-one`, for `π` not necessarily irreducible): the determinant is a
homomorphism which is `1` on the exponentials
(`UnitaryRep.det_apply_expChart_eq_one_of_derivedSeries`), and these generate `G`
(`GaugeGroup.LieSpace.monoidHom_ext_expChart`). -/
theorem det_apply_eq_one_of_derivedSeries [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (hL : LieAlgebra.derivedSeries ℝ (GaugeGroup.LieSpace hG) 1 = ⊤)
    (g : G.carrier) : (π g : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  have := GaugeGroup.LieSpace.monoidHom_ext_expChart (hG := hG)
    (f := detMonoidHom.comp ((unitaryGroup (Fin n) ℂ).subtype.comp π.toMonoidHom)) (g := 1)
    fun X ↦ π.det_apply_expChart_eq_one_of_derivedSeries hG hL X
  exact DFunLike.congr_fun this g

/-- **`det π(g) = 1` for every continuous unitary representation `π` of a compact connected
simple `G`** ([WL] `lem:near-one`, the second claim, for `π` not necessarily irreducible). -/
theorem det_apply_eq_one [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (g : G.carrier) : (π g : Matrix (Fin n) (Fin n) ℂ).det = 1 :=
  π.det_apply_eq_one_of_derivedSeries G.lieInput_of_compactSpace
    (hsimple.derivedSeries_one_eq_top _) g

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- `π(U)` is special unitary, if `G` is compact, connected and simple. -/
theorem apply_mem_specialUnitaryGroup (hsimple : G.IsSimple) (U : G.carrier) :
    (π U : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ :=
  mem_specialUnitaryGroup_iff.2 ⟨(π U).2, π.det_apply_eq_one hsimple U⟩

/-- **The representations of dimension at most one are trivial**, `UnitaryRep G n` has one element
for `n ≤ 1` ([WL], proof of `lem:near-one`: "if `n_π = 1`, then `π = det π = 1`"), if `G` is
compact, connected and simple: the only special unitary `1 × 1` matrix is `1`. -/
theorem subsingleton_of_le_one (hsimple : G.IsSimple) (hn : n ≤ 1) :
    Subsingleton (UnitaryRep G n) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  suffices h : ∀ π : UnitaryRep G n, π = 1 from ⟨fun π σ ↦ (h π).trans (h σ).symm⟩
  refine fun π ↦ ContinuousMonoidHom.ext fun U ↦ Subtype.ext ?_
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  have : Unique (Fin n) := uniqueOfSubsingleton i₀
  have hU := π.det_apply_eq_one hsimple U
  rw [det_unique] at hU
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, hU]
  simp

end UnitaryRep

namespace Irrep

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] (π : Irrep G)

/-- **[WL] `lem:near-one`, the second claim**: `det π(U) = 1` for `U ∈ G`, if `G` is compact,
connected and simple.  Irreducibility is not used (`UnitaryRep.det_apply_eq_one`). -/
theorem det_toHom_eq_one (hsimple : G.IsSimple) (U : G.carrier) :
    (π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ).det = 1 :=
  π.toUnitaryRep.det_apply_eq_one hsimple U

/-- `π(U)` is special unitary, if `G` is compact, connected and simple. -/
theorem toHom_mem_specialUnitaryGroup (hsimple : G.IsSimple) (U : G.carrier) :
    (π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) ∈ specialUnitaryGroup (Fin π.dim) ℂ :=
  π.toUnitaryRep.apply_mem_specialUnitaryGroup hsimple U

/-- **A representation of dimension one is trivial** ([WL], proof of `lem:near-one`: "if
`n_π = 1`, then `π = det π = 1`"), if `G` is compact, connected and simple
(`UnitaryRep.subsingleton_of_le_one`). -/
theorem toHom_eq_one_of_dim_eq_one (hsimple : G.IsSimple) (hd : π.dim = 1) (U : G.carrier) :
    π.toHom U = 1 :=
  have := UnitaryRep.subsingleton_of_le_one hsimple hd.le
  DFunLike.congr_fun (Subsingleton.elim π.toUnitaryRep 1) U

/-- **The character near one, with the constant `π²/18`**: if `h = ‖π(U) - 1‖ ≤ 1` and
`n_π h < 6`, then `|χ(U) - 1| ≤ (π²/18) h²`, for `G` compact, connected and simple
(`Matrix.norm_trace_sub_card_le` for the special unitary matrix `π(U)`). -/
theorem norm_character_sub_one_le_pi_sq_mul_sq (hsimple : G.IsSimple) (U : G.carrier)
    (h : ‖(π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤ 1)
    (hn : π.dim * ‖(π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ < 6) :
    ‖π.character U - 1‖ ≤
      Real.pi ^ 2 / 18 * ‖(π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ^ 2 := by
  have hd : (π.dim : ℝ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  have e : π.character U - 1 = (π.dim : ℂ)⁻¹ *
      ((π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace - π.dim) := by
    rw [character, ntr, mul_sub, inv_mul_cancel₀ (mod_cast hd)]
  have hb := Matrix.norm_trace_sub_card_le (π.toHom_mem_specialUnitaryGroup hsimple U) h
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hb
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **[WL] `lem:near-one`, the third claim** (`eq:near-one`): if `h = ‖π(U) - 1‖ ≤ 2/n_π`, then
`|χ(U) - 1| ≤ (3/5) h²`, for `G` compact, connected and simple. -/
theorem norm_character_sub_one_le_sq (hsimple : G.IsSimple) (U : G.carrier)
    (h : ‖(π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤ 2 / π.dim) :
    ‖π.character U - 1‖ ≤ 3 / 5 * ‖(π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ^ 2 := by
  rcases (Nat.one_le_iff_ne_zero.2 π.dim_pos.ne').eq_or_lt with hd | hd
  · rw [character, π.toHom_eq_one_of_dim_eq_one hsimple hd.symm U, OneMemClass.coe_one, ntr,
      trace_one, Fintype.card_fin, inv_mul_cancel₀ (Nat.cast_ne_zero.2 π.dim_pos.ne'), sub_self,
      norm_zero]
    positivity
  have hd2 : (2 : ℝ) ≤ π.dim := by exact_mod_cast hd
  set t := ‖(π.toHom U : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖
  have h1 : t ≤ 1 := h.trans ((div_le_one (by positivity)).2 hd2)
  have hn : π.dim * t < 6 := by
    have := (le_div_iff₀' (by positivity)).1 h
    linarith
  refine (π.norm_character_sub_one_le_pi_sq_mul_sq hsimple U h1 hn).trans ?_
  have : Real.pi ^ 2 / 18 ≤ 3 / 5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  gcongr

end Irrep

end WilsonLoop

end CoreLean
