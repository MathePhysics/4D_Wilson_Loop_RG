import CoreLean.WilsonLoop.GaugeGroup.Logarithm
import CoreLean.WilsonLoop.GaugeGroup.Representation
import CoreLean.WilsonLoop.Lattice.AxialGauge
import CoreLean.WilsonLoop.Proof.LogBound

/-!
# The holonomy of a nearly flat field — [WL] `lem:flat-holonomy`

Let `U` be a gauge field on the periodic lattice, `B` a box of side `D` smaller than the period,
and `C` a closed path of `P` bonds of `B`.  If every plaquette of `B` is within `t` of `1` and
`s = 3DPt ≤ min (1/10, log (1 + r_G))`, then for every irreducible unitary representation `π`
with the character `χ`, `‖π(U(C)) - 1‖ ≤ 1.06 c_π s` and `|χ(U(C)) - 1| ≤ 1.06 c_π s`
([WL] `lem:flat-holonomy`).  The lemma holds under the weaker hypothesis
`s ≤ min (1/10, r_G)`, since `log (1 + r_G) ≤ r_G`.

The proof is that of [WL].  In the axial gauge of `B`
(`CoreLean.WilsonLoop.LatticeBox.axialGauge`) every bond of `B` is within `3Dt` of `1`, so the
holonomy `U^γ(C)`, which is conjugate to `U(C)`, is within `s ≤ r_G` of `1`.  Its logarithm is
`e^{iX}` with `X ∈ 𝔤` (`CoreLean.GaugeGroup.IsLogRadius`), and `‖X‖ ≤ 1.06 s` because
`‖e^{iX} - 1‖ ≤ s ≤ e^s - 1` (`eq:log-bound`,
`CoreLean.WilsonLoop.norm_le_of_norm_exp_I_smul_sub_one_le`).
Finally `‖π(e^{iX}) - 1‖ ≤ c_π ‖X‖` (`eq:representation-constant`).

## Main statements

* `CoreLean.WilsonLoop.LatticeBox.exists_conj_hol_eq_expU`: `U(C)` is conjugate in `G` to
  `e^{iX}` with `X ∈ 𝔤` and `‖X‖ ≤ 1.06 s`.
* `CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le`: `‖π(U(C)) - 1‖ ≤ 1.06 c_π s`.
* `CoreLean.WilsonLoop.LatticeBox.norm_character_hol_sub_one_le`: `|χ(U(C)) - 1| ≤ 1.06 c_π s`.
* `CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le_of_le_log`,
  `CoreLean.WilsonLoop.LatticeBox.norm_character_hol_sub_one_le_of_le_log`: the same, with the
  hypothesis `s ≤ min (1/10, log (1 + r_G))` of [WL].

## Implementation notes

* The plaquettes of `B` are those with their four corners in `B`
  (`CoreLean.LatticePaths.PlaqBound U B.sites t`), and the bonds of `C` are bonds of `B` in the
  sense of `CoreLean.WilsonLoop.LatticeBox.IsBond`.  For `D < n - 1` these are the plaquettes
  and bonds of the cube `{0, …, D}⁴` placed at the corner.  For `D = n - 1` the sites of `B`
  fill a period, and `PlaqBound` also constrains the plaquettes which close the period; the
  hypothesis is then stronger than the reading "the plaquettes of the cube".  Upstream's strip
  bound (`CoreLean.LatticePaths.strip`) is stated with this hypothesis.
* The number `r_G` of [WL] is any `r` with `CoreLean.GaugeGroup.IsLogRadius G r`; [WL] also
  asks `r_G ≤ 1/10`, which the proof does not use.  The main statements ask
  `s ≤ min (1/10, r_G)`, which `s ≤ min (1/10, log (1 + r_G))` implies.
* The bound on the bonds of the axial gauge is `3Dt` rather than `(1 + t)^{3D} - 1`
  (`eq:axial-bond`), and the bound on `U^γ(C)` is `s` rather than `e^s - 1`: by the two-factor
  bound `‖W₁W₂ - 1‖ ≤ ‖W₁ - 1‖ + ‖W₂ - 1‖` for unitaries (upstream's
  `CoreLean.LatticePaths.norm_mul_sub_one_le`), products of unitaries deviate additively.  No
  Baker–Campbell–Hausdorff expansion is needed: the logarithm is taken once, of the product
  `U^γ(C)`.  The statement keeps the constants of [WL].
* [WL] states the lemma for `d = 4`, the dimension of the lattice `Site n` of `CoreLean`.  The
  argument gives `(d - 1) D` in the place of `3D` in dimension `d`.
* The constant `c_π` rests on the two sorried statements of
  `CoreLean.WilsonLoop.GaugeGroup.Representation` (the existence and boundedness of the
  differential of `π`).

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:flat-holonomy`,
  `eq:axial-bond`, `eq:product-deviation`, `eq:log-bound`, `eq:representation-constant`.
-/

open Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LatticeBox

variable (B : LatticeBox n)

/-- [WL] `lem:flat-holonomy`, the first half of the proof: if the plaquettes of the box are
within `t` of `1` and `s = 3DPt ≤ min (1/10, r_G)`, the holonomy `U(C)` of a closed path `C` of
`P` bonds of the box is conjugate in `G` to `e^{iX}` with `X ∈ 𝔤` and `‖X‖ ≤ 1.06 s`.  The
conjugating element is `U(γ_x)`, and `e^{iX}` is the holonomy `U^γ(C)` in the axial gauge. -/
theorem exists_conj_hol_eq_expU {r : ℝ} (hr : G.IsLogRadius r) {U : GField G n} {t : ℝ}
    (hU : PlaqBound U.toConfig B.sites t) {x : Site n} {C : List (Bond n)}
    (hC : IsPathFromTo x C x) (hCB : ∀ b ∈ C, B.IsBond b)
    (hs : 3 * B.side * C.length * t ≤ min (1 / 10) r) :
    ∃ g : G.carrier, ∃ X ∈ G.lie, ‖X‖ ≤ 1.06 * (3 * B.side * C.length * t) ∧
      ((g * U.hol C * g⁻¹ : G.carrier) : GLN) = expU (I • X) := by
  set s := 3 * B.side * C.length * t with hs_def
  by_cases hne : C = []
  · subst hne
    refine ⟨1, 0, G.zero_mem_lie, by simp [s], ?_⟩
    simp
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil C hne
  have ht := B.nonneg_of_plaqBound hU (B.one_le_side_of_isBond (hCB b hb))
  have hs0 : 0 ≤ s := by positivity
  -- the holonomy in the axial gauge is within `s ≤ r` of `1`
  set W := (B.axialGauge U • U).hol C
  have hW : ‖((W : GLN) : Mat) - 1‖ ≤ s :=
    (B.norm_axialGauge_smul_hol_sub_one_le hU hCB).trans_eq (by rw [hs_def]; ring)
  obtain ⟨A, hA, hAπ, hexp, -, -⟩ := hr.chart W W.2 (hW.trans (hs.trans (min_le_right _ _)))
  -- its logarithm is small: `‖e^{iA} - 1‖ ≤ s ≤ e^s - 1`
  have hAs : ‖A‖ ≤ 1.06 * s := by
    refine norm_le_of_norm_exp_I_smul_sub_one_le hA.1 hAπ.le hs0 (hs.trans (min_le_left _ _)) ?_
    rw [hexp]
    exact hW.trans (by linarith [Real.add_one_le_exp s])
  refine ⟨U.hol (B.axialPath x), A, hA, hAs, ?_⟩
  rw [← B.axialGauge_smul_hol U hC]
  ext1
  rw [expU_val, hexp]

/-- [WL] `lem:flat-holonomy`, first inequality, with the hypothesis `s ≤ min (1/10, r_G)`: if
the plaquettes of a box `B` of side `D` are within `t` of `1`, and `C` is a closed path of `P`
bonds of `B` with `s = 3DPt ≤ min (1/10, r_G)`, then `‖π(U(C)) - 1‖ ≤ 1.06 c_π s` for every
irreducible unitary representation `π`. -/
theorem norm_toHom_hol_sub_one_le [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    {U : GField G n} {t : ℝ} (hU : PlaqBound U.toConfig B.sites t) {x : Site n}
    {C : List (Bond n)} (hC : IsPathFromTo x C x) (hCB : ∀ b ∈ C, B.IsBond b)
    (hs : 3 * B.side * C.length * t ≤ min (1 / 10) r) (π : Irrep G) :
    ‖(π.toHom (U.hol C) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      1.06 * π.repConst * (3 * B.side * C.length * t) := by
  obtain ⟨g, X, hX, hXs, hconj⟩ := B.exists_conj_hol_eq_expU hr hU hC hCB hs
  have e : g * U.hol C * g⁻¹ = ⟨expU (I • X), by simpa using hX.2 1⟩ := Subtype.ext hconj
  rw [← π.norm_toHom_conj_sub_one g, e]
  calc _ ≤ π.repConst * ‖X‖ := π.norm_toHom_expU_sub_one_le hX
    _ ≤ π.repConst * (1.06 * (3 * B.side * C.length * t)) :=
        mul_le_mul_of_nonneg_left hXs π.repConst_nonneg
    _ = _ := by ring

/-- [WL] `lem:flat-holonomy`, second inequality, with the hypothesis `s ≤ min (1/10, r_G)`:
under the hypotheses of `CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le`, the
character `χ` of `π` satisfies `|χ(U(C)) - 1| ≤ 1.06 c_π s`. -/
theorem norm_character_hol_sub_one_le [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    {U : GField G n} {t : ℝ} (hU : PlaqBound U.toConfig B.sites t) {x : Site n}
    {C : List (Bond n)} (hC : IsPathFromTo x C x) (hCB : ∀ b ∈ C, B.IsBond b)
    (hs : 3 * B.side * C.length * t ≤ min (1 / 10) r) (π : Irrep G) :
    ‖π.character (U.hol C) - 1‖ ≤ 1.06 * π.repConst * (3 * B.side * C.length * t) :=
  (π.norm_character_sub_one_le _).trans (B.norm_toHom_hol_sub_one_le hr hU hC hCB hs π)

/-! ### The form of [WL] -/

/-- `min (1/10, log (1 + r)) ≤ min (1/10, r)`: the hypothesis of [WL] `lem:flat-holonomy`
implies the one used here. -/
theorem min_log_one_add_le_min {r : ℝ} (hr : 0 < r) :
    min (1 / 10 : ℝ) (Real.log (1 + r)) ≤ min (1 / 10) r :=
  min_le_min_left _ ((Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring))

/-- [WL] `lem:flat-holonomy`, first inequality, as stated there: if `s = 3DPt` is at most
`min (1/10, log (1 + r_G))`, then `‖π(U(C)) - 1‖ ≤ 1.06 c_π s`. -/
theorem norm_toHom_hol_sub_one_le_of_le_log [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {U : GField G n} {t : ℝ} (hU : PlaqBound U.toConfig B.sites t)
    {x : Site n} {C : List (Bond n)} (hC : IsPathFromTo x C x) (hCB : ∀ b ∈ C, B.IsBond b)
    (hs : 3 * B.side * C.length * t ≤ min (1 / 10) (Real.log (1 + r))) (π : Irrep G) :
    ‖(π.toHom (U.hol C) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      1.06 * π.repConst * (3 * B.side * C.length * t) :=
  B.norm_toHom_hol_sub_one_le hr hU hC hCB (hs.trans (min_log_one_add_le_min hr.pos)) π

/-- [WL] `lem:flat-holonomy`, second inequality, as stated there: if `s = 3DPt` is at most
`min (1/10, log (1 + r_G))`, then `|χ(U(C)) - 1| ≤ 1.06 c_π s`. -/
theorem norm_character_hol_sub_one_le_of_le_log [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {U : GField G n} {t : ℝ} (hU : PlaqBound U.toConfig B.sites t)
    {x : Site n} {C : List (Bond n)} (hC : IsPathFromTo x C x) (hCB : ∀ b ∈ C, B.IsBond b)
    (hs : 3 * B.side * C.length * t ≤ min (1 / 10) (Real.log (1 + r))) (π : Irrep G) :
    ‖π.character (U.hol C) - 1‖ ≤ 1.06 * π.repConst * (3 * B.side * C.length * t) :=
  B.norm_character_hol_sub_one_le hr hU hC hCB (hs.trans (min_log_one_add_le_min hr.pos)) π

end LatticeBox

end WilsonLoop

end CoreLean
