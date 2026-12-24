module

public import CoreLean.WilsonLoop.Core.UnitAverageBridge
public import CoreLean.RelativeAverageStraight
public import CoreLean.AxialRegular

@[expose] public section

/-!
# The linear part of `eq:unit-average` at the trivial field: `q_c = L⁻⁴`

At the trivial configuration `V = 1` the map `q_c` of `def:unit-average`(ii) is `L⁻⁴` times the
identity (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the remark before
`lem:unit-average-bond`).  The central bond `b_0(c)` joins the two blocks `B^1(c_-)` and
`B^1(c_+)`, so that it lies on no path of a family `𝐆(y, x)`, whose bonds have both ends in one
block; among the straight paths `[x, x + L e_μ]`, `x ∈ B^1(c_-)`, it lies on those with `x` on the
line through `c_-` in the direction of `c`, which are `L` in number.  The linear part at `B = 0` of
`(1/i) log M(e^{iB})(c)` is upstream's `siteL(c_-) - siteL(c_+) + TsumL` (from
`RelativeAverage.hasFDerivAt_avgM_one`), and on `δ_{b_0(c)} Z` the two site terms vanish and the
line term is `L⁻⁴ · L · Z`; so `L q_c Z = L⁻³ Z`.

## Main statements

* `CoreLean.RelativeAverage.BsumL_eq_zero_of_forall_mem`: the sum of a form along a path whose
  bonds have both ends in a set `S` vanishes if the form vanishes on the positive bonds with both
  ends in `S`.
* `CoreLean.RelativeAverage.siteL_ofs_eq_zero`: the linear part of a site factor reads a form on
  the bonds of the block only.
* `CoreLean.RelativeAverage.TsumL_single_ofs_single`: the line sums of the block carry the bond
  from `y + h e_μ` to `y + (h + 1) e_μ` exactly `L = 2h + 1` times: `TsumL(δ Z) = L⁻³ Z`.
* `CoreLean.RelativeAverage.oneC_eq_one`: upstream's trivial configuration is `1`.
* `CoreLean.RelativeAverage.hasFDerivAt_unitLog_oneC`: the linear part of
  `(1/i) Log(M(e^{iB})(c) M(1)(c)⁻¹)` at `B = 0`.
* `CoreLean.RelativeAverage.Qpl_oneC_single_ofs_single`: `L Q^{pl}(1) δ_{b_0} Z = L⁻³ Z`.
* `CoreLean.WilsonLoop.unitQc_one`: **`q_c = L⁻⁴`** at the trivial field.

## Implementation notes

* The computation goes through upstream's `Q^{pl}` (`unitQc_apply_eq_Qpl`) and upstream's
  linear part `hasFDerivAt_avgM_one` of the average at the trivial configuration; the counting of
  the bonds is done on the integer offsets of the block (`LatticePaths.ofs`), which are faithful
  on a lattice with at least `4h + 2` sites per side (`ofs_inj_lt`).

## References

* Core, `def:block-paths`, `def:average`, `def:unit-average`, the remark before
  `lem:unit-average-bond`, `prop:relative-average`(v).
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular

variable {n : ℕ} [NeZero n]

/-! ### Sums along paths of a form carried by few bonds -/

/-- **A path inside `S` does not see a form carried off `S`**: if every bond of `γ` has both ends
in `S` and `B` vanishes on the positive bonds with both ends in `S`, then `B(γ) = 0`. -/
theorem BsumL_eq_zero_of_forall_mem {S : Set (Site n)} {B : Fin 4 → Site n → Mat}
    (hB : ∀ ρ z, z ∈ S → z + unit n ρ ∈ S → B ρ z = 0) :
    ∀ γ : List (Bond n), (∀ t ∈ γ, t.site ∈ S ∧ t.plus ∈ S) → BsumL γ B = 0
  | [], _ => by simp [BsumL]
  | t :: γ, hγ => by
    rw [BsumL_cons, add_apply,
      BsumL_eq_zero_of_forall_mem hB γ fun t' ht' ↦ hγ t' (by simp [ht']), add_zero]
    obtain ⟨hs, hp⟩ := hγ t (by simp)
    obtain ⟨z, ρ, s⟩ := t
    cases s
    · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at hs hp
      simp only [bondL, Bool.false_eq_true, ↓reduceIte, neg_apply,
        evalL_apply, neg_eq_zero]
      exact hB ρ _ hp (by rwa [sub_add_cancel])
    · simp only [Bond.plus, ↓reduceIte] at hs hp
      simp only [bondL, ↓reduceIte, evalL_apply]
      exact hB ρ _ hs hp

variable {h : ℕ}

/-- The paths of the families `𝐆(y₀ + c, x)` lie in the image of the box `[-h, h]⁴` about
`y₀ + c`: a form vanishing on the positive bonds with both ends in a set `S` containing this image
has the sum `0` along each of them. -/
theorem BsumL_stair_eq_zero (y₀ : Site n) (c : Fin 4 → ℤ) {S : Set (Site n)}
    (hS : ∀ v, InM h v → ofs y₀ (c + v) ∈ S) {B : Fin 4 → Site n → Mat}
    (hB : ∀ ρ z, z ∈ S → z + unit n ρ ∈ S → B ρ z = 0) (x : Pts h) (Γ : Ords (offP h x)) :
    BsumL (stair (ofs y₀ c) (offP h x) (ordG h x Γ) 0) B = 0 :=
  BsumL_eq_zero_of_forall_mem hB _ fun t ht ↦ by
    obtain ⟨v, v', hv, hv', hs, hp⟩ := stair_ends y₀ (ofs y₀ c) c (offP h x) rfl (offP_inM h x)
      (ordG h x Γ) ((ordG_perm h x Γ).nodup_iff.2 (by decide)) t ht
    exact ⟨hs ▸ hS v hv, hp ▸ hS v' hv'⟩

/-- **The linear part of a site factor reads the block only**: `siteL(y₀ + c)` vanishes on a form
which vanishes on the positive bonds with both ends in a set containing the block about
`y₀ + c`. -/
theorem siteL_ofs_eq_zero (y₀ : Site n) (c : Fin 4 → ℤ) {S : Set (Site n)}
    (hS : ∀ v, InM h v → ofs y₀ (c + v) ∈ S) {B : Fin 4 → Site n → Mat}
    (hB : ∀ ρ z, z ∈ S → z + unit n ρ ∈ S → B ρ z = 0) :
    siteL (N := N) (ofs y₀ c) h B = 0 := by
  simp only [siteL, bsG, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, BsumL_stair_eq_zero y₀ c hS hB, Finset.sum_const_zero, smul_zero]

/-- The point `x` of the block with `y + offP x + j e_μ = y + h e_μ`: `x_μ = 2h - j`, `x_σ = h`
for `σ ≠ μ`. -/
def linePt (h : ℕ) (μ : Fin 4) (j : ℕ) : Pts h :=
  fun σ ↦ if σ = μ then ⟨2 * h - j, by omega⟩ else ⟨h, by omega⟩

/-- On a lattice with at least `4h + 2` sites per side, the straight path `[x, x + L e_μ]` of the
point `x` of the block passes at its step `j ≤ 2h` through `y + h e_μ` only for `x` on the line
through `y` in the direction `μ`. -/
private theorem ofs_offP_add_nsmul_eq_iff (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4)
    {j : ℕ} (hj : j ≤ 2 * h) (x : Pts h) :
    ofs y (offP h x) + j • unit n μ = ofs y (Pi.single μ (h : ℤ)) ↔ x = linePt h μ j := by
  rw [← natCast_zsmul, ← ofs_add_single]
  constructor
  · intro e
    have e' := ofs_inj_lt y e fun σ ↦ by
      have := (offP_inM h x) σ
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.add_apply, Pi.single_eq_same]; rw [abs_lt]; constructor <;> omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero, sub_zero]
        rw [abs_lt]; constructor <;> omega
    funext σ
    have := congrFun e' σ
    have hx := (x σ).isLt
    simp only [offP, Pi.add_apply] at this
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Pi.single_eq_same] at this
      simp only [linePt, ↓reduceIte]
      ext; simp only; omega
    · simp only [Pi.single_eq_of_ne hσ, add_zero] at this
      simp only [linePt, hσ, ↓reduceIte]
      ext; simp only; omega
  · rintro rfl
    congr 1
    funext σ
    by_cases hσ : σ = μ
    · subst hσ; simp only [offP, linePt, Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
    · simp [offP, linePt, hσ]

/-- **The line sums carry the central bond `L` times** (Core, the remark before
`lem:unit-average-bond`): on a lattice with at least `4h + 2` sites per side, the form `δ_b Z`
carried by the bond `b` from `y + h e_μ` to `y + (h + 1) e_μ` has
`TsumL(δ_b Z) = L⁻⁴ · L · Z = L⁻³ Z`, `L = 2h + 1`: the bond lies on the straight path
`[x, x + L e_μ]` exactly for the `L` points `x` of the block on the line through `y` in the
direction `μ`, once each. -/
theorem TsumL_single_ofs_single (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) (Z : Mat) :
    TsumL y μ h (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hline : ∀ x : Pts h, BsumL (N := N) (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ))
      (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) =
      ∑ j ∈ Finset.range (2 * h + 1), if x = linePt h μ j then Z else 0 := fun x ↦ by
    rw [segZ_nat, BsumL_seg_true, sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ 2 * h := by have := Finset.mem_range.1 hj; omega
    simp only [evalL_apply, Form1.single_apply, Prod.mk.injEq, true_and,
      ofs_offP_add_nsmul_eq_iff hn y μ hj' x]
  simp only [TsumL, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, hline]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-! ### The linear part at the trivial configuration -/

omit [NeZero n] in
/-- Upstream's trivial configuration `oneC` is the unit `1` of the configurations. -/
theorem oneC_eq_one : (oneC : Config N n) = 1 :=
  rfl

/-- **The linear part of `(1/i) Log(M(e^{iB})(c) M(1)(c)⁻¹)` at `B = 0`** is
`siteL(c_-) - siteL(c_+) + TsumL`: the average at the trivial configuration is `1`
(`avgM_oneC`), and the logarithm at `1` has the derivative `1` (upstream's
`hasFDerivAt_avgM_one`, `LogM_comp_one`). -/
theorem hasFDerivAt_unitLog_oneC (y : Site n) (μ : Fin 4) (h : ℕ) :
    HasFDerivAt (fun B ↦ RetainedUnit.unitLog (oneC (N := N)) B y μ h)
      (siteL y h - siteL (cPlus y μ h) h + TsumL y μ h) 0 := by
  have hM := hasFDerivAt_avgM_one (N := N) y μ h
  have h1 : ((avgM (moveC (oneC (N := N)) 0) y μ h : GLN) : Mat) = 1 := by
    rw [moveC_zero, avgM_oneC]; rfl
  have hlog := (LogM_comp_one hM h1).const_smul (1 / Complex.I : ℂ)
  rw [smul_smul, show (1 / Complex.I * Complex.I : ℂ) = 1 by field_simp, one_smul] at hlog
  refine hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B ↦ ?_)
  simp [RetainedUnit.unitLog, avgM_oneC]

/-- **`L Q^{pl}(1) δ_{b_0} Z = L⁻³ Z`** (Core, the remark before `lem:unit-average-bond`): at the
trivial configuration, on a lattice with at least `4h + 2` sites per side, the form carried by the
bond `b_0` from `y + h e_μ` to `y + (h + 1) e_μ`, which joins the two blocks of the bond `c` from
`y` of length `L = 2h + 1`, has the linear part `L⁻³ Z`; the two site terms do not see it
(`siteL_ofs_eq_zero`) and the line term is `L⁻³ Z` (`TsumL_single_ofs_single`). -/
theorem Qpl_oneC_single_ofs_single (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) (Z : Mat) :
    ((2 * h + 1 : ℕ) : ℂ) • Qpl (oneC (N := N)) y μ h
      (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) = (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hb : ∀ {S : Set (Site n)}, ¬ (ofs y (Pi.single μ (h : ℤ)) ∈ S ∧
      ofs y (Pi.single μ (h : ℤ)) + unit n μ ∈ S) →
      ∀ ρ z, z ∈ S → z + unit n ρ ∈ S →
        Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z ρ z = 0 := fun hS ρ z hz hz' ↦ by
    refine Form1.single_apply_of_ne Z fun e ↦ hS ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hz, hz'⟩
  have hm : Bm y h (ofs y (Pi.single μ (h : ℤ))) := bm_ofs hn fun σ ↦ by
    by_cases hσ : σ = μ
    · subst hσ; simp
    · simp [Pi.single_eq_of_ne hσ]
  have hp : Bp y h μ (ofs y (Pi.single μ (h : ℤ)) + unit n μ) := by
    rw [← one_zsmul (unit n μ), ← ofs_add_single]
    refine bp_ofs hn fun σ ↦ ⟨fun hσ ↦ by simp [Pi.single_eq_of_ne hσ], fun hσ ↦ ?_⟩
    subst hσ; simp only [Pi.add_apply, Pi.single_eq_same]; omega
  have h₁ : siteL (N := N) y h (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) = 0 := by
    have h0 := siteL_ofs_eq_zero (N := N) y 0 (S := {z | Bm y h z})
      (fun v hv ↦ by rw [zero_add]; exact bm_ofs hn hv) (hb fun ⟨_, h'⟩ ↦ disj h' hp)
    rwa [ofs_zero] at h0
  have h₂ : siteL (N := N) (cPlus y μ h) h (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) =
      0 := by
    refine siteL_ofs_eq_zero y _ (S := {z | Bp y h μ z}) (fun v hv ↦ bp_ofs hn (inP_shift hv))
      (hb ?_)
    exact fun ⟨h', _⟩ ↦ disj hm h'
  rw [Qpl_eq_smul_fderiv, (hasFDerivAt_unitLog_oneC y μ h).fderiv, smul_apply, smul_smul,
    mul_inv_cancel₀ hL, one_smul, add_apply, sub_apply,
    h₁, h₂, sub_zero, zero_add, TsumL_single_ofs_single hn]

end RelativeAverage

/-! ### `q_c` at the trivial field -/

namespace WilsonLoop

open RelativeAverage LatticePaths

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-- **`q_c = L⁻⁴` at the trivial field** (Core, the remark before `lem:unit-average-bond`): for an
odd `L`, a block lattice with at least two points per side and `r_G > 0`,
`q_c = L⁻⁴ I` for the trivial configuration `V = 1`.  So `L q_c = L⁻³ I`: the central bond enters
the average of `c` through the `L` straight paths `[x, x + L e_μ]` it lies on, each with the weight
`L⁻⁴`, and through no transport inside a block (`Qpl_oneC_single_ofs_single`). -/
theorem unitQc_one (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    unitQc r L (1 : Config N (L * m)) c = ((L : ℂ) ^ 4)⁻¹ • 1 := by
  have hL2 : 2 * (L / 2) + 1 = L := Nat.two_mul_div_two_add_one_of_odd hL
  have hn : 4 * (L / 2) + 2 ≤ L * m := (Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm
  have hb : unitCentralBond L c =
      (c.1, ofs (scaleSite L c.2) (Pi.single c.1 ((L / 2 : ℕ) : ℤ))) := by
    have e := unitCentralBond_snd_add_nsmul (L := L) c 0
    rw [zero_smul, add_zero, add_zero] at e
    exact Prod.ext rfl e
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  ext1 Z
  have hQ := Qpl_oneC_single_ofs_single (N := N) hn (scaleSite L c.2) c.1 Z
  rw [hL2] at hQ
  rw [unitQc_apply_eq_Qpl hL (Config.avgLoopsLtAt_one (μ := c.1) (y := c.2) hr), hb]
  rw [smul_apply, one_apply_eq_self]
  have hQ' := congrArg (fun X : Mat ↦ ((L : ℂ))⁻¹ • X) hQ
  simp only [smul_smul, inv_mul_cancel₀ hL0, one_smul] at hQ'
  rw [RelativeAverage.oneC_eq_one] at hQ'
  rw [hQ', ← mul_inv, ← pow_succ']

end WilsonLoop

end CoreLean
