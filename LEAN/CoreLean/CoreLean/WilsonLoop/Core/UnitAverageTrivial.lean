module

public import CoreLean.WilsonLoop.Core.UnitAverageBridge
public import CoreLean.RelativeAverageStraight
public import CoreLean.AxialRegular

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
* `CoreLean.RelativeAverage.TsumL_single_ofs` counts each crossing bond exactly `L = 2h + 1`
  times. The central bond gives `TsumL_single_ofs_single`.
* `CoreLean.RelativeAverage.oneC_eq_one`: upstream's trivial configuration is `1`.
* `CoreLean.RelativeAverage.hasFDerivAt_unitLog_oneC`: the linear part of
  `(1/i) Log(M(e^{iB})(c) M(1)(c)⁻¹)` at `B = 0`.
* `CoreLean.RelativeAverage.Qpl_oneC_single_ofs` gives `L Q^{pl}(1) δ_b Z = L⁻³ Z` for a crossing
  bond and `Qpl_oneC_single_ofs_single` for the central bond.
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

@[expose] public section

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

/-- For `j ≤ 2h`, the point `x` of the block with `y + offP x + j e_μ = y + h e_μ` has
`x_μ = 2h - j` and `x_σ = h` for `σ ≠ μ` (Core, the remark before `lem:unit-average-bond`). -/
def linePt (h : ℕ) (μ : Fin 4) (j : ℕ) : Pts h :=
  fun σ ↦ if σ = μ then ⟨2 * h - j, by omega⟩ else ⟨h, by omega⟩

omit [NeZero n] in
/-- The central bond starts at the offset of the last point on the central line
(Core, `def:block-paths` and the remark before `lem:unit-average-bond`). -/
private theorem inM_single (h : ℕ) (μ : Fin 4) : InM h (Pi.single μ (h : ℤ)) := by
  have hpt : offP h (linePt h μ 0) = Pi.single μ (h : ℤ) := by
    funext σ
    by_cases hσ : σ = μ
    · subst σ
      simp only [offP, linePt, ↓reduceIte, Pi.single_eq_same]
      omega
    · simp [offP, linePt, hσ]
  rw [← hpt]
  exact offP_inM _ _

variable {μ : Fin 4} {v : Fin 4 → ℤ}

/-- **The line sums carry each crossing bond `L` times** (Core, the remark before
`lem:unit-average-bond`): on a lattice with at least `4h + 2` sites per side, for an offset `v` of
the block with `v_μ = h`, the form `δ_b Z` carried by the bond `b` from `y + v` to `y + v + e_μ` has
`TsumL(δ_b Z) = L⁻³ Z`, `L = 2h + 1`: at each step `j ≤ 2h`, the straight path `[x, x + L e_μ]`
passes through `b` for exactly one point `x = y + v - j e_μ` of the block. -/
theorem TsumL_single_ofs (hn : 4 * h + 2 ≤ n) (y : Site n) (hv : InM h v) (hvμ : v μ = h)
    (Z : Mat) :
    TsumL y μ h (Form1.single (μ, ofs y v) Z) = (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hpt (j : ℕ) (hj : j ∈ Finset.range (2 * h + 1)) : ∑ x : Pts h,
      Form1.single (μ, ofs y v) Z μ (ofs y (offP h x) + j • unit n μ) = Z := by
    have hj := Finset.mem_range.1 hj
    obtain ⟨x₀, hx₀⟩ := offP_surj h (v := v - Pi.single μ (j : ℤ)) fun σ ↦ by
      by_cases hσ : σ = μ
      · subst hσ
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_eq_of_ne hσ] using hv σ
    have hx (x : Pts h) : ofs y (offP h x) + j • unit n μ = ofs y v ↔ x = x₀ := by
      rw [← natCast_zsmul, ← ofs_add_single]
      refine ⟨fun e ↦ offP_inj h ?_, fun e ↦ by rw [e, hx₀, sub_add_cancel]⟩
      rw [hx₀, eq_sub_iff_add_eq]
      refine ofs_inj_lt y e fun σ ↦ ?_
      have h1 := offP_inM h x σ
      have h2 := hv σ
      by_cases hσ : σ = μ
      · subst hσ
        simp only [Pi.add_apply, Pi.single_eq_same]
        rw [abs_lt]
        omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
        rw [abs_lt]
        omega
    simp only [Form1.single_apply, Prod.mk.injEq, true_and, hx, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  simp only [TsumL, smul_apply, FunLike.coe_sum, Finset.sum_apply, segZ_nat, BsumL_seg_true,
    evalL_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **The line sums carry the central bond `L` times** (Core, the remark before
`lem:unit-average-bond`): on a lattice with at least `4h + 2` sites per side, the form `δ_b Z`
carried by the bond `b` from `y + h e_μ` to `y + (h + 1) e_μ` has
`TsumL(δ_b Z) = L⁻⁴ · L · Z = L⁻³ Z`, `L = 2h + 1`: the bond lies on the straight path
`[x, x + L e_μ]` exactly for the `L` points `x` of the block on the line through `y` in the
direction `μ`, once each. -/
theorem TsumL_single_ofs_single (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) (Z : Mat) :
    TsumL y μ h (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z :=
  TsumL_single_ofs hn y (inM_single h μ) (Pi.single_eq_same _ _) Z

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

/-- **`L Q^{pl}(1) δ_b Z = L⁻³ Z` at a crossing bond `b`** (Core, the remark before
`lem:unit-average-bond`): at the trivial configuration, for the bond `b` from `y + v` to
`y + v + e_μ`, `v` an offset of the block with `v_μ = h`; the two site terms do not see a bond which
joins the two blocks (`siteL_ofs_eq_zero`), and the line term is `L⁻³ Z` (`TsumL_single_ofs`). -/
theorem Qpl_oneC_single_ofs (hn : 4 * h + 2 ≤ n) (y : Site n) (hv : InM h v) (hvμ : v μ = h)
    (Z : Mat) :
    ((2 * h + 1 : ℕ) : ℂ) • Qpl (oneC (N := N)) y μ h (Form1.single (μ, ofs y v) Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hb {S : Set (Site n)} (hS : ¬ (ofs y v ∈ S ∧ ofs y v + unit n μ ∈ S)) (ρ : Fin 4)
      (z : Site n) (hz : z ∈ S) (hz' : z + unit n ρ ∈ S) :
      Form1.single (μ, ofs y v) Z ρ z = 0 := by
    refine Form1.single_apply_of_ne Z fun e ↦ hS ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hz, hz'⟩
  have hm : Bm y h (ofs y v) := bm_ofs hn hv
  have hp : Bp y h μ (ofs y v + unit n μ) := by
    rw [← one_zsmul (unit n μ), ← ofs_add_single]
    refine bp_ofs hn fun σ ↦ ⟨fun hσ ↦ by simpa [Pi.single_eq_of_ne hσ] using hv σ, fun hσ ↦ ?_⟩
    subst hσ
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
  have h₁ : siteL (N := N) y h (Form1.single (μ, ofs y v) Z) = 0 := by
    have h0 := siteL_ofs_eq_zero (N := N) y 0 (S := {z | Bm y h z})
      (fun v hv ↦ by rw [zero_add]; exact bm_ofs hn hv) (hb fun ⟨_, h'⟩ ↦ disj h' hp)
    rwa [ofs_zero] at h0
  have h₂ : siteL (N := N) (cPlus y μ h) h (Form1.single (μ, ofs y v) Z) = 0 :=
    siteL_ofs_eq_zero y _ (S := {z | Bp y h μ z}) (fun v hv ↦ bp_ofs hn (inP_shift hv))
      (hb fun ⟨h', _⟩ ↦ disj hm h')
  rw [Qpl_eq_smul_fderiv, (hasFDerivAt_unitLog_oneC y μ h).fderiv, smul_apply, smul_smul,
    mul_inv_cancel₀ hL, one_smul, add_apply, sub_apply, h₁, h₂, sub_zero, zero_add,
    TsumL_single_ofs hn y hv hvμ]

/-- **`L Q^{pl}(1) δ_{b_0} Z = L⁻³ Z`** (Core, the remark before `lem:unit-average-bond`): at the
trivial configuration, on a lattice with at least `4h + 2` sites per side, the form carried by the
bond `b_0` from `y + h e_μ` to `y + (h + 1) e_μ`, which joins the two blocks of the bond `c` from
`y` of length `L = 2h + 1`, has the linear part `L⁻³ Z`; the two site terms do not see it
(`siteL_ofs_eq_zero`) and the line term is `L⁻³ Z` (`TsumL_single_ofs_single`). -/
theorem Qpl_oneC_single_ofs_single (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) (Z : Mat) :
    ((2 * h + 1 : ℕ) : ℂ) • Qpl (oneC (N := N)) y μ h
      (Form1.single (μ, ofs y (Pi.single μ (h : ℤ))) Z) = (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z :=
  Qpl_oneC_single_ofs hn y (inM_single h μ) (Pi.single_eq_same _ _) Z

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
