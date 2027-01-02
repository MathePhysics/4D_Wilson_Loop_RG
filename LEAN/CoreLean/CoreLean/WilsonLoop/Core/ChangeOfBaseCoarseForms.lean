module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.AxialLift
import CoreLean.WilsonLoop.Core.DivergenceRelations
import CoreLean.WilsonLoop.Core.IncrementFormTransport
import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean

/-!
# The coarse two-form and scalar against the fine values at one site

In the proof of Supplement `lem:change-of-base`(iii) the forms `K₂` and `ψ₂` of run A, which the
coarse change of transport reads at the neighbours `y - e_ν` and `y + e_μ` of a site `y ∈ S`, are
replaced by the values of the fine forms `K` and `ψ` at the lift of `y`, in a local gauge `u`.

## Main statements

* `norm_Ad_link_sub_le_of_gauge`: the covariant difference along a bond, from a bound of the link
  and of the plain difference in a gauge.
* `MultiscaleAverages.norm_Ad_Q2step_sub_le`: the average `Q^{(2)}(V)F` in the gauge is near the
  value of `F` at a site `o`, if the components of `F` oscillate little about `o`.
* `MultiscaleAverages.exists_norm_Ad_QpStep_sub_le_of_subset`: the block average `Q'(V)f` in the
  gauge is near a matrix `Z`, if the values of `f` on the block are.
* `MultiscaleAverages.exists_norm_Ad_QpStep_sub_le`: the same on a ball, near the value of `f` at
  a site.
* `ChangeOfBase.exists_norm_based_sub_le`: `K₂` at `y - e_ν` and `ψ₂` at `y + e_μ` are within
  `C (a₀ / a_j)^β γ a_j⁻²` of `K` and `ψ` at the lift of `y`.

## Implementation notes

The two estimates of the averages have any site `o` and any ball about it which contains the
`3h + 1`-neighbourhood of the lifted site. All hypotheses are read in this ball only. For the
block average the configuration and the form are replaced by `1` and `0` off the ball, since
`exists_norm_blockAvg_sub_blockAvg_one_le` is stated with global suprema.

The sizes and oscillations of the fine forms in the gauge are hypotheses of the last statement.

## References

Supplement `lem:change-of-base`(iii), `eq:change-of-base-commutator`, `eq:pull-back`,
`eq:two-form-average`. Core `eq:block-average`, `prop:relative-average`(vii).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open AxialReference BlockHolonomies BlockPaths Blocks LatticeKappa LatticePaths
  MultiscaleAverages RegularAverages RelativeAverage SequenceOperators SpaceStability Transports
  WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The covariant difference along a bond in a gauge** (Supplement `lem:change-of-base`(iii)):
if the link in the gauge `u` is within `b` of `1`, and the value of `Ad_u f` at the end of the bond
is at most `P` and within `e` of that at its start, the covariant difference of `f` is at most
`2 b P + e`. -/
theorem WilsonLoop.norm_Ad_link_sub_le_of_gauge {n : ℕ} {V : Config N n} {u : Site n → GLN}
    (hu : ∀ x, IsU (u x)) {f : Form0 N n} {κ : Fin 4} {x : Site n} (hV : IsU (V κ x))
    {b P e : ℝ} (hb : ‖(V.gauge u κ x : Mat) - 1‖ ≤ b) (hP : ‖AdF0 u f (x + unit n κ)‖ ≤ P)
    (he : ‖AdF0 u f (x + unit n κ) - AdF0 u f x‖ ≤ e) :
    ‖Ad (V κ x) (f (x + unit n κ)) - f x‖ ≤ 2 * b * P + e := by
  have hU : IsU (V.gauge u κ x) := ((hu x).mul hV).mul (hu _).inv
  have h₁ : Ad (u x) (Ad (V κ x) (f (x + unit n κ))) =
      Ad (V.gauge u κ x) (AdF0 u f (x + unit n κ)) := (Ad_gauge _ _ _ _).symm
  rw [← SupportCont.opNorm_Ad_unitary (hu x), Ad_sub, h₁]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (AdF0 u f (x + unit n κ)) _).trans
    (add_le_add ((norm_Ad_sub_le_of_isU hU _).trans ?_) he)
  have hb₀ := (norm_nonneg _).trans hb
  gcongr

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- The box of a plaquette at a lifted site lies in a ball which contains the
`3h + 1`-neighbourhood of this site (Supplement `eq:two-form-average`). -/
private theorem mem_siteBox_of_mem_boxR {n r : ℕ} [NeZero n] (hn : 4 * h + 2 ≤ n) {x z o : Site n}
    {μ ν : Fin 4} (hr : dinf z o + (3 * h + 1) ≤ r) (hx : x ∈ boxR z (loD h) (hiD h μ ν)) :
    x ∈ siteBox o r := by
  have h₁ := dinf_le_of_rep_le (d := 3 * h + 1) (by omega) (rep_le_of_mem_boxR_hiD hn hx)
  have h₂ := dinf_triangle x z o
  exact mem_siteBox.2 (by omega)

/-- **The average of a `2`-form against its value at a site, in a gauge** (Supplement
`lem:change-of-base`(iii), `eq:two-form-average`): on a ball about `o` which contains the
`3h + 1`-neighbourhood of the lift of `z`, let the links in the gauge `u` be within `b` of `1`, and
the component `F_{μν}` in this gauge at most `P` and within `e` of its value at `o`. Then
`Q^{(2)}(V)F` at `p_{μν}(z)` is within `12 (2h + 1) (2 b P + 2 e) + e` of this value. -/
theorem norm_Ad_Q2step_sub_le (hn : 4 * h + 4 ≤ nn h m k j) {V : Config N (nn h m k j)}
    (hV : V.IsGaugeField) {u : Site (nn h m k j) → GLN} (hu : ∀ x, IsU (u x))
    (F : Form2 N (nn h m k j)) {μ ν : Fin 4} (hμν : μ ≠ ν) {z : Site (nn h m k (j + 1))}
    {o : Site (nn h m k j)} {r : ℕ} (hr : dinf (up h m k j z) o + (3 * h + 1) ≤ r) {b P e : ℝ}
    (hb : ∀ i ∈ bondsIn (siteBox o r), ‖(V.gauge u i.1 i.2 : Mat) - 1‖ ≤ b)
    (hP : ∀ x ∈ siteBox o r, ‖AdF2 u F μ ν x‖ ≤ P)
    (he : ∀ x ∈ siteBox o r, ‖AdF2 u F μ ν x - AdF2 u F μ ν o‖ ≤ e) :
    ‖Ad (u (up h m k j z)) (Q2step h m k j V F μ ν z) - AdF2 u F μ ν o‖ ≤
      12 * (2 * h + 1) * (2 * b * P + 2 * e) + e := by
  set z₀ := up h m k j z
  have hball {x} (hx : dinf x z₀ ≤ 3 * h + 1) : x ∈ siteBox o r :=
    mem_siteBox.2 ((dinf_triangle x z₀ o).trans (by omega))
  have hstep (κ : Fin 4) (x : Site (nn h m k j)) (hx : dinf x z₀ ≤ 3 * h + 1)
      (hx' : dinf (x + unit _ κ) z₀ ≤ 3 * h + 1) :
      ‖Ad (V κ x) (F μ ν (x + unit _ κ)) - F μ ν x‖ ≤ 2 * b * P + 2 * e := by
    refine norm_Ad_link_sub_le_of_gauge hu (hV κ x)
      (hb (κ, x) (mem_bondsIn.2 ⟨hball hx, hball hx'⟩)) (hP _ (hball hx')) ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (AdF2 u F μ ν o) _).trans ?_
    rw [two_mul, norm_sub_rev (AdF2 u F μ ν o)]
    exact add_le_add (he _ (hball hx')) (he _ (hball hx))
  have hz₀ : z₀ ∈ boxR z₀ (loD h) (hiD h μ ν) :=
    ⟨0, fun σ ↦ by simp only [loD, hiD, Pi.zero_apply]; split_ifs <;> omega, (ofs_zero _).symm⟩
  have h₁ := norm_Q2step_sub_Ad_uG_le hn hV F hμν hz₀ hstep
  rw [uG_base V hn, Ad_one, ← SupportCont.opNorm_Ad_unitary (hu z₀), Ad_sub] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ (he z₀ (hball (by simp))))

/-- **The block average against a fixed matrix, in a gauge** (Supplement
`lem:change-of-base`(iii), Core `eq:block-average` and `prop:relative-average`(vii)): in a region
which contains the block of `z`, let the links in the gauge `u` be within `b ≤ c` of `1`. On the
block, let the `0`-form `f` in this gauge be at most `P` and within `e` of a matrix `Z`. Then
`Q'(V)f` at `z`, in the gauge, is within `C b P + e` of `Z`. -/
theorem exists_norm_Ad_QpStep_sub_le_of_subset (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 2 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField →
      ∀ {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, IsU (u x)) →
      ∀ (f : Form0 N (nn h m k j)) {z : Site (nn h m k (j + 1))} {X : Finset (Site (nn h m k j))},
      RegB (up h m k j z) h ⊆ X →
      ∀ {b P e : ℝ} {Z : Matrix (Fin N) (Fin N) ℂ}, 0 ≤ b → b ≤ c →
      (∀ i ∈ bondsIn X, ‖(V.gauge u i.1 i.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b) →
      (∀ x ∈ RegB (up h m k j z) h, ‖AdF0 u f x‖ ≤ P) →
      (∀ x ∈ RegB (up h m k j z) h, ‖AdF0 u f x - Z‖ ≤ e) →
      ‖Ad (u (up h m k j z)) (QpStep h m k j V f z) - Z‖ ≤ C * b * P + e := by
  classical
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    intro m k j _ V _ u _ f z X _ b P e Z _ _ _ _ he
    rw [Subsingleton.elim (_ - _ : Matrix (Fin 0) (Fin 0) ℂ) 0, norm_zero, zero_mul, zero_mul,
      zero_add]
    exact (norm_nonneg _).trans (he _ ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩)
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_blockAvg_sub_blockAvg_one_le N h
  obtain ⟨d, hd, Hω⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨min c (d / 4), C, by positivity, hC, ?_⟩
  intro m k j hn V hV u hu f z X hX b P e Z hb₀ hbd hb hP he
  obtain ⟨hbc, hbd⟩ := le_min_iff.1 hbd
  set z₀ := up h m k j z
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans
    (hP z₀ ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩)
  -- the configuration and the form in the gauge, trivial off the region and off the block
  have hVu (i : Fin 4 × Site (nn h m k j)) : IsU (V.gauge u i.1 i.2) :=
    ((hu _).mul (hV i.1 i.2)).mul (hu _).inv
  have hpl : PlaqBoundHS V X (4 * b) :=
    ChangeOfBase.plaqBoundHS_of_norm_gauge_sub_one_le hu fun i x hx hx' ↦
      ⟨hVu (i, x), hb (i, x) (mem_bondsIn.2 ⟨hx, hx'⟩)⟩
  have hω := (Hω (4 * b) (by positivity) (by linarith)).2
  have hW := (IsNearOnePair.restrictOn (W := V.gauge u) (W' := V.gauge u) hb₀ le_rfl
    fun i hi ↦ ⟨hVu i, hVu i, hb i hi, hb i hi, by rw [sub_self, norm_zero]⟩).near
  let g : Form0 N (nn h m k j) := fun x ↦ if x ∈ RegB z₀ h then AdF0 u f x else 0
  have hg (x : Site (nn h m k j)) : ‖g x‖ ≤ P := by
    dsimp only [g]
    split_ifs with hx
    · exact hP x hx
    · rwa [norm_zero]
  have hgauge : blockAvg ((V.gauge u).restrictOn X) g z₀ h =
      Ad (u z₀) (QpStep h m k j V f z) :=
    blockAvg_eq_of_gauge hn hV hu hω hpl
      (fun κ x hx hx' ↦ ((V.gauge u).eqOnBondsIn_restrictOn _ (κ, x)
        (mem_bondsIn.2 ⟨hx, hx'⟩)).symm) hX fun x hx ↦ ite_eq_left hx
  -- the mean of the values at the trivial configuration
  have hmean : ‖blockAvg 1 g z₀ h - Z‖ ≤ e := by
    rw [← QpStep_apply, QpStep_one_apply, ← Nat.cast_pow]
    refine norm_inv_smul_sum_sub_le (by positivity) (by rw [card_univ, BlockPaths.card_pts])
      fun x _ ↦ ?_
    have hx : ofs z₀ (offP h x) ∈ RegB z₀ h := ⟨offP h x, offP_inM h x, rfl⟩
    rw [show g (ofs z₀ (offP h x)) = _ from ite_eq_left hx]
    exact he _ hx
  rw [← hgauge]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (H hbc hP₀ hW hg z₀) hmean)

/-- **The block average against a value at a site, in a gauge** (Supplement
`lem:change-of-base`(iii), Core `eq:block-average` and `prop:relative-average`(vii)): on a ball
about `o` which contains the `3h + 1`-neighbourhood of the lift of `z`, let the links in the gauge
`u` be within `b ≤ c` of `1`, and the `0`-form `f` in this gauge at most `P` and within `e` of its
value at `o`. Then `Q'(V)f` at `z` is within `C b P + e` of this value. -/
theorem exists_norm_Ad_QpStep_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField →
      ∀ {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, IsU (u x)) →
      ∀ (f : Form0 N (nn h m k j)) {z : Site (nn h m k (j + 1))} {o : Site (nn h m k j)} {r : ℕ},
      dinf (up h m k j z) o + (3 * h + 1) ≤ r →
      ∀ {b P e : ℝ}, b ≤ c →
      (∀ i ∈ bondsIn (siteBox o r),
        ‖(V.gauge u i.1 i.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b) →
      (∀ x ∈ siteBox o r, ‖AdF0 u f x‖ ≤ P) →
      (∀ x ∈ siteBox o r, ‖AdF0 u f x - AdF0 u f o‖ ≤ e) →
      ‖Ad (u (up h m k j z)) (QpStep h m k j V f z) - AdF0 u f o‖ ≤ C * b * P + e := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_Ad_QpStep_sub_le_of_subset N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hn V hV u hu f z o r hr b P e hbd hb hP he
  have hball {x} (hx : dinf x (up h m k j z) ≤ 3 * h + 1) : x ∈ siteBox o r :=
    mem_siteBox.2 ((dinf_triangle x (up h m k j z) o).trans (by omega))
  have hblock : RegB (up h m k j z) h ⊆ siteBox o r := fun x hx ↦
    mem_siteBox_of_mem_boxR (by omega) hr (regB_subset_boxR (h := h) _ 0 hx)
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb (0, up h m k j z) (mem_bondsIn.2
    ⟨hball (by simp), hball ((dinf_add_unit _ 0).trans (by omega))⟩))
  exact H (by omega) hV hu f hblock hb₀ hbd hb (fun x hx ↦ hP x (hblock hx))
    fun x hx ↦ he x (hblock hx)

end MultiscaleAverages

namespace WilsonLoop.ChangeOfBase

variable {G : GaugeGroup N} {h m k : ℕ} [NeZero h] [NeZero m] {β c : ℝ}

/-- A form of the defect in the units of `exists_defect_size`, for a move `ϱ ≤ 1`, in the units of
the fine lattice and with the Hölder power of the ratio of the spacings (Supplement
`lem:change-of-base`(iii)). -/
private theorem norm_le_of_defect_size (D : Data (h := h) (m := m) (k := k) G β c) (hc : c ≤ 1)
    (hq : (grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1) ≤
      ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β)
    {C : ℝ} (hC : 0 ≤ C) {X : Mat}
    (hX : (grid h m k).spacing D.j ^ 2 * ‖X‖ ≤
      C * ((grid h m k).spacing 0 / (grid h m k).spacing D.j) * D.ρ * D.γ) :
    ‖X‖ ≤ C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β *
      (D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2) := by
  have ht := (grid h m (k + 1)).spacing_pos (D.j + 1)
  have hq₀ := div_pos ((grid h m k).spacing_pos 0) ht
  have hγ := D.γ_nonneg
  rw [grid_spacing D.j] at hX
  rw [← mul_div_assoc, le_div_iff₀' (by positivity)]
  refine hX.trans (mul_le_mul_of_nonneg_right ?_ hγ)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right hq₀.le (D.ρ_le.trans hc)).trans hq) hC

/-- **The coarse forms against the fine values at one site** (Supplement
`lem:change-of-base`(iii), the values which `T^A_μ` and `T'^A_μ` read): let `u` be a gauge in which
the links of `U` within `5L` of the lift of `y ∈ S` are within `(a₀ / a_j) c` of `1`. The sizes of
`K` and `ψ` in this gauge within `9h + 4` of the lift, and their oscillations about it, are assumed
here; `Data.norm_adFields_sub_centre_le` proves them from the Hölder numbers. Then
`K₂_{νμ}(y - e_ν)`, `ν ≠ μ`, and `ψ₂(y + e_μ)` in the gauge are within `C (a₀ / a_j)^β γ a_j⁻²` of
the values of `K_{νμ}` and `ψ` at the lift of `y`. -/
theorem exists_norm_based_sub_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S,
      ∀ u : Site (nn h m (k + 1) 0) → GLN, (∀ x, u x ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))),
        ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤
          (grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1) * c) →
      ((∀ ν μ x, x ∈ siteBox (up h m (k + 1) 0 y) (9 * h + 4) →
          ‖AdF2 u D.F.K ν μ x‖ ≤ D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2 ∧
          ‖AdF2 u D.F.K ν μ x - AdF2 u D.F.K ν μ (up h m (k + 1) 0 y)‖ ≤
            12 * ((9 * h + 4 : ℕ) : ℝ) *
              ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β *
              (D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2)) ∧
        ∀ x ∈ siteBox (up h m (k + 1) 0 y) (9 * h + 4),
          ‖AdF0 u D.F.ψ x‖ ≤ D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2 ∧
          ‖AdF0 u D.F.ψ x - AdF0 u D.F.ψ (up h m (k + 1) 0 y)‖ ≤
            12 * ((9 * h + 4 : ℕ) : ℝ) *
              ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β *
              (D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2)) →
      (∀ ν μ, ν ≠ μ →
        ‖Ad (u (up h m (k + 1) 0 (y - unit _ ν))) (D.based.K ν μ (y - unit _ ν)) -
          AdF2 u D.F.K ν μ (up h m (k + 1) 0 y)‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β *
            (D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2)) ∧
      ∀ μ, ‖Ad (u (up h m (k + 1) 0 (y + unit _ μ))) (D.based.ψ (y + unit _ μ)) -
        AdF0 u D.F.ψ (up h m (k + 1) 0 y)‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β *
            (D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2) := by
  obtain ⟨d₁, C₁, hd₁, hC₁, Hdef⟩ := exists_defect_size G hG h
  obtain ⟨d₂, C₂, hd₂, hC₂, Hψ⟩ := exists_norm_Ad_QpStep_sub_le N h
  set H : ℝ := 12 * ((9 * h + 4 : ℕ) : ℝ) with hH
  set B : ℝ := 12 * (2 * h + 1) * (2 + 2 * H) + H with hB
  have hH₀ : 0 ≤ H := by positivity
  have hB₀ : 0 ≤ B := by positivity
  refine ⟨min (min d₁ d₂) 1, C₁ + (B + (C₂ + H)), by positivity, by positivity, ?_⟩
  intro c hc hcd m k _ D y hy u hu hb ⟨hK, hψ⟩
  obtain ⟨⟨hcd₁, hcd₂⟩, hc₁⟩ : (c ≤ d₁ ∧ c ≤ d₂) ∧ c ≤ 1 := by
    simpa only [le_min_iff] using hcd
  have ht := (grid h m (k + 1)).spacing_pos (D.j + 1)
  set q := (grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)
  set P := D.γ / (grid h m (k + 1)).spacing (D.j + 1) ^ 2
  have hP : 0 ≤ P := div_nonneg D.γ_nonneg (by positivity)
  -- the ratio of the spacings
  have hq₀ : 0 < q := div_pos ((grid h m k).spacing_pos 0) ht
  obtain ⟨-, hq₁, hq⟩ := D.spacing_ratios hβ.2
  have hqc : q * c ≤ q ^ β := (mul_le_of_le_one_right hq₀.le hc₁).trans hq
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 :=
    four_mul_add_four_le_nn (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)
  have hU (x) : IsU (u x) := G.unitary _ (hu x)
  have hb' (i) (hi : i ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (9 * h + 4))) :=
    hb i (bondsIn_mono (siteBox_mono _ (by omega)) hi)
  have hnear {z : Site (nn h m (k + 1) 1)} (hz : dinf z y ≤ 1) :
      dinf (up h m (k + 1) 0 z) (up h m (k + 1) 0 y) + (3 * h + 1) ≤ 9 * h + 4 := by
    rw [dinf_up_up (Nat.succ_pos k)]
    have := Nat.mul_le_mul_left (2 * h + 1) hz
    omega
  -- an average with the form of the defect at the same site
  have key {g : GLN} (hg : IsU g) {X Y Z : Mat} {E : ℝ} (hE : E ≤ B + (C₂ + H))
      (hX : ‖X‖ ≤ C₁ * q ^ β * P)
      (hY : ‖Ad g Y - Z‖ ≤ E * q ^ β * P) :
      ‖Ad g (Y + X) - Z‖ ≤ (C₁ + (B + (C₂ + H))) * q ^ β * P := by
    rw [Ad_add, add_sub_right_comm, add_mul, add_mul, add_comm (C₁ * _ * _)]
    exact (norm_add_le _ _).trans (add_le_add (hY.trans (by gcongr))
      ((SupportCont.opNorm_Ad_unitary hg X).trans_le hX))
  refine ⟨fun ν μ hνμ ↦ ?_, fun μ ↦ ?_⟩
  · have hz := D.sub_mem_nbhd hy ν
    have hdef := norm_le_of_defect_size D hc₁ hq hC₁ ((Hdef hc hcd₁ D _ hz).1 ν μ)
    have hQ := norm_Ad_Q2step_sub_le hn D.gauge.gauge hU D.F.K hνμ (hnear (dinf_sub_unit y ν))
      hb' (fun x hx ↦ (hK ν μ x hx).1) fun x hx ↦ (hK ν μ x hx).2
    rw [D.based_K_eq]
    refine key (hU _) (le_add_of_nonneg_right (by positivity)) hdef (hQ.trans ?_)
    calc _ ≤ 12 * (2 * h + 1) * (2 * q ^ β * P + 2 * (H * q ^ β * P)) + H * q ^ β * P := by gcongr
      _ = _ := by rw [hB]; ring
  · have hz := D.add_mem_nbhd hy μ
    have hdef := norm_le_of_defect_size D hc₁ hq hC₁ (Hdef hc hcd₁ D _ hz).2
    have hQ := Hψ hn D.gauge.gauge hU D.F.ψ (hnear (dinf_add_unit y μ))
      ((mul_le_of_le_one_left hc.le hq₁).trans hcd₂) hb' (fun x hx ↦ (hψ x hx).1)
      fun x hx ↦ (hψ x hx).2
    rw [D.based_ψ_eq]
    refine key (hU _) (le_add_of_nonneg_left hB₀) hdef (hQ.trans ?_)
    calc _ ≤ C₂ * q ^ β * P + H * q ^ β * P := by gcongr
      _ = _ := by ring

end WilsonLoop.ChangeOfBase

end CoreLean
