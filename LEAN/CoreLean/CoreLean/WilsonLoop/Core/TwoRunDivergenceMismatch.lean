module

public import CoreLean.WilsonLoop.Core.TwoRunSourceSplit
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.LAGridExtend
import CoreLean.NearDataGeom
import CoreLean.VertexWeakBound
import CoreLean.WilsonLoop.Core.BlockBoxes
import CoreLean.WilsonLoop.Core.BlockDistances
import CoreLean.WilsonLoop.Core.ChangeOfBaseCoarseMove
import CoreLean.WilsonLoop.Core.DivergenceRelations
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.GradientProductGauge
import CoreLean.WilsonLoop.Core.LiftNearSite
import CoreLean.WilsonLoop.Core.PairQuad
import CoreLean.WilsonLoop.Core.SiteBoxOscillation
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison
import CoreLean.WilsonLoop.Core.TwoRunPlaquettesNear
import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# The mismatch of the divergences of two runs

A source `(K, ψ, 0)` of run B in divergence form has the `1`-form `D^*_U K + D_U ψ`.  Its transposed
lift to run A is compared with the `1`-form `D^*_Ũ Q^{(2)}₁K + D_Ũ Q'₁ψ` of the averages of the
source.  For a smooth source the difference, the mismatch of the Supplement, is small.

## Main statements

* `MultiscaleAverages.exists_norm_Dbw_Q2step_add_Dfw_le`: the backward difference over a coarse bond
  of the average of a `2`-form is minus the forward difference of the form at the centre of the
  block, up to the oscillation of this difference and the curvature.
* `MultiscaleAverages.exists_norm_straightLiftT_Ds2_sub_le`: for one step between two lattices, the
  transposed lift of the divergence of a `2`-form against the divergence of its average.
* `WilsonLoop.exists_norm_formMap_fSource_sub_le`: the mismatch at one site of run A.
* `WilsonLoop.exists_mismatch_le`: the mismatch near a cube of the walks, uniform in the two runs.

## Implementation notes

* **The divergence of the average.**  The Supplement writes `Q₁D^* - D^*Q^{(2)}₁` at the trivial
  configuration with triangular means, and passes to a general configuration with the lemma of
  Schwarz.  Here both terms are compared with the value at the centre of the block.  In an axial
  gauge the averages at two neighbouring coarse sites are means over translates by `L` bonds of each
  other, and their difference is a mean of sums of `L` first differences
  (`MultiscaleAverages.norm_Q2step_one_sub_add_le`).  No holomorphy is needed.
* The part of `ψ` uses `Q₁D_U = D_Ũ Q'₁` and the comparison of `𝓛ᵀ` with `Q₁`.
* The antisymmetry of `K` is not used: the divergence does not read its diagonal components.

## References

Supplement `eq:split-mismatch`, `lem:two-run-one-cube`(ii), `eq:two-form-average`,
`lem:curl-average`, `lem:two-run-averages`(ii), `def:two-run-step`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa Blocks BlockHolonomies RegularAverages RelativeAverage BlockPaths
  WilsonLoop SequenceOperators ConcretePairing RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### The average of a `2`-form at neighbouring coarse sites -/

/-- **The average of a `2`-form in a gauge near one site** (Supplement `eq:two-form-average`): if
the links of `U^u` are within `ε` of `1` in a region `X` which contains the ball of radius `3L`
about `Ly`, and `‖F_{μν}‖ ≤ M` there, then `Ad_{u(Ly)} Q^{(2)}(U)F` at `p_{μν}(y)` is the average
without transports of `Ad_u F` up to `8LεM`. -/
theorem norm_Ad_Q2step_sub_one_le {G : GaugeGroup N} (hj : j < k) {U : Config N (nn h m k j)}
    (hU : IsGField G U) {u : Site (nn h m k j) → GLN} (hu : ∀ z, u z ∈ G.carrier)
    {F : Form2 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν) {y : Site (nn h m k (j + 1))}
    {X : Finset (Site (nn h m k j))} (hX : siteBox (up h m k j y) (3 * (2 * h + 1)) ⊆ X)
    {ε M : ℝ} (hε : 0 ≤ ε) (hb : ∀ b ∈ bondsIn X, ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε)
    (hF : ∀ z ∈ X, ‖F μ ν z‖ ≤ M) :
    ‖Ad (u (up h m k j y)) (Q2step h m k j U F μ ν y) - Q2step h m k j 1 (AdF2 u F) μ ν y‖ ≤
      8 * ((2 * h + 1 : ℕ) * ε) * M := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF _ (hX (self_mem_siteBox _ _)))
  -- the form cut off outside the region
  let F' : Form2 N (nn h m k j) := fun i i' z ↦ if z ∈ X then AdF2 u F i i' z else 0
  have hF' (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ 5 * h) :
      AdF2 u F μ ν (ofs (up h m k j y) w) = F' μ ν (ofs (up h m k j y) w) :=
    (ite_eq_left (hX (mem_siteBox.2 ((GridMaps.dinf_ofs_self_le _ (B := 5 * h)
      (by exact_mod_cast hw)).trans (by omega))))).symm
  rw [← Q2step_gauge_apply, Q2step_apply_congr _ hF', Q2step_apply_congr _ hF']
  refine norm_Q2step_sub_one_le hj (IsGField.gauge (Config.gauge_mem hU hu)) (by positivity) F'
    hμν y (fun ρ z hz ↦ ?_) hM fun z ↦ ?_
  · have hL : (0 : ℝ) < (2 * h + 1 : ℕ) := by positivity
    have hin {x} (hx : x ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) : x ∈ X :=
      hX (mem_siteBox.2 ((dinf_le_of_rep_le (d := 3 * h + 1)
        (by have := four_mul_add_two_le_nn h m k j hj; omega)
        (rep_le_of_mem_boxR_hiD (four_mul_add_two_le_nn h m k j hj) hx)).trans (by omega)))
    rw [mul_div_cancel_left₀ _ hL.ne']
    exact hb (ρ, z) (mem_bondsIn.2 ⟨hin hz.1, hin hz.2⟩)
  · by_cases hz : z ∈ X
    · rw [show F' μ ν z = _ from ite_eq_left hz, AdF2, G.opNorm_Ad (hu z)]
      exact hF z hz
    · rwa [show F' μ ν z = _ from ite_eq_right hz, norm_zero]

/-- The centre of the block before that of `y` in the direction `ρ` is `Ly - L e_ρ`. -/
theorem up_sub_unit (hj : j < k) (y : Site (nn h m k (j + 1))) (ρ : Fin 4) :
    up h m k j (y - unit _ ρ) = up h m k j y - (2 * h + 1) • unit _ ρ := by
  have e := cPlus_up (h := h) (m := m) hj (y - unit _ ρ) ρ
  rw [sub_add_cancel, cPlus] at e
  have e' := ofs_add_nsmul (up h m k j (y - unit _ ρ)) 0 ρ (2 * h + 1)
  rw [ofs_zero, zero_add, e] at e'
  rw [← e', add_sub_cancel_right]

/-- **The difference of the averages of a `2`-form at neighbouring coarse sites**, without
transports (Supplement `eq:split-mismatch`, "The divergence of the average of a `2`-form"): if the
first differences of `F_{μν}` in the direction `ρ` near `Ly` are within `δ` of a matrix `Z`, then
`(Q^{(2)}(1)F)(y - e_ρ) - (Q^{(2)}(1)F)(y)` is within `Lδ` of `-LZ`. -/
theorem norm_Q2step_one_sub_add_le (hj : j < k) {F : Form2 N (nn h m k j)} {μ ν ρ : Fin 4}
    {y : Site (nn h m k (j + 1))} {Z : Mat} {δ : ℝ}
    (hF : ∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)),
      z + unit _ ρ ∈ siteBox (up h m k j y) (6 * (2 * h + 1)) →
      ‖F μ ν (z + unit _ ρ) - F μ ν z - Z‖ ≤ δ) :
    ‖Q2step h m k j 1 F μ ν (y - unit _ ρ) - Q2step h m k j 1 F μ ν y +
      ((2 * h + 1 : ℕ) : ℂ) • Z‖ ≤ (2 * h + 1 : ℕ) * δ := by
  let g : Form2 N (nn h m k j) := fun i i' z ↦ F i i' (z - (2 * h + 1) • unit _ ρ) - F i i' z
  have hofs (v : Fin 4 → ℤ) (s t : Site (nn h m k j)) :
      ofs (up h m k j (y - unit _ ρ)) v + s + t =
        ofs (up h m k j y) v + s + t - (2 * h + 1) • unit _ ρ := by
    rw [up_sub_unit hj]
    funext i
    simp only [ofs, Pi.add_apply, Pi.sub_apply]
    ring
  have e : Q2step h m k j 1 F μ ν (y - unit _ ρ) - Q2step h m k j 1 F μ ν y =
      Q2step h m k j 1 g μ ν y := by
    simp only [Q2step_apply, meanTransport, uG, Config.hol_one, Ad_one, hofs, g,
      sum_sub_distrib, smul_sub]
  rw [e, ← sub_neg_eq_add, Q2step_apply]
  refine norm_inv_sq_smul_meanTransport_sub_le (Nat.succ_pos _) fun x a ha b hb ↦ ?_
  rw [uG, Config.hol_one, Ad_one]
  set z := ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν with hz
  have hz' : dinf z (up h m k j y) ≤ 5 * h := by
    rw [hz, ofs_add_nsmul, ofs_add_nsmul]
    refine GridMaps.dinf_ofs_self_le _ fun i ↦ ?_
    have := abs_le.1 (GridMaps.abs_offP_le h x i)
    simp only [Pi.add_apply, Pi.single_apply]
    rw [abs_le]
    push_cast
    split_ifs <;> omega
  set w := z - (2 * h + 1) • unit _ ρ with hw
  have hwz : w + (2 * h + 1) • unit _ ρ = z := sub_add_cancel _ _
  have hbox (i : ℕ) (hi : i ≤ 2 * h + 1) :
      w + i • unit _ ρ ∈ siteBox (up h m k j y) (6 * (2 * h + 1)) := by
    have h₁ := RetainedSmallField.dinf_add_nsmul_unit_le (w + i • unit _ ρ) (2 * h + 1 - i) ρ
    rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hi, hwz] at h₁
    have h₂ := dinf_triangle (w + i • unit _ ρ) z (up h m k j y)
    exact mem_siteBox.2 (by omega)
  have hsum : g μ ν z - -(((2 * h + 1 : ℕ) : ℂ) • Z) = -∑ i ∈ range (2 * h + 1),
      (F μ ν (w + i • unit _ ρ + unit _ ρ) - F μ ν (w + i • unit _ ρ) - Z) := by
    have ht := sum_range_sub (fun i ↦ F μ ν (w + i • unit _ ρ)) (2 * h + 1)
    simp only [hwz, zero_nsmul, add_zero] at ht
    simp only [add_assoc, ← succ_nsmul]
    rw [sum_sub_distrib, ht, sum_const, card_range, Nat.cast_smul_eq_nsmul]
    simp only [g, ← hw]
    abel
  rw [hsum, norm_neg]
  exact (norm_sum_le_of_le _ fun i hi ↦
    hF _ (hbox i (mem_range.1 hi).le)
      (by simpa only [add_assoc, ← succ_nsmul] using hbox (i + 1) (mem_range.1 hi))).trans_eq
    (by simp)

/-- **The backward difference of the average of a `2`-form** (Supplement `eq:split-mismatch`, "The
divergence of the average of a `2`-form"), one step between lattices of the spacings `a` and `La`:
let the plaquettes of `U` within `6L` of `Ly` be at most `ω`, and there `‖F_{νμ}‖ ≤ M`,
`‖D_{U,ν}F_{νμ}‖ ≤ m₁`, with changes of `D_{U,ν}F_{νμ}` over one bond at most `o`.  If `V` is the
average of `U` at the bond from `y - e_ν` to `y`, then `D^*_{V,ν}(Q^{(2)}(U)F)_{νμ}` at `y` is
within `C(o + ωm₁ + ωa⁻¹M)` of `-(D_{U,ν}F_{νμ})(Ly)`. -/
theorem exists_norm_Dbw_Q2step_add_Dfw_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {m k j : ℕ}, j < k → 2 * (6 * (2 * h + 1)) + 1 < nn h m k j →
      ∀ {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))} {F : Form2 N (nn h m k j)}
        {μ ν : Fin 4} {y : Site (nn h m k (j + 1))} {a ω M m₁ o : ℝ}, 0 < a → 0 ≤ ω → ω ≤ c →
      IsGField G U → PlaqBoundHS U (siteBox (up h m k j y) (6 * (2 * h + 1))) ω → ν ≠ μ →
      V ν (y - unit _ ν) = avgM U (up h m k j (y - unit _ ν)) ν h →
      (∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)), ‖F ν μ z‖ ≤ M) →
      (∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)), ‖Dfw (a : ℂ) U ν (F ν μ) z‖ ≤ m₁) →
      (∀ l, ∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)),
        ‖Ad (U l z) (Dfw (a : ℂ) U ν (F ν μ) (z + unit _ l)) - Dfw (a : ℂ) U ν (F ν μ) z‖ ≤ o) →
      ‖Dbw ((a : ℂ) * (2 * h + 1 : ℕ)) V ν (Q2step h m k j U F ν μ) y +
        Dfw (a : ℂ) U ν (F ν μ) (up h m k j y)‖ ≤ C * (o + ω * m₁ + ω * a⁻¹ * M) := by
  -- the links are within `T ω` of `1` in the axial gauge
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.succ_pos (2 * h)
  set T : ℝ := 36 * L * Real.sqrt N with hT
  have hT₀ : 0 ≤ T := by positivity
  refine ⟨1 / (1024 * L * T + 1), by positivity, (338 + 24 * L) * (2 * T + 1), by positivity, ?_⟩
  intro m k j hj hn U V F μ ν y a ω M m₁ o ha hω hωc hU hP hνμ hV hM hm ho
  obtain ⟨u, hu, hb⟩ := exists_gauge_siteBox_of_plaqBoundHS hn hU hP
  set y₀ := up h m k j y with hy₀
  set X := siteBox y₀ (6 * (2 * h + 1)) with hX
  set D := Dfw (a : ℂ) U ν (F ν μ) with hD
  set ε : ℝ := T * ω with hε
  have hε₀ : 0 ≤ ε := by positivity
  replace hb : ∀ b ∈ bondsIn X, ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε := fun b hb' ↦
    (hb b hb').trans_eq (by rw [hε, hT, hL]; push_cast; ring)
  have hUu : IsGField G (U.gauge u) := Config.gauge_mem hU hu
  have hi (z) : IsU (u z) := G.unitary _ (hu z)
  have h₀ : y₀ ∈ X := self_mem_siteBox _ _
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ h₀)
  have hm₀ : 0 ≤ m₁ := (norm_nonneg _).trans (hm _ h₀)
  have ho₀ : 0 ≤ o := (norm_nonneg _).trans (ho 0 _ h₀)
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hLC : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  -- the differences in the gauge oscillate little
  set E : ℝ := 24 * L * (o + 2 * ε * m₁) with hE
  set Z : Mat := Ad (u y₀) (D y₀) with hZ
  have hosc {z} (hz : z ∈ X) : ‖Ad (u z) (D z) - Z‖ ≤ E :=
    (norm_Ad_sub_le_of_mem_siteBox hi (fun b hb' ↦ ⟨G.unitary _ (hUu b.1 b.2), hb b hb'⟩) hm
      (fun b hb' ↦ ho _ _ (mem_bondsIn.1 hb').1) hz).trans_eq (by
        rw [hE, hL]; push_cast; ring)
  -- the differences without transports in the gauge
  have hfree (z) (hz : z ∈ X) (hz' : z + unit _ ν ∈ X) :
      ‖AdF2 u F ν μ (z + unit _ ν) - AdF2 u F ν μ z - (a : ℂ) • Z‖ ≤ 2 * ε * M + a * E := by
    have e : AdF2 u F ν μ (z + unit _ ν) - AdF2 u F ν μ z - (a : ℂ) • Z =
        (a : ℂ) • (Ad (u z) (D z) - Z) - (Ad (U.gauge u ν z) (AdF2 u F ν μ (z + unit _ ν)) -
          AdF2 u F ν μ (z + unit _ ν)) := by
      have h₁ : (a : ℂ) • Ad (u z) (D z) =
          Ad (U.gauge u ν z) (AdF2 u F ν μ (z + unit _ ν)) - AdF2 u F ν μ z := by
        rw [← Ad_smul, hD, Dfw, smul_inv_smul₀ ha', Ad_sub]
        simp only [AdF2, Config.gauge, Ad_gauge]
      rw [smul_sub, h₁]
      abel
    rw [e, add_comm (2 * ε * M)]
    refine norm_sub_le_of_le ?_ ((norm_Ad_sub_le_of_isU (G.unitary _ (hUu ν z)) _).trans ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hosc hz) ha.le
    · rw [AdF2, G.opNorm_Ad (hu _)]
      have h₁ : ‖(U.gauge u ν z : Mat) - 1‖ ≤ ε := hb (ν, z) (mem_bondsIn.2 ⟨hz, hz'⟩)
      have h₂ := hM _ hz'
      gcongr
  have hflat := norm_Q2step_one_sub_add_le (y := y) hj hfree
  -- the centre of the previous block
  set y₁ := up h m k j (y - unit _ ν) with hy₁
  have hc : cPlus y₁ ν h = y₀ := by rw [hy₁, cPlus_up hj, sub_add_cancel]
  have hdist : dinf y₁ y₀ ≤ 2 * h + 1 := by
    have h₁ := RetainedSmallField.dinf_add_nsmul_unit_le y₁ (2 * h + 1) ν
    rwa [show y₁ + (2 * h + 1) • unit _ ν = y₀ by rw [hy₁, up_sub_unit hj, sub_add_cancel]] at h₁
  have hball : siteBox y₁ (3 * (2 * h + 1)) ⊆ X := fun z hz ↦ mem_siteBox.2
    ((dinf_triangle z y₁ y₀).trans (by have := mem_siteBox.1 hz; omega))
  -- the averages without transports
  set P := Q2step h m k j U F ν μ with hPdef
  have hq₀ : ‖Ad (u y₀) (P y) - Q2step h m k j 1 (AdF2 u F) ν μ y‖ ≤ 8 * (L * ε) * M :=
    norm_Ad_Q2step_sub_one_le hj hU hu hνμ (siteBox_mono _ (by omega)) hε₀ hb hM
  have hq₁ : ‖Ad (u y₁) (P (y - unit _ ν)) - Q2step h m k j 1 (AdF2 u F) ν μ (y - unit _ ν)‖ ≤
      8 * (L * ε) * M := norm_Ad_Q2step_sub_one_le hj hU hu hνμ hball hε₀ hb hM
  have hP₁ : ‖Ad (u y₁) (P (y - unit _ ν))‖ ≤ M := by
    rw [G.opNorm_Ad (hu _)]
    exact norm_Q2step_apply_le hU.gauge hνμ hM₀ fun z hz ↦ hM z (hball (mem_siteBox.2
      ((dinf_le_of_rep_le (d := 3 * h + 1) (by omega)
        (rep_le_of_mem_boxR_hiD (by omega) hz.1)).trans (by omega))))
  -- the averaged link in the gauge
  set B : GLN := u y₁ * V ν (y - unit _ ν) * (u y₀)⁻¹ with hB
  have hεc : 1024 * L * ε ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 hωc
    calc 1024 * L * ε = ω * (1024 * L * T) := by rw [hε]; ring
      _ ≤ 1 := by linarith
  have hB₁ : ‖(B : Mat) - 1‖ ≤ 40 * (L * ε) := by
    have h₁ := norm_gauge_avgM_sub_one_le (by omega) hε₀ hεc hU hu hb (y := y₁) (κ := ν)
      (fun z hz ↦ hball (mem_siteBox_of_mem_boxR_union_cPlus (ν := ν)
        (Or.inl (regB_subset_boxR _ ν hz))))
      (fun z hz ↦ hball (mem_siteBox_of_mem_boxR_union_cPlus (ν := ν)
        (Or.inl (regB_cPlus_subset_boxR _ ν hz))))
    rwa [hc, ← hV] at h₁
  have hlink : ‖Ad B⁻¹ (Ad (u y₁) (P (y - unit _ ν))) - Ad (u y₁) (P (y - unit _ ν))‖ ≤
      320 * (L * ε) * M := by
    refine (norm_Ad_inv_sub_le_of_norm_sub_one_le _ _ hB₁ (by linarith)).trans ?_
    calc _ ≤ 8 * (40 * (L * ε)) * M := by gcongr
      _ = _ := by ring
  -- the sum
  have e : Ad (u y₀) ((a : ℂ) • ((2 * h + 1 : ℕ) : ℂ) •
        (Dbw ((a : ℂ) * (2 * h + 1 : ℕ)) V ν P y + D y₀)) =
      (Ad B⁻¹ (Ad (u y₁) (P (y - unit _ ν))) - Ad (u y₁) (P (y - unit _ ν))) +
      (Ad (u y₁) (P (y - unit _ ν)) - Q2step h m k j 1 (AdF2 u F) ν μ (y - unit _ ν)) -
      (Ad (u y₀) (P y) - Q2step h m k j 1 (AdF2 u F) ν μ y) +
      (Q2step h m k j 1 (AdF2 u F) ν μ (y - unit _ ν) - Q2step h m k j 1 (AdF2 u F) ν μ y +
        ((2 * h + 1 : ℕ) : ℂ) • (a : ℂ) • Z) := by
    have h₁ : Ad B⁻¹ (Ad (u y₁) (P (y - unit _ ν))) =
        Ad (u y₀) (Ad (V ν (y - unit _ ν))⁻¹ (P (y - unit _ ν))) := by
      rw [hB, ← Ad_gauge (u y₀) _ (u y₁)]
      congr 1
      group
    have h₂ : (a : ℂ) • ((2 * h + 1 : ℕ) : ℂ) • Dbw ((a : ℂ) * (2 * h + 1 : ℕ)) V ν P y =
        Ad (V ν (y - unit _ ν))⁻¹ (P (y - unit _ ν)) - P y := by
      rw [smul_smul, Dbw, smul_inv_smul₀ (mul_ne_zero ha' hLC)]
      rfl
    rw [smul_add, smul_add, h₂, h₁, hZ, Ad_add, Ad_sub, Ad_smul, Ad_smul,
      smul_comm (a : ℂ) ((2 * h + 1 : ℕ) : ℂ)]
    abel
  have hsum := norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le hlink hq₁) hq₀) hflat
  rw [← e, G.opNorm_Ad (hu _), norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg ha.le, ← hL, ← mul_assoc] at hsum
  have hfin : ‖Dbw ((a : ℂ) * (2 * h + 1 : ℕ)) V ν P y + D y₀‖ ≤ 338 * ε * (a⁻¹ * M) + E := by
    refine le_of_mul_le_mul_left (hsum.trans_eq ?_) (by positivity : 0 < a * L)
    field_simp
    ring
  refine hfin.trans ?_
  have h₁ : 0 ≤ ω * m₁ := by positivity
  have h₂ : 0 ≤ ω * a⁻¹ * M := by positivity
  have h₃ : 338 * ε * (a⁻¹ * M) + E = 338 * T * (ω * a⁻¹ * M) + 24 * L * o +
      48 * L * T * (ω * m₁) := by
    rw [hE, hε]; ring
  rw [h₃]
  have h₄ : 0 ≤ L * T := by positivity
  nlinarith [mul_nonneg h₄ h₂, mul_nonneg h₄ ho₀, mul_nonneg h₄ h₁, mul_nonneg hT₀ h₂,
    mul_nonneg hT₀ ho₀, mul_nonneg hT₀ h₁, mul_nonneg (zero_le_one.trans hL₁) h₁,
    mul_nonneg (zero_le_one.trans hL₁) h₂]

/-- Two sums over the directions `ν ≠ μ` which cancel term by term up to `b` cancel up to `3b`. -/
private theorem norm_sum_ite_add_sum_ite_le {μ : Fin 4} {f g : Fin 4 → Mat} {b : ℝ}
    (hfg : ∀ ν, ν ≠ μ → ‖f ν + g ν‖ ≤ b) :
    ‖(∑ ν, if ν ≠ μ then f ν else 0) + ∑ ν, if ν ≠ μ then g ν else 0‖ ≤ 3 * b := by
  rw [← sum_add_distrib]
  refine (congrArg norm (sum_congr rfl fun ν _ ↦ ?_)).trans_le (norm_sum_ite_le' μ hfg)
  split_ifs
  · rfl
  · exact add_zero 0

/-- **The transposed lift of a divergence against the divergence of the average** (Supplement
`eq:split-mismatch`, the part of `K`), one step between lattices of the spacings `a` and `La`: let
the plaquettes of `U` within `6L` of `Ly` be at most `ω`, and within `8L` of `Ly` let `‖K‖ ≤ M` and
`‖D_{U,ν}K_{νμ}‖ ≤ m₁`, with changes of `D_{U,ν}K_{νμ}` over one bond at most `o`.  If `V` is the
average of `U` at the bonds which end at `y`, then `𝓛ᵀD^*_U K` and `D^*_V Q^{(2)}(U)K` at `y` differ
by at most `C(o + ωm₁ + ωa⁻¹M)`. -/
theorem exists_norm_straightLiftT_Ds2_sub_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {m k j : ℕ} (hj : j < k), 2 * (6 * (2 * h + 1)) + 1 < nn h m k j →
      ∀ {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))} {K : Form2 N (nn h m k j)}
        {y : Site (nn h m k (j + 1))} {a ω M m₁ o : ℝ}, 0 < a → 0 ≤ ω → ω ≤ c →
      IsGField G U → PlaqBoundHS U (siteBox (up h m k j y) (6 * (2 * h + 1))) ω →
      (∀ ν, V ν (y - unit _ ν) = avgM U (up h m k j (y - unit _ ν)) ν h) →
      (∀ ν μ, ∀ z ∈ siteBox (up h m k j y) (8 * (2 * h + 1)), ‖K ν μ z‖ ≤ M) →
      (∀ ν μ, ∀ z ∈ siteBox (up h m k j y) (8 * (2 * h + 1)),
        ‖Dfw (a : ℂ) U ν (K ν μ) z‖ ≤ m₁) →
      (∀ ν μ l, ∀ z ∈ siteBox (up h m k j y) (8 * (2 * h + 1)),
        ‖Ad (U l z) (Dfw (a : ℂ) U ν (K ν μ) (z + unit _ l)) - Dfw (a : ℂ) U ν (K ν μ) z‖ ≤ o) →
      ∀ μ, ‖straightLiftT U hj ⊤ (Ds2 (a : ℂ) U K) μ y -
          Ds2 ((a : ℂ) * (2 * h + 1 : ℕ)) V (Q2step h m k j U K) μ y‖ ≤
        C * (o + ω * m₁ + ω * a⁻¹ * M) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_averages_sub_centre_le G h
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_norm_Dbw_Q2step_add_Dfw_le G h
  refine ⟨min (min c₁ c₂) 1, by positivity, 12 * C₁ + 3 + 3 * C₂, by positivity, ?_⟩
  intro m k j hj hn U V K y a ω M m₁ o ha hω hωc hU hP hV hM hm ho μ
  set y₀ := up h m k j y
  have hsub {r : ℕ} (hr : r ≤ 8) : siteBox y₀ (r * (2 * h + 1)) ⊆ siteBox y₀ (8 * (2 * h + 1)) :=
    siteBox_mono _ (Nat.mul_le_mul_right _ hr)
  have h₀ : y₀ ∈ siteBox y₀ (6 * (2 * h + 1)) := self_mem_siteBox _ _
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 _ (self_mem_siteBox _ _))
  have hm₀ : 0 ≤ m₁ := (norm_nonneg _).trans (hm 0 0 _ (self_mem_siteBox _ _))
  have ho₀ : 0 ≤ o := (norm_nonneg _).trans (ho 0 0 0 _ (self_mem_siteBox _ _))
  set w := Ds2 (a : ℂ) U K with hw
  -- the sum of the forward differences
  let s : Form1 N (nn h m k j) := fun μ z ↦ ∑ ν, if ν ≠ μ then Dfw (a : ℂ) U ν (K ν μ) z else 0
  have hws (μ) {z} (hz : z ∈ siteBox y₀ (7 * (2 * h + 1))) : ‖w μ z + s μ z‖ ≤ 3 * o := by
    refine norm_sum_ite_add_sum_ite_le fun ν _ ↦ ?_
    have h₁ := ho ν μ ν (z - unit _ ν) (mem_siteBox.2 ((WalkFamilies.dinf_sub_succ
      (mem_siteBox.1 hz)).trans (by omega)))
    rw [sub_add_cancel] at h₁
    rw [WalkFamilies.Dbw_eq_neg_Ad_Dfw, ← G.opNorm_Ad (hU ν (z - unit _ ν)), Ad_add, Ad_neg,
      ← Ad_mul, mul_inv_cancel, Ad_one, neg_add_eq_sub]
    exact h₁
  have hs (μ) {z} (hz : z ∈ siteBox y₀ (8 * (2 * h + 1))) : ‖s μ z‖ ≤ 3 * m₁ :=
    norm_sum_ite_le' μ fun ν _ ↦ hm ν μ z hz
  have hso (μ l) {z} (hz : z ∈ siteBox y₀ (8 * (2 * h + 1))) :
      ‖Ad (U l z) (s μ (z + unit _ l)) - s μ z‖ ≤ 3 * o := by
    have e : Ad (U l z) (s μ (z + unit _ l)) - s μ z = ∑ ν, if ν ≠ μ then
        Ad (U l z) (Dfw (a : ℂ) U ν (K ν μ) (z + unit _ l)) - Dfw (a : ℂ) U ν (K ν μ) z else 0 := by
      simp only [s, Ad_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun ν _ ↦ ?_
      split_ifs
      · rfl
      · simp [Ad]
    rw [e]
    exact norm_sum_ite_le' μ fun ν _ ↦ ho ν μ l z hz
  -- the divergence is bounded and oscillates little
  have hwM (μ) (z) (hz : z ∈ siteBox y₀ (6 * (2 * h + 1))) : ‖w μ z‖ ≤ 3 * o + 3 * m₁ := by
    rw [← add_sub_cancel_right (w μ z) (s μ z)]
    exact norm_sub_le_of_le (hws μ (siteBox_mono _ (by omega) hz)) (hs μ (hsub (by omega) hz))
  have hwo (μ κ) (z) (hz : z ∈ siteBox y₀ (6 * (2 * h + 1))) :
      ‖Ad (U κ z) (w μ (z + unit _ κ)) - w μ z‖ ≤ 9 * o := by
    have e : Ad (U κ z) (w μ (z + unit _ κ)) - w μ z =
        Ad (U κ z) (w μ (z + unit _ κ) + s μ (z + unit _ κ)) - (w μ z + s μ z) -
          (Ad (U κ z) (s μ (z + unit _ κ)) - s μ z) := by
      rw [Ad_add]
      abel
    rw [e]
    have h₁ := hws μ (z := z + unit _ κ) (mem_siteBox.2
      ((WalkFamilies.dinf_add_succ (mem_siteBox.1 hz)).trans (by omega)))
    rw [← G.opNorm_Ad (hU κ z)] at h₁
    exact (norm_sub_le_of_le (norm_sub_le_of_le h₁ (hws μ (siteBox_mono _ (by omega) hz)))
      (hso μ κ (hsub (by omega) hz))).trans_eq (by ring)
  have h₁ := (H₁ hj hn hω (hωc.trans ((min_le_left _ _).trans (min_le_left _ _))) hU hP hwM hwo
    μ).1
  have h₂ : ‖Ds2 ((a : ℂ) * (2 * h + 1 : ℕ)) V (Q2step h m k j U K) μ y + s μ y₀‖ ≤
      3 * (C₂ * (o + ω * m₁ + ω * a⁻¹ * M)) :=
    norm_sum_ite_add_sum_ite_le fun ν hν ↦ H₂ hj hn ha hω
      (hωc.trans ((min_le_left _ _).trans (min_le_right _ _))) hU hP hν (hV ν)
      (fun z hz ↦ hM ν μ z (hsub (by omega) hz)) (fun z hz ↦ hm ν μ z (hsub (by omega) hz))
      fun l z hz ↦ ho ν μ l z (hsub (by omega) hz)
  have e : straightLiftT U hj ⊤ w μ y - Ds2 ((a : ℂ) * (2 * h + 1 : ℕ)) V
        (Q2step h m k j U K) μ y =
      (straightLiftT U hj ⊤ w μ y - w μ y₀) + (w μ y₀ + s μ y₀) -
        (Ds2 ((a : ℂ) * (2 * h + 1 : ℕ)) V (Q2step h m k j U K) μ y + s μ y₀) := by abel
  rw [e]
  refine (norm_sub_le_of_le (norm_add_le_of_le h₁ (hws μ (siteBox_mono _ (by omega) h₀)))
    h₂).trans ?_
  have hω₁ : ω * o ≤ o := mul_le_of_le_one_left ho₀ (hωc.trans (min_le_right _ _))
  have h₃ : 0 ≤ ω * m₁ := by positivity
  have h₄ : 0 ≤ ω * a⁻¹ * M := by positivity
  calc _ = C₁ * (9 * o + 3 * (ω * o) + 3 * (ω * m₁)) + 3 * o +
        3 * C₂ * (o + ω * m₁ + ω * a⁻¹ * M) := by ring
    _ ≤ C₁ * (12 * (o + ω * m₁ + ω * a⁻¹ * M)) + 3 * (o + ω * m₁ + ω * a⁻¹ * M) +
        3 * C₂ * (o + ω * m₁ + ω * a⁻¹ * M) := by gcongr <;> linarith
    _ = _ := by ring

end MultiscaleAverages

/-! ### The maps between the two runs -/

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkBridge WalkLocal WalkFamilies

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift) (U : Config N (SequenceAverages.N0 sh.fine))

local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- The divergence of `Q^{(2)}₁K` at a bond of run A is that of one step (Supplement
`def:two-run-step`(ii)). -/
theorem Ds2_averageMap_apply_cast (K : Form2 N (SequenceAverages.N0 sh.fine))
    (ψ : Form0 N (SequenceAverages.N0 sh.fine)) (p : Form1 N (SequenceAverages.N0 sh.fine))
    (μ : Fin 4) (y : Site (nn (hS A) A.mT (A.k + 1) 1)) :
    Ds2 (PairConcrete.aC A) (sh.averageMap U) (sh.sourceMap U (K, ψ, p)).1 μ (y.cast toA) =
      Ds2 (PairConcrete.aC sh.fine * ((2 * hS A + 1 : ℕ) : ℂ))
        (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) 0 U)
        (Q2step (hS A) A.mT (A.k + 1) 0 U K) μ y := by
  rw [← SecondEntryForms.Ds2_cast_apply_cast toA
    ⟨Q2step (hS A) A.mT (A.k + 1) 0 U K, 0, 0⟩, sh.aC_eq_mul_aC_fine, mul_comm]
  refine congrArg (fun F ↦ Ds2 _ (sh.averageMap U) F μ _) ?_
  funext i i' x
  obtain ⟨x, rfl⟩ := Site.cast_surjective toA x
  rw [SecondEntryForms.cast_K_apply_cast, sourceMap_fst_apply_cast]

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

open Lattices.SeqDom.IsLocalShift

variable [NeZero N] (G : GaugeGroup N)

/-- **The mismatch of the divergences at a site** (Supplement `eq:split-mismatch`): if the
plaquettes of `U` within `6a₀` of a site `y` of run A are at most `ω`, and the source `(K, ψ)` is
smooth within `8a₀` of `y`, with the bounds `M₀` of its values, `M₁` of its first covariant
differences and `o` of their changes over one bond, then the mismatch at `y` is at most `C(o + ωM₁ +
ωa₋₁⁻¹M₀)`. -/
theorem exists_norm_formMap_fSource_sub_le (L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ (A : SeqDom) (sh : A.IsLocalShift)
      (U : Config N (SequenceAverages.N0 sh.fine)) (y : Site (SequenceAverages.N0 A))
      (ω M₀ M₁ o : ℝ) (K : Form2 N (SequenceAverages.N0 sh.fine))
      (ψ : Form0 N (SequenceAverages.N0 sh.fine)), A.L = L → 0 ≤ ω → ω ≤ c →
      LatticeKappa.IsGField G U →
      BlockHolonomies.PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef y) ≤ 6 * a0 A} ω →
      IsSmoothPart U {z | dist (sh.fine.ef z) (A.ef y) ≤ 8 * a0 A}
        (Sum.elim (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) fun _ : Unit ↦ ψ) M₀ M₁ o → ∀ μ,
      ‖sh.formMap U (fSource U (K, ψ, 0)) μ y -
          fSource (sh.averageMap U) (sh.sourceMap U (K, ψ, 0)) μ y‖ ≤
        C * (o + ω * M₁ + ω * (a0 sh.fine)⁻¹ * M₀) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_straightLiftT_Ds2_sub_le G ((L - 1) / 2)
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_norm_formMap_sub_averages_le G L hL
  obtain ⟨c₃, hc₃, H₃⟩ := exists_axialGauge_threshold N ((L - 1) / 2) one_pos
  refine ⟨min (min c₁ c₂) c₃, by positivity, C₁ + C₂, by positivity, ?_⟩
  rintro A sh U y ω M₀ M₁ o K ψ rfl hω hωc hU hP hsm μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at H₁ H₃
  have ha := a0_pos sh.fine
  have h8 {z : Site (SequenceAverages.N0 sh.fine)} (hz : dist (sh.fine.ef z) (A.ef y) ≤ 6 * a0 A) :
      z ∈ {z | dist (sh.fine.ef z) (A.ef y) ≤ 8 * a0 A} :=
    hz.trans (by linarith [a0_pos A])
  -- the part of `ψ`
  have hψ : ‖sh.formMap U (D0L (PairConcrete.aC sh.fine) U ψ) μ y -
      sh.fieldMap U (D0L (PairConcrete.aC sh.fine) U ψ) μ y‖ ≤ C₂ * (o + ω * M₁) :=
    (H₂ A sh U y ω M₁ o _ rfl hω (hωc.trans ((min_le_left _ _).trans (min_le_right _ _))) hU hP
      (fun z hz κ ↦ ⟨hsm.diff (.inr ()) κ z (h8 hz), fun l ↦ hsm.osc (.inr ()) κ l z (h8 hz)⟩) μ).1
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  set y₀ := up (hS A) A.mT (A.k + 1) 0 y
  have hbox {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : z ∈ siteBox y₀ (6 * (2 * hS A + 1))) :
      dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ 6 * a0 A :=
    sh.dist_le_six_mul_a0 (mem_siteBox.1 hz)
  have hbox8 {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : z ∈ siteBox y₀ (8 * (2 * hS A + 1))) :
      dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ 8 * a0 A := by
    exact_mod_cast sh.dist_fine_ef_le_of_dinf_up_le (j := 8) (mem_siteBox.1 hz)
  have hP' : PlaqBoundHS (n := nn (hS A) A.mT (A.k + 1) 0) U
      (siteBox y₀ (6 * (2 * hS A + 1))) ω := hP.mono (fun z hz ↦ hbox hz) le_rfl
  have hω₂ : 4096 * Real.sqrt N * (2 * hS A + 1) ^ 2 * ω ≤ 1 :=
    (H₃ ω hω (hωc.trans (min_le_right _ _))).2
  have hDQ : sh.fieldMap U (D0L (PairConcrete.aC sh.fine) U ψ) μ
        (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) =
      D0L (PairConcrete.aC A) (sh.averageMap U) (sh.scalarMap U ψ) μ
        (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) := by
    have h₀ : RegB y₀ (hS A) ⊆ siteBox y₀ (6 * (2 * hS A + 1)) := fun z hz ↦
      siteBox_mono _ (by omega) (mem_siteBox_of_mem_boxR_union_cPlus (ν := μ)
        (Or.inl (regB_subset_boxR _ μ hz)))
    have h₁ : RegB (cPlus y₀ μ (hS A)) (hS A) ⊆ siteBox y₀ (6 * (2 * hS A + 1)) := fun z hz ↦
      siteBox_mono _ (by omega) (mem_siteBox_of_mem_boxR_union_cPlus (ν := μ)
        (Or.inl (regB_cPlus_subset_boxR _ μ hz)))
    have hs : 0 ≤ Real.sqrt N * (2 * hS A + 1) ^ 2 * ω := by positivity
    rw [sh.aC_eq_mul_aC_fine, mul_comm]
    exact firstQ_D0L_apply (h := hS A) (m := A.mT) (k := A.k)
      (goodAt_of_plaqBoundHS hU.gauge (hP'.mono h₀ le_rfl) hω₂)
      (goodAt_of_plaqBoundHS hU.gauge
        (hP'.mono (by rw [← cPlus_up (Nat.succ_pos _)]; exact h₁) le_rfl) hω₂)
      (loopsGood_of_plaqBoundHS hU.gauge (hP'.mono (Set.union_subset h₀ h₁) le_rfl)
        (by nlinarith)) loopsIn_true (fun _ _ ↦ rfl) _ ψ
  -- the part of `K`
  have hK := H₁ (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _) (two_mul_six_mul_lt hL) ha hω
    (hωc.trans ((min_le_left _ _).trans (min_le_left _ _))) hU hP' (K := K) (y := y)
    (fun ν ↦ Mcfg_LogM (hS A) A.mT (A.k + 1) 0 U ν _)
    (fun ν μ z hz ↦ hsm.value (.inl (ν, μ)) z (hbox8 hz))
    (fun ν μ z hz ↦ hsm.diff (.inl (ν, μ)) ν z (hbox8 hz))
    (fun ν μ l z hz ↦ hsm.osc (.inl (ν, μ)) ν l z (hbox8 hz)) μ
  have hM₀ : 0 ≤ ω * (a0 sh.fine)⁻¹ * M₀ := by
    have := (norm_nonneg _).trans (hsm.value (.inr ()) y₀ (hbox8 (self_mem_siteBox _ _)))
    positivity
  have e : sh.formMap U (fSource U (K, ψ, 0)) μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) -
        fSource (sh.averageMap U) (sh.sourceMap U (K, ψ, 0)) μ
          (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) =
      (sh.formMap U (Ds2 (PairConcrete.aC sh.fine) U K) μ
          (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) -
        Ds2 (PairConcrete.aC A) (sh.averageMap U) (sh.sourceMap U (K, ψ, 0)).1 μ
          (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) +
      (sh.formMap U (D0L (PairConcrete.aC sh.fine) U ψ) μ
          (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) -
        sh.fieldMap U (D0L (PairConcrete.aC sh.fine) U ψ) μ
          (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) := by
    have h₁ : fSource U (K, ψ, 0) = Ds2 (PairConcrete.aC sh.fine) U K +
        D0L (PairConcrete.aC sh.fine) U ψ := (fSource_eq U K ψ 0).trans (add_zero _)
    have h₂ : fSource (sh.averageMap U) (sh.sourceMap U (K, ψ, 0)) =
        Ds2 (PairConcrete.aC A) (sh.averageMap U) (sh.sourceMap U (K, ψ, 0)).1 +
          D0L (PairConcrete.aC A) (sh.averageMap U) (sh.scalarMap U ψ) := by
      refine (fSource_eq _ _ _ _).trans ?_
      change _ + sh.formMap U 0 = _
      rw [map_zero]
      exact add_zero _
    rw [h₁, h₂, map_add, hDQ, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    abel
  rw [e, formMap_apply_cast, sh.Ds2_averageMap_apply_cast]
  refine (norm_add_le_of_le hK hψ).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM₀) hC₂.le)

/-- **The mismatch of the divergences** (Supplement `eq:split-mismatch`): for a source which is
smooth near a cube of the walks of run B, the transposed lift of its `1`-form `D^*_U K + D_U ψ` is
the `1`-form of its averages, up to the change `ω` of the first differences over one bond of run B
and to the curvature. The bound holds within `2M_w a_n` of the centre of the cube, and reads the
source on its second enlargement. -/
theorem exists_mismatch_le (L : ℕ) (β : ℝ) (hL : 7 ≤ L) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C _ _ ↦
      ∀ q : DCube W.hD', enl q.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ (K : Form2 N (SequenceAverages.N0 W.sh.fine)) (ψ : Form0 N (SequenceAverages.N0 W.sh.fine))
        (M₀ M₁ ω : ℝ),
      IsSmoothPart W.Φ.U (enl q.1 2)
        (Sum.elim (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) fun _ : Unit ↦ ψ) M₀ M₁ ω →
      ∀ μ, ∀ x : Site (SequenceAverages.N0 W.A),
        dist (W.A.ef x) (cubeC (S := W.sh.fine) W.hM' W.hR' (q := q.1)) ≤ 2 * sM W.A W.n →
        ‖W.sh.formMap W.Φ.U (fSource W.Φ.U (K, ψ, 0)) μ x -
          fSource W.ΦA.U (W.sh.sourceMap W.Φ.U (K, ψ, 0)) μ x‖ ≤
        C * (ω + W.gain * M₁ + W.gain * (sp W.A.L W.A.k W.n)⁻¹ * M₀) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_formMap_fSource_sub_le G L hL
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨0, 0, 0, min (1 / (5120 * Real.sqrt N)) (min c 1 / 10), 1, by positivity, one_pos,
    fun mM _ ↦ ⟨C, hC, 1, one_pos, ?_⟩⟩
  intro cc cE γ hcc₀ hcc _ _ _ _ W hW q hY K ψ M₀ M₁ ω hS μ x hx
  have hcc₁ : 10 * cc ≤ min c 1 := by linarith [hcc.trans (min_le_right _ _)]
  -- the same cube in run A
  obtain ⟨e, he⟩ := W.torus.exists_cubeEquiv (hD := W.hD) (hD' := W.hD')
  have hq : IsSameCube W.sh (e.symm q).1 q.1 := by simpa using he (e.symm q)
  have hsM : 0 < sM W.A W.n := (WalkBridge.toScales W.A W.hM W.hR).s_pos (e.symm q).1.1 |>.trans_eq
    (congrArg (sM W.A) (W.torus.scale_eq (e.symm q).2))
  have hsB : sM W.sh.fine q.1.1 = sM W.A W.n := by
    rw [W.torus.scale_fine_eq q.2]
    exact congrArg (((W.A.L ^ W.A.mM : ℕ) : ℝ) * ·) (W.A.sp_shift W.n)
  have hxq : x ∈ enl (e.symm q).1 (0 + 5) := by
    change dist (W.A.ef x) (cubeC W.hM W.hR (q := (e.symm q).1)) ≤
      (((0 + 5 : ℕ) : ℝ) + 1) * sM W.A (e.symm q).1.1
    rw [W.torus.scale_eq (e.symm q).2, ← hq.2]
    refine hx.trans ?_
    push_cast
    linarith
  have hP := hW.plaqBoundHS_near (hcc.trans (min_le_left _ _)) hq hY hxq
  -- the spacings
  have ha := a0_pos W.sh.fine
  have haA₀ := a0_pos W.A
  have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  have haA : a0 W.sh.fine ≤ a0 W.A := by
    rw [W.sh.a0_eq_mul_a0_fine]
    exact le_mul_of_one_le_left ha.le (by exact_mod_cast W.A.Lpos)
  have h12 : 12 * a0 W.A ≤ sM W.A W.n := by
    have h₁ : a0 W.A ≤ sp W.A.L W.A.k W.n := (div_le_one hsp).1 W.gain_le_one
    have h₂ : (12 : ℝ) ≤ ((W.A.L ^ W.A.mM : ℕ) : ℝ) := by exact_mod_cast W.hM
    rw [sM]
    gcongr
  set r : ℝ := a0 W.sh.fine / sp W.A.L W.A.k W.n with hr
  have hr₀ : 0 < r := div_pos ha hsp
  have hrg : r ≤ W.gain := div_le_div_of_nonneg_right haA hsp.le
  have hr₁ : r ≤ 1 := hrg.trans W.gain_le_one
  have hω₁ : 10 * cc * r ^ 2 ≤ r ^ 2 :=
    mul_le_of_le_one_left (by positivity) (hcc₁.trans (min_le_right _ _))
  have hS' := hS.mono (X := {z | dist (W.sh.fine.ef z) (W.A.ef x) ≤ 8 * a0 W.A}) fun z hz ↦ by
    change dist (W.sh.fine.ef z) (cubeC W.hM' W.hR' (q := q.1)) ≤
      (((2 : ℕ) : ℝ) + 1) * sM W.sh.fine q.1.1
    have hz' : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 8 * a0 W.A := hz
    rw [hsB]
    refine (dist_triangle _ _ _).trans ((add_le_add hz' hx).trans ?_)
    push_cast
    linarith
  have hx₀ : W.sh.fineBase x ∈ {z | dist (W.sh.fine.ef z) (W.A.ef x) ≤ 8 * a0 W.A} := by
    change dist _ _ ≤ _
    rw [W.sh.ef_fineBase, dist_self]
    positivity
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hS'.value (.inr ()) _ hx₀)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hS'.diff (.inr ()) 0 _ hx₀)
  refine (H W.A W.sh W.Φ.U x (10 * cc * r ^ 2) M₀ M₁ ω K ψ hW.L_eq (by positivity) ?_ hW.gauge
    (hP.mono (fun z hz ↦ ?_) le_rfl) hS' μ).trans ?_
  · calc 10 * cc * r ^ 2 ≤ min c 1 * 1 := by gcongr; exact pow_le_one₀ hr₀.le hr₁
      _ ≤ c := by rw [mul_one]; exact min_le_left _ _
  · have hz' : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 6 * a0 W.A := hz
    exact hz'.trans (by linarith)
  · have h₁ : 10 * cc * r ^ 2 ≤ W.gain :=
      hω₁.trans ((pow_le_of_le_one hr₀.le hr₁ two_ne_zero).trans hrg)
    have h₂ : 10 * cc * r ^ 2 * (a0 W.sh.fine)⁻¹ ≤ W.gain * (sp W.A.L W.A.k W.n)⁻¹ := calc
      _ ≤ r ^ 2 * (a0 W.sh.fine)⁻¹ := by gcongr
      _ = r * (sp W.A.L W.A.k W.n)⁻¹ := by rw [hr]; field_simp
      _ ≤ _ := by gcongr
    gcongr

end WilsonLoop

end CoreLean
