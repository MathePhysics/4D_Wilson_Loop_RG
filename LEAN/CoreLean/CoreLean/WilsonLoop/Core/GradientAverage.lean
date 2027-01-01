module

public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.FirstAverageBounds
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.RegularRealPoints
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData

/-!
# The average of a `1`-form and its gradient

Let `V` be a gauge field of `T^{(j)}` whose plaquettes are at most `ω` on the cube of sites within
`6L` lattice units of the centre `Ly` of a block, `L = 2h + 1`, and let `A` be a `1`-form with
`‖A‖ ≤ M` on the bonds of the cube. The linear part `Q(V)` of the average keeps the supremum of
`A` at the bonds `(y, κ)` up to `C ω M` (Supplement `lem:regular-averages` (ii), the first bound).
The comparison of forward differences near the trivial configuration below is used in
`GradientMeanAverage` to prove the second bound.

## Main definitions

* `CoreLean.MultiscaleAverages.IsAverageGauge`: a gauge on a set of sites in which the gauge field
  is near `1`, together with the covariance of the averages at the blocks in the set.

## Main statements

* `CoreLean.MultiscaleAverages.exists_gauge_cube`: Core `lem:axial-box` on a cube, with the form
  `A` in the same gauge and the gauge field near `1` on every bond.
* `CoreLean.MultiscaleAverages.exists_isAverageGauge_cube`: the gauge `IsAverageGauge` on the cube
  of half-width `6L`, within any given tolerance of `1`.
* `CoreLean.MultiscaleAverages.IsAverageGauge.norm_Dfw_eq`,
  `CoreLean.MultiscaleAverages.IsAverageGauge.Dfw_Qstep_eq`: the fine and the coarse forward
  differences in the gauge.
* `CoreLean.MultiscaleAverages.exists_norm_Dfw_Qstep_sub_le`: the forward difference of the average
  near the trivial configuration.
* `CoreLean.MultiscaleAverages.exists_norm_Qstep_le_of_plaqBoundHS`: the supremum.

## Implementation notes

The proof is that of `lem:curl-average` (`Core/CurlAverage.lean`) for the forward difference in
place of the curl, and it replaces the decomposition `Q = Q_st + R` of the source by the gauge of
Core `lem:axial-box` on the cube. On the bonds of the cube `V` agrees with a gauge field `V₀` of the
whole lattice, and the gauge transform of `V₀` by `u` agrees there with a configuration `W` within
`C ω` of `1`. The averages of `V` and of `W` at the blocks in the cube are then related by `u`, and
those of `W` are within `C ω M` of their values at `W = 1`. At `W = 1` the forward difference of the
average is a mean of forward differences of the form (`exists_Qstep_one_differences`), which are
those of `A` with the transports of `V` up to `C ω M` (Core `lem:covariance`(ii)).

The forward differences here are at the spacing `1`. A difference on the lattice of the averages is
divided by its spacing `a₀ = L a_{-1}`: in the application the plaquettes of the cube are at most
`ω = α_r (a_{-1}/a_j)²`, and the error is `C ω M a₀⁻¹ ≤ C α_r (a₀/a_j) a_j⁻¹ M`.

## References

* Supplement, `lem:regular-averages`(ii), `lem:curl-average`.
* Core, `prop:relative-average`(vii), `lem:covariance`(ii), `lem:axial-box`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference AverageHolo RegularAverages
  BlockHolonomies RetainedUnit WilsonLoop Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Forward differences at one site -/

section Site

variable {n : ℕ}

/-- The forward difference at a configuration near `1` is near that at `1` (used for Supplement
`lem:regular-averages`(ii)). -/
theorem norm_Dfw_one_sub_le {W : Config N n} {f : Site n → Mat} {μ : Fin 4} {z : Site n}
    {a M : ℝ} (ha : a ≤ 1 / 2) (hμ : ‖(W μ z : Mat) - 1‖ ≤ a) (hf : ‖f (z + unit n μ)‖ ≤ M) :
    ‖Dfw 1 W μ f z - Dfw 1 1 μ f z‖ ≤ 4 * a * M := by
  have e : Dfw 1 W μ f z - Dfw 1 1 μ f z = Ad (W μ z) (f (z + unit n μ)) - f (z + unit n μ) := by
    simp only [Dfw, _root_.inv_one, one_smul, Pi.one_apply, Ad_one]
    abel
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans hμ
  rw [e]
  exact (norm_Ad_sub_le_of_norm_sub_one_le _ _ hμ ha).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))

/-- **The covariance of the forward difference at one site** (Core, `lem:covariance`(ii)), for a
gauge transformation `u` of the two ends of the bond. -/
theorem Dfw_one_eq_Ad {V W : Config N n} {f g : Site n → Mat} (u : Site n → GLN) {μ : Fin 4}
    {z : Site n} (hW : W μ z = u z * V μ z * (u (z + unit n μ))⁻¹) (hg : g z = Ad (u z) (f z))
    (hg' : g (z + unit n μ) = Ad (u (z + unit n μ)) (f (z + unit n μ))) :
    Dfw 1 W μ g z = Ad (u z) (Dfw 1 V μ f z) := by
  simp only [Dfw, _root_.inv_one, one_smul, Ad_sub, hW, hg, hg', ← Ad_mul, inv_mul_cancel_right]

/-- A site within `w` of `y` in `ℓ^∞` lies in the cube of half-width `w` around `y`, the cubes of
Core `lem:axial-box`. -/
theorem mem_boxR_of_dinf_le [NeZero n] {y z : Site n} {w : ℤ} (hz : (dinf z y : ℤ) ≤ w) :
    z ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) := by
  lift w to ℕ using by omega
  rw [boxR_eq_siteBox]
  exact mem_siteBox.2 (by exact_mod_cast hz)

/-- A configuration with values in `G` on the bonds of a set `R` of sites agrees there with a
`G`-valued configuration of the whole lattice, as Core `lem:covariance` and `prop:relative-average`
need. The construction takes `V` on the bonds of `R` and `1` on the other bonds; only the agreement
on `R` is stated. -/
theorem exists_isGField_eqOn {G : GaugeGroup N} {V : Config N n} {R : Set (Site n)}
    (hV : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → V ρ z ∈ G.carrier) :
    ∃ V₀ : Config N n, LatticeKappa.IsGField G V₀ ∧ EqOnBondsOf R V₀ V := by
  classical
  refine ⟨fun ρ z ↦ if z ∈ R ∧ z + unit n ρ ∈ R then V ρ z else 1, fun ρ z ↦ ?_,
    fun ρ z hz ↦ ite_eq_left hz⟩
  dsimp only
  split_ifs with hz
  · exact hV ρ z hz.1 hz.2
  · exact G.carrier.one_mem

/-- Configurations which agree on the bonds of `R` have the same plaquettes in `R`, so that the
plaquette bound in Core `lem:axial-box` passes from one to the other. -/
theorem plaqBoundHS_congr [NeZero n] {V V' : Config N n} {R : Set (Site n)} {ω : ℝ}
    (hP : PlaqBoundHS V R ω) (h : EqOnBondsOf R V' V) : PlaqBoundHS V' R ω := fun μ ν x hx ↦ by
  rw [plaq_congr_of_plaqIn h hx]
  exact hP μ ν x hx

end Site


/-! ### The cube around the centre of a block -/

section Cube

open MultiscaleAverages

variable {h m k j : ℕ}

/-- A block `B(ofs y d)` lies in the cube of half-width `w` around `y` if `|d| + h ≤ w`
(blocks: Core `def:average`). -/
theorem regB_ofs_subset_cube {n : ℕ} [NeZero n] (y : Site n) {d : Fin 4 → ℤ} {w : ℤ}
    (hd : ∀ σ, |d σ| + h ≤ w) : RegB (ofs y d) h ⊆ boxR y (fun _ ↦ -w) (fun _ ↦ w) := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨d + v, fun σ ↦ ?_, ofs_ofs y d v⟩
  have h₁ := hv σ
  have h₂ := hd σ
  have h₃ := neg_abs_le (d σ)
  have h₄ := le_abs_self (d σ)
  simp only [Pi.add_apply]
  constructor <;> linarith [h₁.1, h₁.2]

/-- A site within `5h` of the centre `Ly` of a block is the first corner of a plaquette of the
cube of half-width `6L` around `Ly`, the cube of Supplement `lem:regular-averages`(ii). -/
theorem plaqIn_boxR_of_dinf_le {n : ℕ} [NeZero n] {y z : Site n} (hz : dinf z y ≤ 5 * h)
    (μ ν : Fin 4) : PlaqIn (boxR y (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) μ ν z := by
  have hμ := dinf_add_unit z μ
  have hν := dinf_add_unit z ν
  have hμν := dinf_add_unit (z + unit n μ) ν
  have t₁ := dinf_triangle (z + unit n μ) z y
  have t₂ := dinf_triangle (z + unit n ν) z y
  have t₃ := dinf_triangle (z + unit n μ + unit n ν) (z + unit n μ) y
  refine ⟨mem_boxR_of_dinf_le ?_, mem_boxR_of_dinf_le ?_, mem_boxR_of_dinf_le ?_,
    mem_boxR_of_dinf_le ?_⟩ <;> push_cast <;> omega

/-- The blocks within `2L` of the centre `Ly` of a block lie in the cube of half-width `6L` around
`Ly`, the cube of Supplement `lem:regular-averages`(ii). -/
theorem regB_ofs_up_subset_cube (y : Site (nn h m k (j + 1))) {d : Fin 4 → ℤ}
    (hd : ∀ σ, |d σ| ≤ 2 * ((2 * h + 1 : ℕ) : ℤ)) :
    RegB (ofs (up h m k j y) d) h ⊆ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) :=
  regB_ofs_subset_cube _ fun σ ↦ by have := hd σ; push_cast at this ⊢; omega

/-- **The blocks of the bonds `(y, κ)` and `(y + e_μ, κ)` of `T^{(j+1)}`**, those of their two
ends, lie in the cube of half-width `6L` around `Ly` (Supplement `lem:regular-averages`(ii)). -/
theorem regB_bond_subset_cube (hj : j < k) (y : Site (nn h m k (j + 1))) (μ κ : Fin 4) :
    RegB (up h m k j y) h ⊆ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) ∧
      RegB (cPlus (up h m k j y) κ h) h ⊆ boxR (up h m k j y)
        (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) ∧
      RegB (up h m k j (y + unit _ μ)) h ⊆ boxR (up h m k j y)
        (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) ∧
      RegB (cPlus (up h m k j (y + unit _ μ)) κ h) h ⊆ boxR (up h m k j y)
        (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) := by
  have hs (σ τ : Fin 4) : |(Pi.single σ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) τ| ≤
      ((2 * h + 1 : ℕ) : ℤ) := by
    rw [Pi.single_apply]
    split_ifs <;> simp only [Nat.abs_cast, abs_zero, le_refl, Nat.cast_nonneg]
  rw [← cPlus_up hj y μ]
  have h0 (σ : Fin 4) : |(0 : Fin 4 → ℤ) σ| ≤ 2 * ((2 * h + 1 : ℕ) : ℤ) := by
    rw [Pi.zero_apply, abs_zero]
    positivity
  refine ⟨by simpa only [ofs_zero] using regB_ofs_up_subset_cube (j := j) y h0,
    regB_ofs_up_subset_cube y fun σ ↦ (hs κ σ).trans (by omega),
    regB_ofs_up_subset_cube y fun σ ↦ (hs μ σ).trans (by omega), ?_⟩
  rw [cPlus, cPlus, ofs_ofs]
  exact regB_ofs_up_subset_cube y fun σ ↦ (abs_add_le _ _).trans (by linarith [hs μ σ, hs κ σ])

end Cube

/-! ### A gauge near `1` on a cube -/

namespace MultiscaleAverages

/-- **The local gauge on a cube** (Core `lem:axial-box`): if the plaquettes of the gauge field `V`
on the cube `R` of half-width `w` around `y` are at most `ω`, with `√N (4w) ω ≤ r`, and `‖A‖ ≤ M`
on the bonds of `R`, there are a unitary gauge transformation `u`, a configuration `W` within
`π √N (4w) ω` of `1` on every bond and a form `B` with `‖B‖ ≤ M` on every bond, such that
`V^u = W` and `B = Ad_u A` on the bonds of `R`. The cube must not wrap around the torus. -/
theorem exists_gauge_cube [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} [NeZero n] {V : Config N n}, LatticeKappa.IsGField G V →
      ∀ (y : Site n) (w : ℤ), 0 ≤ w → 2 * w + 2 ≤ n → ∀ {ω M : ℝ}, 0 ≤ ω →
      PlaqBoundHS V (boxR y (fun _ ↦ -w) (fun _ ↦ w)) ω → Real.sqrt N * (4 * w) * ω ≤ r →
      0 ≤ M → ∀ {A : Form1 N n}, (∀ ρ z, z ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) →
        z + unit n ρ ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) → ‖A ρ z‖ ≤ M) →
      ∃ (u : Site n → GLN) (W : Config N n) (B : Form1 N n),
        (∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
        (∀ ρ z, z ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) →
          z + unit n ρ ∈ boxR y (fun _ ↦ -w) (fun _ ↦ w) →
            V.gauge u ρ z = W ρ z ∧ B ρ z = Ad (u z) (A ρ z)) ∧
        (∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ Real.pi * (Real.sqrt N * (4 * w) * ω)) ∧
        ∀ ρ z, ‖B ρ z‖ ≤ M := by
  classical
  obtain ⟨r, hr, H⟩ := ChangeOfBase.exists_localGauge_boxR G hG
  refine ⟨min r (1 / 2), lt_min hr one_half_pos,
    fun {n} _ V hV y w hw hn ω M hω hP hωr hM A hA ↦ ?_⟩
  set R := boxR y (fun _ ↦ -w) (fun _ ↦ w)
  obtain ⟨u, X, hu, hX⟩ := H V y w hw hn (fun μ z _ _ ↦ hV μ z) ω 1 1 hω one_pos zero_le_one
    hP (hωr.trans (min_le_left _ _))
  have hc : Real.pi / 2 * (Real.sqrt N * (4 * w) * ω) ≤ 1 := by
    have := hωr.trans (min_le_right _ _)
    nlinarith [Real.pi_le_four, (by positivity : 0 ≤ Real.sqrt N * (4 * w) * ω)]
  refine ⟨u, fun ρ z ↦ if z ∈ R ∧ z + unit n ρ ∈ R then V.gauge u ρ z else 1,
    fun ρ z ↦ if z ∈ R ∧ z + unit n ρ ∈ R then Ad (u z) (A ρ z) else 0,
    fun z ↦ G.unitary _ (hu z), fun ρ z hz hz' ↦ ⟨(ite_eq_left ⟨hz, hz'⟩).symm,
      ite_eq_left ⟨hz, hz'⟩⟩, fun ρ z ↦ ?_, fun ρ z ↦ ?_⟩
  · dsimp only
    split_ifs with hz
    · obtain ⟨-, hX₁, hXe⟩ := hX ρ z hz.1 hz.2
      rw [one_mul, div_one, one_mul] at hX₁
      rw [hXe, Complex.ofReal_one, mul_one]
      refine (norm_expU_I_smul_sub_one_le_two_mul (hX₁.trans hc)).trans ?_
      linarith
    · rw [Units.val_one, sub_self, norm_zero]
      positivity
  · dsimp only
    split_ifs with hz
    · rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (hu z))]
      exact hA ρ z hz.1 hz.2
    · rwa [norm_zero]

/-! ### Near the trivial configuration -/

/-- **The forward difference of the average near the trivial configuration**: for `W` within `a`
of `1` on every bond, `D_{M(W),μ}(Q(W)B)_ν - D_{1,μ}(Q(1)B)_ν` is at most `C a sup ‖B‖` at the
spacing `1` (Core, `prop:relative-average`(vii), `lem:average-domain`(i)). -/
theorem exists_norm_Dfw_Qstep_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {W' : Config N (nn h m k (j + 1))} {B : Form1 N (nn h m k j)}
        {μ ν : Fin 4} {y : Site (nn h m k (j + 1))} {a M : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ M →
      (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) → (∀ ρ z, ‖B ρ z‖ ≤ M) →
      W' μ y = avgM W (up h m k j y) μ h →
      ‖Dfw 1 W' μ (Qstep h m k j W B ν) y - Dfw 1 1 μ (Qstep h m k j 1 B ν) y‖ ≤ C * a * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  have hL := Lr_pos h
  refine ⟨min c (1 / (1024 * Lr h)), 2 * C + 160 * Lr h * (1 + C * c),
    lt_min hc (by positivity), by positivity, ?_⟩
  intro m k j hn W W' B μ ν y a M ha hac hM hW hB hμ
  have hac₁ : a ≤ c := hac.trans (min_le_left _ _)
  have hac₂ : 1024 * Lr h * a ≤ 1 := by
    have := hac.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hq := hQ hn hac₁ hM hW hB
  have hq₁ : ‖Qstep h m k j W B ν (y + unit _ μ)‖ ≤ (1 + C * c) * M := by
    calc _ ≤ ‖Qstep h m k j 1 B ν (y + unit _ μ)‖ +
          ‖Qstep h m k j W B ν (y + unit _ μ) - Qstep h m k j 1 B ν (y + unit _ μ)‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ M + C * c * M := by
          refine add_le_add (norm_Qstep_one_apply_le hB ν _) ((hq ν _).trans ?_)
          gcongr
      _ = _ := by ring
  have hM' : ‖(W' μ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 40 * (Lr h * a) :=
    hμ ▸ (norm_avgM_sub_one_le _ μ hW hac₂).2
  have h₁ : ‖Dfw 1 W' μ (Qstep h m k j W B ν) y - Dfw 1 1 μ (Qstep h m k j W B ν) y‖ ≤
      4 * (40 * (Lr h * a)) * ((1 + C * c) * M) :=
    norm_Dfw_one_sub_le (by nlinarith) hM' hq₁
  have h₂ : ‖Dfw 1 1 μ (Qstep h m k j W B ν) y - Dfw 1 1 μ (Qstep h m k j 1 B ν) y‖ ≤
      2 * (C * a * M) := by
    have e : Dfw 1 1 μ (Qstep h m k j W B ν) y - Dfw 1 1 μ (Qstep h m k j 1 B ν) y =
        (Qstep h m k j W B ν (y + unit _ μ) - Qstep h m k j 1 B ν (y + unit _ μ)) -
          (Qstep h m k j W B ν y - Qstep h m k j 1 B ν y) := by
      simp only [Dfw, _root_.inv_one, one_smul, Pi.one_apply, Ad_one]
      abel
    rw [e]
    exact (norm_sub_le_of_le (hq _ _) (hq _ _)).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

/-! ### The gauge on the cube of a block and the averages -/

/-- `P ω ≤ b` for `0 ≤ ω ≤ b/(P + 1)`: the thresholds below. -/
private theorem mul_le_of_le_div_add_one {P b ω : ℝ} (hP : 0 ≤ P) (hω : 0 ≤ ω)
    (h : ω ≤ b / (P + 1)) : P * ω ≤ b := by
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith

/-- **A gauge near `1` on a set `R` of sites, for the averages** (Core `lem:axial-box`,
`lem:covariance`(ii), `prop:relative-average`): the gauge transformation `u` is unitary and takes
the configuration `V` and the form `A` on the bonds of `R` to a configuration `W` within `a` of `1`
and a form `B` with `‖B‖ ≤ M`, both bounds on every bond of the lattice, and the linear part `Q` of
the average and the average itself at the blocks in `R` are covariant. -/
structure IsAverageGauge {h m k j : ℕ} (V : Config N (nn h m k j)) (A : Form1 N (nn h m k j))
    (R : Set (Site (nn h m k j))) (a M : ℝ) (u : Site (nn h m k j) → GLN)
    (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) : Prop where
  /-- The gauge transformation is unitary. -/
  unitary : ∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
  /-- `W` is the gauge transform of `V` on the bonds of `R`. -/
  gauge_eq : EqOnBondsOf R (V.gauge u) W
  /-- `B` is the gauge transform of `A` on the bonds of `R`. -/
  form_eq : EqOnBondsOf R B fun ρ z ↦ Ad (u z) (A ρ z)
  /-- `W` is within `a` of `1` on every bond. -/
  norm_sub_one_le : ∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ a
  /-- `‖B‖ ≤ M` on every bond. -/
  norm_form_le : ∀ ρ z, ‖B ρ z‖ ≤ M
  /-- The linear part of the average at a bond with both blocks in `R`. -/
  Qstep_eq : ∀ κ y, RegB (up h m k j y) h ⊆ R → RegB (cPlus (up h m k j y) κ h) h ⊆ R →
    Qstep h m k j W B κ y = Ad (u (up h m k j y)) (Qstep h m k j V A κ y)
  /-- The average at a bond with both blocks in `R`. -/
  avgM_eq : ∀ κ y, RegB (up h m k j y) h ⊆ R → RegB (cPlus (up h m k j y) κ h) h ⊆ R →
    avgM W (up h m k j y) κ h =
      u (up h m k j y) * avgM V (up h m k j y) κ h * (u (cPlus (up h m k j y) κ h))⁻¹

/-- **The gauge on the cube of a block** (Core `lem:axial-box`, for Supplement
`lem:regular-averages`(ii)). There is a number `K`, and for every tolerance `δ > 0` a number
`c > 0`, which depend on `G` and `L = 2h + 1` (and `c` on `δ`) only, with the following property.
Let `V` be a configuration of `T^{(j)}` with values in `G` on the bonds of the cube `R` of
half-width `6L` around the centre `Ly` of a block, whose plaquettes in `R` are at most `ω ≤ c`
(`|·|`), and let `‖A‖ ≤ M` on the bonds of `R`. Then `K ω ≤ δ`, and there is a gauge on `R` in which
`V` is within `K ω` of `1`. -/
theorem exists_isAverageGauge_cube [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
        {ω M : ℝ},
      (∀ ρ z, z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) →
        z + unit _ ρ ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) → V ρ z ∈ G.carrier ∧ ‖A ρ z‖ ≤ M) →
      0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) ω →
      K * ω ≤ δ ∧ ∃ (u : Site (nn h m k j) → GLN) (W : Config N (nn h m k j))
        (B : Form1 N (nn h m k j)), IsAverageGauge V A (boxR (up h m k j y)
          (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)))
          (K * ω) M u W B := by
  obtain ⟨r, hr, hgauge⟩ := exists_gauge_cube G hG
  set w : ℤ := 6 * ((2 * h + 1 : ℕ) : ℤ)
  set P : ℝ := Real.sqrt N * (4 * w)
  set P' : ℝ := 4096 * Real.sqrt N * (2 * h + 1) ^ 2
  have hP : 0 ≤ P := by simp only [P, w]; positivity
  have hK : 0 ≤ Real.pi * P := mul_nonneg Real.pi_pos.le hP
  have hP' : 0 ≤ P' := by simp only [P']; positivity
  refine ⟨Real.pi * P, hK, fun {δ} hδ ↦
    ⟨min (r / (P + 1)) (min (δ / (Real.pi * P + 1)) (1 / (P' + 1))),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩⟩
  intro m k j hj hn V A y ω M hVA hω hωc hM hPl
  have hωr := mul_le_of_le_div_add_one hP hω (hωc.trans (min_le_left _ _))
  have hωδ := mul_le_of_le_div_add_one hK hω
    (hωc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hω' := mul_le_of_le_div_add_one hP' hω
    (hωc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set R := boxR (up h m k j y) (fun _ ↦ -w) (fun _ ↦ w)
  -- `V` agrees on the cube with a gauge field `V₀` of the whole lattice
  obtain ⟨V₀, hV₀, hV₀V⟩ := exists_isGField_eqOn fun ρ z hz hz' ↦ (hVA ρ z hz hz').1
  have hPl₀ := plaqBoundHS_congr hPl hV₀V
  obtain ⟨u, W, B, hu, hWB, hW, hB⟩ := hgauge hV₀ (up h m k j y) w (by positivity) hn hω hPl₀ hωr
    hM fun ρ z hz hz' ↦ (hVA ρ z hz hz').2
  refine ⟨hωδ, u, W, B, hu, fun ρ z hz ↦ ?_, fun ρ z hz ↦ (hWB ρ z hz.1 hz.2).2,
    fun ρ z ↦ (hW ρ z).trans_eq (by ring), hB, fun κ x h₀ h₁ ↦ ?_, fun κ x h₀ h₁ ↦ ?_⟩
  · rw [← (hWB ρ z hz.1 hz.2).1, Config.gauge, Config.gauge, hV₀V ρ z hz]
  · rw [Qstep_apply (V := V), Qlin_congr (by omega) (V' := V₀) (fun ρ x hx ↦
      (hV₀V ρ x ⟨mem_of_inBox h₀ h₁ hx.1, mem_of_inBox h₀ h₁ hx.2⟩).symm) fun _ _ _ ↦ rfl]
    exact Qlin_eq_of_gauge (by omega) hV₀.gauge hu hω' hPl₀
      (fun ρ z hz hz' ↦ (hWB ρ z hz hz').1) h₀ h₁ fun ρ z hz hz' ↦ (hWB ρ z hz hz').2
  · rw [avgM_local (by omega) (V' := V₀) fun ρ x hx hx' ↦
      (hV₀V ρ x ⟨mem_of_inBox h₀ h₁ hx, mem_of_inBox h₀ h₁ hx'⟩).symm]
    exact avgM_eq_of_gauge (by omega) (fun ρ z hz hz' ↦ (hWB ρ z hz hz').1) h₀ h₁

/-- **The forward difference of the average at the trivial configuration** (Supplement
`lem:curl-average`, `lem:regular-averages`(ii)): at the spacing `1` it is at most `L` times the
forward differences of the form on the cube of half-width `6L`. -/
theorem norm_Dfw_Qstep_one_le {h m k j : ℕ} (hj : j < k) {B : Form1 N (nn h m k j)}
    {y : Site (nn h m k (j + 1))} {μ ν : Fin 4} {K : ℝ}
    (hB : ∀ z, PlaqIn (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) μ ν z → ‖Dfw 1 1 μ (B ν) z‖ ≤ K) :
    ‖Dfw 1 1 μ (Qstep h m k j 1 B ν) y‖ ≤ (2 * h + 1 : ℕ) * K := by
  obtain ⟨wt, hwt, hsum, hrad, hrows⟩ := exists_Qstep_one_differences h m k j hj μ ν
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [WalkLocal.Dfw_one_eq hL, ← mul_one ((2 * h + 1 : ℕ) : ℂ), hrows N 1 B y, mul_one, norm_smul,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (Finset.norm_sum_smul_le_of_sum_eq_one
    (fun v _ ↦ hwt v) hsum fun v _ hv ↦ hB _ (plaqIn_boxR_of_dinf_le ?_ μ ν)) (by positivity)
  have := dinf_add_left v 0 (up h m k j y)
  rw [add_zero] at this
  exact this.trans_le (hrad v hv)

/-! ### The average at a gauge field with small plaquettes -/

/-- **The supremum of the average** (Supplement `lem:regular-averages`(ii), the first bound, at a
bond). There are numbers `c > 0` and `C`, which depend on `G` and `L = 2h + 1` only, with the
following property. Let `V` be a configuration of `T^{(j)}` with values in `G` on the bonds of the
cube `R` of half-width `6L` around the centre `Ly` of a block, whose plaquettes in `R` are at most
`ω ≤ c` (`|·|`), and let `‖A‖ ≤ M` on the bonds of `R`. Then `‖(Q(V)A)(y, κ)‖ ≤ M + C ω M`. -/
theorem exists_norm_Qstep_le_of_plaqBoundHS [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
        {ω M : ℝ},
      (∀ ρ z, z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) →
        z + unit _ ρ ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) → V ρ z ∈ G.carrier ∧ ‖A ρ z‖ ≤ M) →
      0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) ω →
      ∀ κ, ‖Qstep h m k j V A κ y‖ ≤ M + C * ω * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  obtain ⟨K, hK, hcube⟩ := exists_isAverageGauge_cube G hG h
  obtain ⟨c, hc, hcube⟩ := hcube hc₁
  refine ⟨c, C₁ * K, hc, mul_nonneg hC₁ hK, ?_⟩
  intro m k j hj hn V A y ω M hVA hω hωc hM hPl κ
  obtain ⟨ha, u, W, B, hg⟩ := hcube hj hn hVA hω hωc hM hPl
  obtain ⟨hR₀, hR₁, -, -⟩ := regB_bond_subset_cube hj y κ κ
  calc ‖Qstep h m k j V A κ y‖ = ‖Qstep h m k j W B κ y‖ := by
        rw [hg.Qstep_eq κ y hR₀ hR₁, SupportCont.opNorm_Ad_unitary (hg.unitary _)]
    _ ≤ ‖Qstep h m k j 1 B κ y‖ + ‖Qstep h m k j W B κ y - Qstep h m k j 1 B κ y‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ M + C₁ * (K * ω) * M :=
        add_le_add (norm_Qstep_one_apply_le hg.norm_form_le κ y)
          (hQ (by omega) ha hM hg.norm_sub_one_le hg.norm_form_le κ y)
    _ = M + C₁ * K * ω * M := by ring

namespace IsAverageGauge

variable {h m k j : ℕ} {V W : Config N (nn h m k j)} {A B : Form1 N (nn h m k j)}
  {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a M : ℝ} {μ ν : Fin 4}

/-- The fine difference has the same norm in the local gauge on every cell of the region
(Core `lem:covariance` (ii), Supplement `lem:regular-averages` (ii)). -/
theorem norm_Dfw_eq {R : Set (Site (nn h m k j))} (hg : IsAverageGauge V A R a M u W B)
    {z : Site (nn h m k j)} (hz : PlaqIn R μ ν z) :
    ‖Dfw 1 W μ (B ν) z‖ = ‖Dfw 1 V μ (A ν) z‖ := by
  rw [Dfw_one_eq_Ad (V := V) (f := A ν) u (hg.gauge_eq μ z ⟨hz.1, hz.2.1⟩).symm
    (hg.form_eq ν z ⟨hz.1, hz.2.2.1⟩) (hg.form_eq ν _ ⟨hz.2.1, hz.2.2.2⟩),
    SupportCont.opNorm_Ad_unitary (hg.unitary _)]

/-- Covariance of the difference of the linear average on a coarse bond in the cube gauge
(Supplement `lem:regular-averages` (ii)). Only the average on the differencing bond is needed. -/
theorem Dfw_Qstep_eq {y : Site (nn h m k (j + 1))}
    (hg : IsAverageGauge V A (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) a M u W B)
    (hj : j < k) {V' W' : Config N (nn h m k (j + 1))}
    (hV' : V' μ y = avgM V (up h m k j y) μ h) (hW' : W' μ y = avgM W (up h m k j y) μ h) :
    Dfw 1 W' μ (Qstep h m k j W B ν) y =
      Ad (u (up h m k j y)) (Dfw 1 V' μ (Qstep h m k j V A ν) y) := by
  obtain ⟨hR₀, hR₁, hR₂, hR₃⟩ := regB_bond_subset_cube hj y μ ν
  have hRμ := (regB_bond_subset_cube hj y μ μ).2.1
  refine Dfw_one_eq_Ad (fun z ↦ u (up h m k j z)) ?_
    (hg.Qstep_eq ν y hR₀ hR₁) (hg.Qstep_eq ν _ hR₂ hR₃)
  rw [hW', hg.avgM_eq μ y hR₀ hRμ, hV', cPlus_up hj]

end IsAverageGauge

end MultiscaleAverages

end CoreLean
