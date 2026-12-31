module

public import CoreLean.SF5a
public import CoreLean.SS4b
public import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.BondDisplacement
public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Core.SmoothGaugeCurvature
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder

/-!
# The transport of the curl of a form to a parallel plaquette

Let `p' = p_{μν}(y)` be a plaquette of `T^{(j+1)}` with the corner `y₀` on `T^{(j)}`.  The average
`Q^{(2)}(V)F` of a `2`-form (`eq:two-form-average`) at `p'` is a mean of the values of `F` at the
plaquettes of the box `Δ(p')`, transported to `y₀` along the axial paths `τ`.  If the first
differences of `F` along the bonds near `y₀` are at most `c`, every such value lies within
`6 L c` of `F(y₀)`, `L = 2h + 1`, and so does the mean.  Hence `(Q^{(2)}(V)F)(p')` and the value
`Ad_{V(τ_z)} F(z)` transported from any corner `z` of the box differ by at most `12 L c`.

For `F = D_V ξ` the first differences are read off the Hölder condition of `ξ` along single bonds
(Supplement, `lem:artefact-increment`), which gives the first step of the proof of
`eq:increment-forms`.  The second compares the curl of the moved field `Y` of the run A with
`Q^{(2)}(V) D_V ξ` (`lem:curl-average`, `lem:moved-average`(iii)), and the third the components
`Y_κ(y)` with the transported `Ad_{V(τ_z)} ξ_κ(z)`, through the axial gauge of the box.

## Main statements

* `CoreLean.WilsonLoop.norm_Ad_uG_sub_le`: the value at a point of the box transported along the
  axial path is within `6 L c` of the value at `y₀`.
* `CoreLean.MultiscaleAverages.norm_Q2step_sub_Ad_uG_le`: the average `Q^{(2)}(V)F` at `p'` is
  within `12 L c` of the value transported from any point of `Δ(p')`.
* `CoreLean.MultiscaleAverages.sq_mul_norm_Q2step_D1_sub_le`: Supplement, the proof of
  `eq:increment-forms`, the estimate of `Q^{(2)}_1 D_V ξ` from the Hölder condition.
* `CoreLean.MultiscaleAverages.exists_sq_mul_norm_D1_firstMovedField_sub_le`: the curl of `Y` at
  `p'` is within `C ϱ² a₀/t` of `Q^{(2)}(V) D_V ξ`.
* `CoreLean.MultiscaleAverages.exists_mul_norm_firstMovedField_sub_Ad_uG_le`: `Y_μ(y)` and
  `Y_ν(y)` are within `C ϱ a₀/t` of `Ad_{V(τ_z)} ξ_μ(z)`, `Ad_{V(τ_z)} ξ_ν(z)`.

## Implementation notes

* **The paths.**  The source compares the axial path `γ_{p''}` with `τ_z` followed by a shortest
  path from `z` to the first corner of `p''`; the two differ by a closed path in `Δ(p')`, whose
  holonomy is controlled by the plaquettes.  Here both values are compared with the value at
  `y₀` by telescoping along the axial paths themselves (`Transports.path_cov_sum`),
  with the Hölder condition read along single bonds only.  This needs no bound of the plaquettes
  and no shortest path of more than one bond, at the price of the constant `24 L` in the place of
  `2 · 6^β`.
* **The commutators.**  The source compares `Y` with `ξ` through `prop:relative-average`(v); here
  `V` is put in the axial gauge of the box (`exists_axialGauge_form`), in which the average of
  `ξ` is that of a gauge-fixed form and `prop:relative-average`(vii) applies.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:artefact-increment` and its proof,
  `eq:increment-forms`, `eq:two-form-average`, `lem:average-curvature`, `lem:curl-average`,
  `lem:moved-average`.
* Core, `prop:relative-average`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Blocks LatticePaths RegularAverages Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A box of sites grows with its bounds. -/
theorem LatticePaths.boxR_mono {n : ℕ} {y : Site n} {lo hi lo' hi' : Fin 4 → ℤ} (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') : boxR y lo hi ⊆ boxR y lo' hi' := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, fun σ ↦ ⟨(hlo σ).trans (hv σ).1, (hv σ).2.trans (hhi σ)⟩, rfl⟩

/-- A site of a box whose bounds lie in `[-d, d]` is within the `ℓ^∞`-distance `d` of its corner. -/
theorem LatticePaths.dinf_le_of_mem_boxR_of_bounds {n : ℕ} [NeZero n] {y z : Site n}
    {lo hi : Fin 4 → ℤ} {d : ℕ} (hz : z ∈ boxR y lo hi) (hd : ∀ σ, -(d : ℤ) ≤ lo σ ∧ hi σ ≤ d) :
    dinf z y ≤ d := by
  obtain ⟨v, hv, rfl⟩ := hz
  have := GridMaps.dinf_ofs_le' y (w := v) (u := 0) (B := d) fun σ ↦ by
    have := hv σ
    have := hd σ
    rw [Pi.zero_apply, sub_zero, abs_le]
    omega
  rwa [ofs_zero] at this

/-- **The difference of two commutators** in the unit `t`: if `t ‖Y‖, t ‖X'‖ ≤ ϱ` and
`t ‖X - X'‖, t ‖Y - Y'‖ ≤ ε`, then `t² ‖[X, Y] - [X', Y']‖ ≤ 4 ϱ ε`. -/
theorem sq_mul_norm_brk_sub_brk_le {X Y X' Y' : Mat} {t ρ ε : ℝ} (ht : 0 ≤ t)
    (hY : t * ‖Y‖ ≤ ρ) (hX' : t * ‖X'‖ ≤ ρ) (hX : t * ‖X - X'‖ ≤ ε) (hY' : t * ‖Y - Y'‖ ≤ ε) :
    t ^ 2 * ‖brk X Y - brk X' Y'‖ ≤ 4 * ρ * ε := by
  have e : brk X Y - brk X' Y' = brk (X - X') Y + brk X' (Y - Y') := by
    simp only [brk]
    noncomm_ring
  have hε : 0 ≤ ε := (mul_nonneg ht (norm_nonneg _)).trans hX
  have hρ : 0 ≤ ρ := (mul_nonneg ht (norm_nonneg _)).trans hY
  rw [e]
  calc t ^ 2 * ‖brk (X - X') Y + brk X' (Y - Y')‖ ≤
        2 * ((t * ‖X - X'‖) * (t * ‖Y‖)) + 2 * ((t * ‖X'‖) * (t * ‖Y - Y'‖)) := by
        refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (norm_brk_le _ _) (norm_brk_le _ _))) (sq_nonneg t)).trans_eq ?_
        ring
    _ ≤ 2 * (ε * ρ) + 2 * (ρ * ε) := by gcongr
    _ = 4 * ρ * ε := by ring

namespace WilsonLoop

variable {n : ℕ} [NeZero n] {h : ℕ} {y₀ z : Site n} {μ ν : Fin 4}

/-- **The Hölder condition along a bond**: a bound of `Ad_{U(γ)} f(x + e_l) - f(x)` along every
shortest path `γ` from `x` to `x + e_l` bounds the difference along the bond `(x, l)`, on a torus
of the side at least three. -/
theorem norm_Ad_sub_le_of_forall_isShortest (hn : 2 < n) {U : Config N n} {f : Site n → Mat}
    {x : Site n} {l : Fin 4} {ε : ℝ}
    (H : ∀ γ, IsShortest x (x + unit n l) γ → ‖Ad (U.hol γ) (f (x + unit n l)) - f x‖ ≤ ε) :
    ‖Ad (U l x) (f (x + unit n l)) - f x‖ ≤ ε := by
  have := H [⟨x, l, true⟩] ⟨⟨rfl, trivial⟩, rfl, (d1_site_plus hn ⟨x, l, true⟩).symm⟩
  rwa [show U.hol [⟨x, l, true⟩] = U l x from mul_one _] at this

/-- **The transport along the axial path** to a point `z` with the offsets
`-h ≤ (z - y₀)_σ ≤ 3h + 1` from `y₀`: if the first differences
`Ad_{U(x, x + e_κ)} f(x + e_κ) - f(x)` of a function `f` of
the sites are at most `c` along the bonds with both ends within `3h + 1` of `y₀`, then
`‖Ad_{U(τ_z)} f(z) - f(y₀)‖ ≤ 6 (2h + 1) c`. -/
theorem norm_Ad_uG_sub_le {U : Config N n} (hU : U.IsGaugeField) (f : Site n → Mat) {c : ℝ}
    (hz : ∀ σ, AxialReference.rep y₀ h z σ ≤ 3 * h + 1)
    (hstep : ∀ κ x, dinf x y₀ ≤ 3 * h + 1 → dinf (x + unit n κ) y₀ ≤ 3 * h + 1 →
      ‖Ad (U κ x) (f (x + unit n κ)) - f x‖ ≤ c) :
    ‖Ad (uG U y₀ h z) (f z) - f y₀‖ ≤ 6 * (2 * h + 1) * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hstep 0 y₀ (by simp)
    ((dinf_add_unit y₀ 0).trans (by omega)))
  obtain ⟨hlen, hsites⟩ := length_stair_rep_le hz
  obtain ⟨hpath, hend⟩ := chain_endpt_stair y₀ (AxialReference.rep y₀ h z) [0, 1, 2, 3] 0
  rw [ofs_zero, zero_add, offs_perm _ (List.Perm.refl _), StraightExtension.ofs_rep,
    SFBounds.endpt_eq_pend] at hend
  rw [ofs_zero] at hpath
  have H := path_cov_sum hU f (X := {x | dinf x y₀ ≤ 3 * h + 1}) hstep
    (RetainedSmallField.chain_isPath' hpath) hsites
  rw [hend] at H
  refine H.trans ?_
  have hlen' : (((stair y₀ (AxialReference.rep y₀ h z) [0, 1, 2, 3] 0).length : ℕ) : ℝ) ≤
      6 * (2 * h + 1) := by exact_mod_cast hlen
  exact mul_le_mul_of_nonneg_right hlen' hc

/-- **The values transported from two points of the box** `Δ(p')` along the axial paths differ by at
most `12 (2h + 1) c`, under the hypotheses of `norm_Ad_uG_sub_le`. -/
theorem norm_Ad_uG_sub_Ad_uG_le {U : Config N n} (hU : U.IsGaugeField) (f : Site n → Mat)
    {c : ℝ} {z' : Site n} (hz : ∀ σ, AxialReference.rep y₀ h z σ ≤ 3 * h + 1)
    (hz' : ∀ σ, AxialReference.rep y₀ h z' σ ≤ 3 * h + 1)
    (hstep : ∀ κ x, dinf x y₀ ≤ 3 * h + 1 → dinf (x + unit n κ) y₀ ≤ 3 * h + 1 →
      ‖Ad (U κ x) (f (x + unit n κ)) - f x‖ ≤ c) :
    ‖Ad (uG U y₀ h z') (f z') - Ad (uG U y₀ h z) (f z)‖ ≤ 12 * (2 * h + 1) * c := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f y₀) _).trans ?_
  rw [norm_sub_rev (f y₀)]
  linarith [norm_Ad_uG_sub_le hU f hz hstep, norm_Ad_uG_sub_le hU f hz' hstep]

end WilsonLoop

namespace MultiscaleAverages

open WilsonLoop RelativeAverage BlockHolonomies

variable {h m k j : ℕ} {μ ν : Fin 4}

/-- **The average of a `2`-form against a transported value** (Supplement, `eq:two-form-average`):
if the first differences of `F_{μν}` along the bonds within `3h + 1` of the corner `y₀` of
`p' = p_{μν}(y)` are at most `c`, then `(Q^{(2)}(V)F)(p')` is within `12 (2h + 1) c` of the value
`Ad_{V(τ_z)} F_{μν}(z)` transported from any point `z` of the box `Δ(p')`. -/
theorem norm_Q2step_sub_Ad_uG_le (hn : 4 * h + 4 ≤ nn h m k j) {V : Config N (nn h m k j)}
    (hV : V.IsGaugeField) (F : Form2 N (nn h m k j)) (hμν : μ ≠ ν)
    {y : Site (nn h m k (j + 1))} {z : Site (nn h m k j)}
    (hz : z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) {c : ℝ}
    (hstep : ∀ κ x, dinf x (up h m k j y) ≤ 3 * h + 1 →
      dinf (x + unit _ κ) (up h m k j y) ≤ 3 * h + 1 →
      ‖Ad (V κ x) (F μ ν (x + unit _ κ)) - F μ ν x‖ ≤ c) :
    ‖Q2step h m k j V F μ ν y - Ad (uG V (up h m k j y) h z) (F μ ν z)‖ ≤
      12 * (2 * h + 1) * c := by
  rw [Q2step_apply]
  exact norm_inv_sq_smul_meanTransport_sub_le (by omega) fun x s hs t ht ↦
    norm_Ad_uG_sub_Ad_uG_le hV (F μ ν) (rep_le_of_mem_boxR_hiD (by omega) hz)
      (rep_le_of_mem_boxR_hiD (by omega)
        (plaqIn_translate hμν (BlockPaths.offP_inM h x) hs ht).1) hstep

/-- **The curl against a transported curl** (Supplement, the proof of `eq:increment-forms`): if the
transported first differences of the differences `D_{V,κ} ξ_λ` along the bonds within `3h + 1` of
the corner `y₀` of `p' = p_{μν}(y)` are at most `ϱ (a/t)^β` in the unit `t`, then
`t² ‖(Q^{(2)}(V) D_V ξ)(p') - Ad_{V(τ_z)} (D_V ξ)(p)‖ ≤ 24 (2h + 1) ϱ (a/t)^β` for every plaquette
`p = p_{μν}(z)` with `z` in the box `Δ(p')`.  The Hölder condition of `lem:artefact-increment` gives
the hypothesis along single bonds (`sq_mul_norm_Ad_Dfw_sub_le_of_holder`). -/
theorem sq_mul_norm_Q2step_D1_sub_le (hn : 4 * h + 4 ≤ nn h m k j) {V : Config N (nn h m k j)}
    (hV : V.IsGaugeField) (ξ : Form1 N (nn h m k j)) (hμν : μ ≠ ν)
    {y : Site (nn h m k (j + 1))} {z : Site (nn h m k j)}
    (hz : z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) {a t ρ β : ℝ}
    (hH : ∀ κ κ' l x, dinf x (up h m k j y) ≤ 3 * h + 1 →
      dinf (x + unit _ l) (up h m k j y) ≤ 3 * h + 1 →
      t ^ 2 * ‖Ad (V l x) (Dfw (a : ℂ) V κ (ξ κ') (x + unit _ l)) - Dfw (a : ℂ) V κ (ξ κ') x‖ ≤
        ρ * (a / t) ^ β) :
    t ^ 2 * ‖Q2step h m k j V (D1 (a : ℂ) V ξ) μ ν y -
        Ad (uG V (up h m k j y) h z) (D1 (a : ℂ) V ξ μ ν z)‖ ≤
      24 * (2 * h + 1) * (ρ * (a / t) ^ β) := by
  rcases eq_or_lt_of_le (sq_nonneg t) with ht | ht
  · rw [← ht, zero_mul]
    have := (mul_nonneg (sq_nonneg t) (norm_nonneg _)).trans (hH 0 0 0 (up h m k j y) (by simp)
      ((dinf_add_unit _ 0).trans (by omega)))
    positivity
  have hstep (l : Fin 4) (x : Site (nn h m k j)) (hx : dinf x (up h m k j y) ≤ 3 * h + 1)
      (hx' : dinf (x + unit _ l) (up h m k j y) ≤ 3 * h + 1) :
      ‖Ad (V l x) (D1 (a : ℂ) V ξ μ ν (x + unit _ l)) - D1 (a : ℂ) V ξ μ ν x‖ ≤
        2 * (ρ * (a / t) ^ β) / t ^ 2 := by
    have e : Ad (V l x) (D1 (a : ℂ) V ξ μ ν (x + unit _ l)) - D1 (a : ℂ) V ξ μ ν x =
        (Ad (V l x) (Dfw (a : ℂ) V μ (ξ ν) (x + unit _ l)) - Dfw (a : ℂ) V μ (ξ ν) x) -
          (Ad (V l x) (Dfw (a : ℂ) V ν (ξ μ) (x + unit _ l)) - Dfw (a : ℂ) V ν (ξ μ) x) := by
      simp only [D1, Ad_sub]
      abel
    rw [e, le_div_iff₀ ht, two_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht.le).trans ?_
    rw [add_mul, mul_comm, mul_comm _ (t ^ 2)]
    exact add_le_add (hH μ ν l x hx hx') (hH ν μ l x hx hx')
  have ht₀ : t ≠ 0 := by rintro rfl; simp at ht
  refine (mul_le_mul_of_nonneg_left (norm_Q2step_sub_Ad_uG_le hn hV _ hμν hz hstep)
    ht.le).trans_eq ?_
  field_simp
  ring

/-- The two boxes of the bond `(y₀, μ)` and of its translate by `L e_ν`, `ν ≠ μ`, which the
remainder of the average reads (Supplement, `lem:moved-average`(iii)), lie within `3h + 1` of
`y₀`. -/
theorem dinf_le_of_mem_boxR_union_cPlus {n : ℕ} [NeZero n] {y₀ z : Site n} (hμν : μ ≠ ν)
    (hz : z ∈ Set.union (boxR y₀ (loD h) (hiD h μ μ))
      (boxR (RelativeAverage.cPlus y₀ ν h) (loD h) (hiD h μ μ))) : dinf z y₀ ≤ 3 * h + 1 := by
  rcases hz with hz | ⟨v, hv, rfl⟩
  · refine LatticePaths.dinf_le_of_mem_boxR_of_bounds hz fun σ ↦ ?_
    simp only [loD, hiD]
    split_ifs <;> omega
  · rw [RelativeAverage.cPlus, ofs_ofs]
    refine LatticePaths.dinf_le_of_mem_boxR_of_bounds ⟨_, fun σ ↦ ⟨le_rfl, le_rfl⟩, rfl⟩
      fun σ ↦ ?_
    have := hv σ
    simp only [loD, hiD, or_self, Pi.add_apply] at this ⊢
    by_cases hσ : σ = ν
    · subst hσ
      rw [Pi.single_eq_same]
      push_cast
      omega
    · rw [Pi.single_eq_of_ne hσ, zero_add]
      split_ifs at this <;> omega

local notation "toRunA" => Site.cast (nn_succ_succ _ _ _ 0)
local notation "M₁" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- **The curl of the moved field** (Supplement, the proof of `eq:increment-forms`):
`D_Ũ Y(ξ) = Q^{(2)}_1 D_V ξ + R₁ ξ + D_Ũ r₁(ξ)`, where the last two terms are at most
`C ϱ² (a₀/t) t⁻²`.  Here `Ũ = M(V)` and `Y(ξ) = Q₁ξ + r₁(ξ)` (`firstMovedField_eq`); the first
comparison is `lem:curl-average` (`exists_norm_D1_Qstep_sub_Q2step_le`) with the bound
`ϱ (a/t)²` of the plaquettes of the box of `p'`, the second `lem:moved-average`(iii)
(`exists_norm_grad_firstRemainder_le`, at the unitary group: the averages do not depend on `G`).
The hypotheses are read at the base sites within `3h + 1` of the corner `y₀` of `p'`. -/
theorem exists_sq_mul_norm_D1_firstMovedField_sub_le [NeZero N] (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), V.IsGaugeField →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)) {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t →
      0 ≤ ρ → ρ ≤ c → ∀ (y : Site (nn h m (k + 1) 1)) {μ ν : Fin 4}, μ ≠ ν →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ) →
      t ^ 2 * ‖D1 ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (M₁ V) (firstMovedField V a ξ) μ ν
          (toRunA y) - Q2step h m (k + 1) 0 V (D1 (a : ℂ) V ξ) μ ν y‖ ≤
        C * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, Hcurl⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, Hrem⟩ := exists_norm_grad_firstRemainder_le
    (RetainedUnit.unitaryGauge (N := N)) RetainedUnit.unitaryGauge_isClosed h hh
  refine ⟨min (min c₁ c₂) 1, C₁ + 2 * C₂, by positivity, by positivity, ?_⟩
  intro m k hmk V hV ξ a t ρ ha hat hρ hρc y μ ν hμν hP hξ
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃⟩ : (ρ ≤ c₁ ∧ ρ ≤ c₂) ∧ ρ ≤ 1 := by simpa only [le_min_iff] using hρc
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.le_add_left 1 (2 * h)
  have ht : 0 < t := (mul_pos (by positivity) ha).trans_le hat
  have hat' : a ≤ t := (le_mul_of_one_le_left ha.le hL₁).trans hat
  have hq : a / t ≤ 1 := (div_le_one ht).2 hat'
  have hq' : a / t ≤ L * a / t := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) hL₁
  set y₀ := up h m (k + 1) 0 y
  set ω := ρ * (a / t) ^ 2 with hω
  have hω₀ : 0 ≤ ω := by positivity
  have hω₁ : ω ≤ ρ := mul_le_of_le_one_right hρ (pow_le_one₀ (by positivity) hq)
  have hbox {z} (hz : z ∈ boxR y₀ (loD h) (hiD h μ ν)) : dinf z y₀ ≤ 3 * h + 1 :=
    dinf_le_of_rep_le (by omega) (rep_le_of_mem_boxR_hiD (by omega) hz)
  have hξ₁ (κ z) (hz : dinf z y₀ ≤ 3 * h + 1) : t * ‖ξ κ z‖ ≤ ρ :=
    le_of_add_le_of_nonneg_left (hξ κ 0 z hz) (by positivity)
  have hξ₂ (κ κ' z) (hz : dinf z y₀ ≤ 3 * h + 1) : t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ :=
    le_of_add_le_of_nonneg_right (hξ κ κ' z hz) (by positivity)
  -- the spacing of `T^{(0)}`
  have hsp : ((L * a : ℝ) : ℂ) = (a : ℂ) * ((2 * h + 1 : ℕ) : ℂ) := by
    rw [hL]
    push_cast
    ring
  rw [hsp, firstMovedField_eq V (a : ℂ) ξ (by exact_mod_cast ha.ne'), D1_add, add_sub_right_comm]
  -- `lem:curl-average`
  set V' := Mcfg h m (k + 1) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) 0 V
  have hcurl := Hcurl (Nat.succ_pos k) hn hV (V' := V') (A := ξ) (y := y) (a : ℂ) hμν hω₀
    (hω₁.trans hρ₁) (by positivity : 0 ≤ ρ / t) (fun κ κ' x hx ↦ hP κ κ' x (hbox hx.1))
    (Mcfg_LogM h m (k + 1) 0 V μ y) (Mcfg_LogM h m (k + 1) 0 V ν y)
    fun κ x hx _ ↦ (le_div_iff₀' ht).2 (hξ₁ κ x (hbox hx))
  -- `lem:moved-average`(iii)
  have hωc₂ : ω ≤ c₂ * (L * a / t) := by
    have h₁ : ω ≤ ρ * (a / t) := by
      rw [hω, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hq) hρ
    exact h₁.trans (mul_le_mul hρ₂ hq' (by positivity) hc₂.le)
  have hrem (κ κ' : Fin 4) (hκκ' : κ ≠ κ') :
      t ^ 2 * ‖gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (κ', κ)
        (toRunA y)‖ ≤ C₂ * L⁻¹ ^ 2 * (L * a / t) * ρ ^ 2 :=
    (Hrem hmk V hV a t ρ ω ha hat hρ ((mul_le_of_le_one_left hρ hq).trans hρ₂)
      hωc₂ ξ κ κ' y
      (fun i i' x hx ↦ hP i i' x (dinf_le_of_mem_boxR_union_cPlus hκκ' hx.1))
      (fun i x hx _ ↦ hξ₁ i x (dinf_le_of_mem_boxR_union_cPlus hκκ' hx))
      fun i x hx ↦ hξ₂ i κ' x (dinf_le_of_mem_boxR_union_cPlus hκκ' hx.1)).2.2
  have hL₂ : L⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL₁)
  have hrem' (κ κ' : Fin 4) (hκκ' : κ ≠ κ') :
      t ^ 2 * ‖gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (κ', κ)
        (toRunA y)‖ ≤ C₂ * ρ ^ 2 * (L * a / t) :=
    (hrem κ κ' hκκ').trans <| by
      calc C₂ * L⁻¹ ^ 2 * (L * a / t) * ρ ^ 2 ≤ C₂ * 1 * (L * a / t) * ρ ^ 2 := by gcongr
        _ = C₂ * ρ ^ 2 * (L * a / t) := by ring
  have e₁ : D1 ((a : ℂ) * (2 * h + 1 : ℕ)) (M₁ V) (firstQ V ξ) μ ν (toRunA y) =
      D1 ((a : ℂ) * (2 * h + 1 : ℕ)) V' (Qstep h m (k + 1) 0 V ξ) μ ν y :=
    D1_cast _ _ V' _ μ ν y
  have e₂ : D1 ((a : ℂ) * (2 * h + 1 : ℕ)) (M₁ V) (firstRemainder V a ξ) μ ν (toRunA y) =
      gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (μ, ν) (toRunA y) -
        gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (ν, μ) (toRunA y) := by
    rw [mul_comm]
    exact D1_eq_gradU_sub _ _ _ μ ν _
  rw [e₁, e₂]
  have hcurl' : t ^ 2 * ‖D1 ((a : ℂ) * (2 * h + 1 : ℕ)) V' (Qstep h m (k + 1) 0 V ξ) μ ν y -
      Q2step h m (k + 1) 0 V (D1 (a : ℂ) V ξ) μ ν y‖ ≤ C₁ * ρ ^ 2 * (L * a / t) := by
    refine (mul_le_mul_of_nonneg_left hcurl (sq_nonneg t)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le, hω]
    have e : t ^ 2 * (C₁ * (ρ * (a / t) ^ 2) * a⁻¹ * (ρ / t)) = C₁ * ρ ^ 2 * (a / t) := by
      field_simp
    rw [e]
    gcongr
  calc _ ≤ t ^ 2 * ‖D1 ((a : ℂ) * (2 * h + 1 : ℕ)) V' (Qstep h m (k + 1) 0 V ξ) μ ν y -
          Q2step h m (k + 1) 0 V (D1 (a : ℂ) V ξ) μ ν y‖ +
        (t ^ 2 * ‖gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (μ, ν)
          (toRunA y)‖ +
        t ^ 2 * ‖gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (ν, μ)
          (toRunA y)‖) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add le_rfl (norm_sub_le _ _))) (sq_nonneg t)
    _ ≤ C₁ * ρ ^ 2 * (L * a / t) + (C₂ * ρ ^ 2 * (L * a / t) + C₂ * ρ ^ 2 * (L * a / t)) :=
        add_le_add hcurl' (add_le_add (hrem' ν μ hμν.symm) (hrem' μ ν hμν))
    _ = _ := by ring

/-- **The moved field against the transported form** (Supplement, the proof of
`eq:increment-forms`, "For the commutators"): for a direction `κ ∈ {μ, ν}` of `p' = p_{μν}(y)` and a
point `z` of the box `Δ(p')`, `t ‖Y(ξ)_κ(y) - Ad_{V(τ_z)} ξ_κ(z)‖ ≤ C ϱ (a₀/t)`.  The source
compares
`Q₁ξ` with the straight average (Core, `prop:relative-average`(v)); here, in the axial gauge of the
box (`exists_axialGauge_form`), `Q₁ξ` is the average `Q(W)B` of a configuration `W` within `C ω` of
`1`, hence within `C ω ‖ξ‖` of the plain mean `Q(1)B` of the transported values `Ad_{V(τ_w)} ξ_κ(w)`
(Core, `prop:relative-average`(vii)); these lie within `12 L a ϱ t⁻²` of the value at `z`
(`norm_Ad_uG_sub_Ad_uG_le`), and `r₁(ξ)` is of the second order (`lem:moved-average`(iii)). -/
theorem exists_mul_norm_firstMovedField_sub_Ad_uG_le [NeZero N] (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), V.IsGaugeField →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)) {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t →
      0 ≤ ρ → ρ ≤ c → ∀ (y : Site (nn h m (k + 1) 1)) {μ ν : Fin 4}, μ ≠ ν →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ) →
      ∀ κ, (κ = μ ∨ κ = ν) → ∀ z ∈ boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ ν),
        t * ‖firstMovedField V a ξ κ (toRunA y) - Ad (uG V (up h m (k + 1) 0 y) h z) (ξ κ z)‖ ≤
          C * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by
  obtain ⟨c₃, C₃, hc₃, hC₃, HQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  obtain ⟨c₁, hc₁, hthr⟩ := exists_axialGauge_threshold N h hc₃
  obtain ⟨c₂, C₂, hc₂, hC₂, Hrem⟩ := exists_norm_grad_firstRemainder_le
    (RetainedUnit.unitaryGauge (N := N)) RetainedUnit.unitaryGauge_isClosed h hh
  set K : ℝ := (8 * h + 2 : ℕ) * Real.sqrt N with hK
  refine ⟨min (min c₁ c₂) 1, C₃ * K + 12 + C₂, by positivity, by positivity, ?_⟩
  intro m k hmk V hV ξ a t ρ ha hat hρ hρc y μ ν hμν hP hξ κ hκ z hz
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃⟩ : (ρ ≤ c₁ ∧ ρ ≤ c₂) ∧ ρ ≤ 1 := by simpa only [le_min_iff] using hρc
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.le_add_left 1 (2 * h)
  have ht : 0 < t := (mul_pos (by positivity) ha).trans_le hat
  have hq : a / t ≤ 1 := (div_le_one ht).2 ((le_mul_of_one_le_left ha.le hL₁).trans hat)
  have hq' : a / t ≤ L * a / t := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) hL₁
  set y₀ := up h m (k + 1) 0 y
  set R := boxR y₀ (loD h) (hiD h μ ν)
  set ω := ρ * (a / t) ^ 2 with hω
  have hω₀ : 0 ≤ ω := by positivity
  have hω₁ : ω ≤ ρ := mul_le_of_le_one_right hρ (pow_le_one₀ (by positivity) hq)
  obtain ⟨hδ, hω₃⟩ := hthr ω hω₀ (hω₁.trans hρ₁)
  rw [← mul_assoc, ← hK] at hδ
  have hbox {x} (hx : x ∈ R) : dinf x y₀ ≤ 3 * h + 1 :=
    dinf_le_of_rep_le (by omega) (rep_le_of_mem_boxR_hiD (by omega) hx)
  have hξ₁ (i x) (hx : dinf x y₀ ≤ 3 * h + 1) : t * ‖ξ i x‖ ≤ ρ :=
    le_of_add_le_of_nonneg_left (hξ i 0 x hx) (by positivity)
  have hPR : PlaqBoundHS V R ω := fun i i' x hx ↦ hP i i' x (hbox hx.1)
  -- the remainder, at the bond `(y₀, κ)` with the other direction `κ'` of `p'`
  obtain ⟨κ', hκκ'⟩ : ∃ κ', κ ≠ κ' := ⟨if κ = μ then ν else μ, by split_ifs <;> grind⟩
  have hωc₂ : ω ≤ c₂ * (L * a / t) := by
    have h₁ : ω ≤ ρ * (a / t) := by
      rw [hω, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hq) hρ
    exact h₁.trans (mul_le_mul hρ₂ hq' (by positivity) hc₂.le)
  have hrem := (Hrem hmk V hV a t ρ ω ha hat hρ ((mul_le_of_le_one_left hρ hq).trans hρ₂)
    hωc₂ ξ κ κ' y (fun i i' x hx ↦ hP i i' x (dinf_le_of_mem_boxR_union_cPlus hκκ' hx.1))
    (fun i x hx _ ↦ hξ₁ i x (dinf_le_of_mem_boxR_union_cPlus hκκ' hx))
    fun i x hx ↦ le_of_add_le_of_nonneg_right
      (hξ i κ' x (dinf_le_of_mem_boxR_union_cPlus hκκ' hx.1)) (by positivity)).2.1
  -- the axial gauge of the box
  obtain ⟨W, B, hW, hW₁, hB, hB₁⟩ := exists_axialGauge_form hn hV hω₀ hPR
    (by positivity : 0 ≤ ρ / t) (fun i ↦ {x | x ∈ R ∧ x + unit _ i ∈ R})
    fun i x hx ↦ (le_div_iff₀' ht).2 (hξ₁ i x (hbox hx.1))
  rw [← mul_assoc, ← hK] at hW₁
  have hu (x) : ((uG V y₀ h x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    hol_unitary' V hV _
  obtain ⟨hR₀, hRμ, hRν, -⟩ := regB_corners_subset_boxR (Nat.succ_pos k) hμν y
  have hR₁ : RegB (up h m (k + 1) 0 (y + unit _ κ)) h ⊆ R := by
    rcases hκ with rfl | rfl
    exacts [hRμ, hRν]
  have hQW : Qstep h m (k + 1) 0 W B κ y = Qstep h m (k + 1) 0 V ξ κ y := by
    rw [Qstep_apply, Qstep_apply, Qlin_eq_of_gauge (by omega) hV hu hω₃ hPR hW hR₀
      (cPlus_up (Nat.succ_pos k) y κ ▸ hR₁) fun i x hx hx' ↦ hB i x ⟨hx, hx'⟩,
      uG_base V hn y₀, Ad_one]
  -- the mean `Q(1)B` against the transported value at `z`
  have hstep (l : Fin 4) (x : Site (nn h m (k + 1) 0)) (hx : dinf x y₀ ≤ 3 * h + 1)
      (_ : dinf (x + unit _ l) y₀ ≤ 3 * h + 1) :
      ‖Ad (V l x) (ξ κ (x + unit _ l)) - ξ κ x‖ ≤ a * (ρ / t ^ 2) := by
    have e : Ad (V l x) (ξ κ (x + unit _ l)) - ξ κ x = (a : ℂ) • Dfw (a : ℂ) V l (ξ κ) x := by
      rw [Dfw, smul_inv_smul₀ (by exact_mod_cast ha.ne')]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2
      (le_of_add_le_of_nonneg_right (hξ κ l x hx) (by positivity))) ha.le
  have hmean : ‖Qstep h m (k + 1) 0 1 B κ y - Ad (uG V y₀ h z) (ξ κ z)‖ ≤
      12 * (2 * h + 1) * (a * (ρ / t ^ 2)) := by
    rw [Qstep_one_apply_sum]
    refine norm_inv_smul_sum_sub_le (by positivity) (by simp [BlockPaths.Pts, pow_succ])
      fun p hp ↦ ?_
    have hs := (mem_range.1 (mem_product.1 hp).2)
    have hmono : boxR y₀ (loD h) (hiD h κ κ) ⊆ R := LatticePaths.boxR_mono le_rfl fun σ ↦ by
      simp only [hiD]
      rcases hκ with rfl | rfl <;> split_ifs <;> omega
    have hw := hmono (ofs_mem_boxR (κ := κ) (BlockPaths.offP_inM h p.1) hs.le)
    have hw' := hmono (ofs_mem_boxR (y := y₀) (κ := κ) (BlockPaths.offP_inM h p.1) hs)
    rw [succ_nsmul, ← add_assoc] at hw'
    rw [hB κ _ ⟨hw, hw'⟩]
    exact norm_Ad_uG_sub_Ad_uG_le hV (ξ κ) (rep_le_of_mem_boxR_hiD (by omega) hz)
      (rep_le_of_mem_boxR_hiD (by omega) hw) hstep
  -- collect
  have hQ1 := HQ hn hδ (by positivity : 0 ≤ ρ / t) hW₁ hB₁ κ y
  rw [hQW] at hQ1
  rw [firstMovedField_eq V (a : ℂ) ξ (by exact_mod_cast ha.ne'), Pi.add_apply, Pi.add_apply,
    show firstQ V ξ κ (toRunA y) = Qstep h m (k + 1) 0 V ξ κ y by
      rw [firstQ_apply, Form1.castₗ_apply, Form1.cast_apply_cast], add_sub_right_comm]
  have hr : t * ‖firstRemainder V a ξ κ (toRunA y)‖ ≤ C₂ * ρ * (L * a / t) := by
    have hL₂ : L⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL₁)
    refine hrem.trans ?_
    calc C₂ * L⁻¹ ^ 2 * (L * a / t) * ρ ^ 2 ≤ C₂ * 1 * (L * a / t) * (ρ * 1) := by
          rw [sq ρ]
          gcongr
      _ = C₂ * ρ * (L * a / t) := by ring
  have hω' : ρ * (a / t) ^ 2 ≤ L * a / t := by
    rw [sq, ← mul_assoc]
    calc ρ * (a / t) * (a / t) ≤ 1 * (L * a / t) :=
          mul_le_mul ((mul_le_mul hρ₃ hq (by positivity) zero_le_one).trans_eq (one_mul 1)) hq'
            (by positivity) zero_le_one
      _ = L * a / t := one_mul _
  have hQ : t * ‖Qstep h m (k + 1) 0 V ξ κ y - Ad (uG V y₀ h z) (ξ κ z)‖ ≤
      C₃ * K * ρ * (L * a / t) + 12 * ρ * (L * a / t) := by
    have e : t * (C₃ * (K * ω) * (ρ / t) + 12 * (2 * h + 1) * (a * (ρ / t ^ 2))) =
        C₃ * K * ρ * (ρ * (a / t) ^ 2) + 12 * ρ * (L * a / t) := by
      rw [hω, hL]
      push_cast
      field_simp
    calc _ ≤ t * (‖Qstep h m (k + 1) 0 V ξ κ y - Qstep h m (k + 1) 0 1 B κ y‖ +
            ‖Qstep h m (k + 1) 0 1 B κ y - Ad (uG V y₀ h z) (ξ κ z)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) ht.le
      _ ≤ t * (C₃ * (K * ω) * (ρ / t) + 12 * (2 * h + 1) * (a * (ρ / t ^ 2))) := by gcongr
      _ = _ := e
      _ ≤ _ := by gcongr
  calc _ ≤ t * ‖Qstep h m (k + 1) 0 V ξ κ y - Ad (uG V y₀ h z) (ξ κ z)‖ +
        t * ‖firstRemainder V a ξ κ (toRunA y)‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le
    _ ≤ C₃ * K * ρ * (L * a / t) + 12 * ρ * (L * a / t) + C₂ * ρ * (L * a / t) :=
        add_le_add hQ hr
    _ = _ := by ring

end MultiscaleAverages

end CoreLean
