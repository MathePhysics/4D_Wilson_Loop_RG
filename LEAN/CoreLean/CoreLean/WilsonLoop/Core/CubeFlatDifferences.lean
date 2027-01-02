module

public import CoreLean.RegularAverages
public import CoreLean.WilsonLoop.Core.TensorDivergence
public import CoreLean.WilsonLoop.Lattice.AxialGauge
public import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# Flat differences on a cube in the gauge of coordinate paths

In the proof of Supplement `eq:cut-holder` a gauge field is read on a cube in the gauge of the
coordinate paths from a corner.  There the links differ from one by the number of plaquettes swept
by a path times the plaquette bound.  The covariant differences are then flat differences up to
bounded terms, and transported Hölder quotients are ordinary ones up to the supremum.

## Main statements

* `exists_gauge_near_one`: the gauge, and the bound of its links.
* `norm_val_sub_one_le_of_cube_lt`: the same bound at bonds of either orientation if `2h + 1 < n`.
* `TensorDivergence.D0_ofs`, `TensorDivergence.Ds2_ofs`: the covariant differences of forms on the
  torus, read on the covering space around any site.
* `TensorDivergence.norm_flat_residual_le`: a covariant divergence equation with flat differences.
* `TensorDivergence.abs_norm_Ad_hol_sub_sub_le_of_cube_lt`: ordinary and transported differences
  on the cube.

## Implementation notes

The gauge is `LatticeBox.axialGauge` of the cube, read on configurations with values in `G` and
with offsets from the centre of the cube.
The linear Bianchi identity of the same proof is `GField.norm_curv_exteriorDiff_le`.

## References

Supplement `eq:cut-holder`; Core `lem:current-plaquettes`, `def:differences`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths RegularAverages

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The gauge of coordinate paths** (Supplement, the proof of `eq:cut-holder`): if the plaquettes
of `U` with corners in the cube `|m_σ| ≤ h` around `y₀` are within `β` of one, there is a gauge
transformation with values in `G` after which the links with both ends in the cube are within
`6hβ` of one.  The paths start at the corner `y₀ - (h, h, h, h)` (`LatticeBox.axialGauge`). -/
theorem exists_gauge_near_one (U : Config N n) (hU : LatticeKappa.IsGField G U) {h : ℕ}
    (hn : 2 * h < n) (y₀ : Site n) {β : ℝ}
    (hP : PlaqBound U (boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ))) β) :
    ∃ u : Site n → GLN, (∀ x, u x ∈ G.carrier) ∧ ∀ (m : Fin 4 → ℤ) (ρ : Fin 4),
      (∀ σ, |m σ| ≤ h) → (∀ σ, |(m + Pi.single ρ 1 : Fin 4 → ℤ) σ| ≤ h) →
      ‖(((U.gauge u) ρ (ofs y₀ m) : GLN) : Mat) - 1‖ ≤ 6 * h * β := by
  let V : GField G n := fun μ x ↦ ⟨U μ x, hU μ x⟩
  let B : LatticeBox n := ⟨ofs y₀ fun _ ↦ -(h : ℤ), 2 * h, hn⟩
  have hcube {m : Fin 4 → ℤ} (hm : ∀ σ, |m σ| ≤ h) : B.InCube (m + fun _ ↦ (h : ℤ)) := fun σ ↦ by
    have := abs_le.1 (hm σ)
    simp only [B, Pi.zero_apply, Pi.add_apply]
    omega
  have hsites : B.sites ⊆ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)) := by
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨(fun _ ↦ -(h : ℤ)) + m, fun σ ↦ ?_, ofs_ofs _ _ _⟩
    have := hm σ
    simp only [B, Pi.zero_apply, Pi.add_apply] at this ⊢
    omega
  refine ⟨fun x ↦ (B.axialGauge V x : G.carrier), fun x ↦ (B.axialGauge V x).2,
    fun m ρ hm hm' ↦ ?_⟩
  have hb : B.IsBond ⟨ofs y₀ m, ρ, true⟩ := by
    refine ⟨_, hcube hm, by simpa only [add_right_comm, ite_true] using hcube hm', ?_⟩
    rw [ofs_ofs]
    exact congrArg (ofs y₀) (by funext σ; simp)
  have hle := LatticeBox.norm_axialGauge_smul_val_sub_one_le
    (show PlaqBound V.toConfig B.sites β from plaqBound_mono hsites hP) hb
  rw [GField.val_pos] at hle
  refine hle.trans_eq ?_
  simp only [B]
  push_cast
  ring

/-- A bound on positive offset steps in the cube extends to bonds of either orientation with
both ends in the cube. The bound is assumed here, as obtained in the coordinate path gauge
by `exists_gauge_near_one` (Supplement `eq:cut-holder`). At `n = 2h + 1` a bond can wrap
from `h` to `-h` without being an interior offset step. -/
theorem norm_val_sub_one_le_of_cube_lt {V : Config N n} (hV : V.IsGaugeField) {h : ℕ}
    (hn : 2 * h + 1 < n) {y₀ : Site n} {δ : ℝ}
    (hδ : ∀ (m : Fin 4 → ℤ) (ρ : Fin 4), (∀ σ, |m σ| ≤ h) →
      (∀ σ, |(m + Pi.single ρ 1 : Fin 4 → ℤ) σ| ≤ h) → ‖((V ρ (ofs y₀ m) : GLN) : Mat) - 1‖ ≤ δ)
    {b : Bond n} (hb : b.site ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)))
    (hb' : b.plus ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ))) :
    ‖((V.val b : GLN) : Mat) - 1‖ ≤ δ := by
  refine Config.norm_val_sub_one_le (S := (· ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ))))
    ?_ ⟨hb, hb'⟩
  rintro ρ _ ⟨m, hm, rfl⟩ ⟨m', hm', e⟩
  rw [← ofs1] at e
  have hmm : m + Pi.single ρ 1 = m' := by
    refine AxialRegular.ofs_inj_lt y₀ e fun σ ↦ ?_
    have hmσ : -(h : ℤ) ≤ m σ ∧ m σ ≤ h := hm σ
    have hm'σ : -(h : ℤ) ≤ m' σ ∧ m' σ ≤ h := hm' σ
    rw [Pi.add_apply, Pi.single_apply, abs_lt]
    split <;> constructor <;> omega
  have hle := hδ m ρ (fun σ ↦ abs_le.2 (hm σ)) (fun σ ↦ abs_le.2 (hmm ▸ hm' σ))
  exact ⟨hle, (norm_inv_sub_one' (hV ρ _)).trans_le hle⟩

/-- A bound of the positive links of a cube, in the form of `exists_gauge_near_one`, holds at the
bonds of either orientation with both ends in the cube (Supplement, the proof of
`eq:cut-holder`). -/
theorem norm_val_sub_one_le_of_cube {V : Config N n} (hV : V.IsGaugeField) {h : ℕ}
    (hn : 4 * h + 4 ≤ n) {y₀ : Site n} {δ : ℝ}
    (hδ : ∀ (m : Fin 4 → ℤ) (ρ : Fin 4), (∀ σ, |m σ| ≤ h) →
      (∀ σ, |(m + Pi.single ρ 1 : Fin 4 → ℤ) σ| ≤ h) → ‖((V ρ (ofs y₀ m) : GLN) : Mat) - 1‖ ≤ δ)
    {b : Bond n} (hb : b.site ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)))
    (hb' : b.plus ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ))) :
    ‖((V.val b : GLN) : Mat) - 1‖ ≤ δ :=
  norm_val_sub_one_le_of_cube_lt hV (by omega) hδ hb hb'

namespace TensorDivergence

local notation "Λ" => (Fin 4 → ℤ)

variable {ε α β : ℝ}

/-- The covariant gradient of Core `def:differences`(i) at `y + z`, read on the covering space
around `y`. -/
theorem D0_ofs (ε : ℝ) (U : Config N n) (ψ : Form0 N n) (y : Site n) (z : Λ) (μ : Fin 4) :
    D0 ε U ψ μ (ofs y z) = covDfw ε (fun i z ↦ U i (ofs y z)) μ (fun z ↦ ψ (ofs y z)) z := by
  simp only [D0, Dfw, covDfw, ofs1, ← Complex.ofReal_inv, Complex.coe_smul]

/-- The covariant divergence of Core `def:differences`(ii) at `y + z`, read on the covering space
around `y`. -/
theorem Ds2_ofs (ε : ℝ) (U : Config N n) (K : Form2 N n) (y : Site n) (z : Λ) (μ : Fin 4) :
    Ds2 ε U K μ (ofs y z) = ∑ i, if i ≠ μ then
      covDbw ε (fun j z ↦ U j (ofs y z)) i (fun z ↦ K i μ (ofs y z)) z else 0 := by
  simp only [Ds2, Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, covDbw, ofs_sub_single_one,
    ← Complex.ofReal_inv, Complex.coe_smul]

omit [NeZero n] in
/-- The sum of the transport corrections of a covariant divergence: at most `2α` times the
supremum for each of the three backward bonds (Supplement, the proof of `eq:cut-holder`). -/
theorem norm_sum_covDbw_sub_dbw_le {U : Fin 4 → Λ → GLN} {w : Fin 4 → Λ → Mat} {M : ℝ} {x : Λ}
    {μ : Fin 4} (hε : 0 < ε) (hα : 0 ≤ α)
    (hU : ∀ i ≠ μ, IsU (U i (x - e4 i)) ∧ ‖(U i (x - e4 i) : Mat) - 1‖ ≤ α * ε)
    (hw : ∀ i ≠ μ, ‖w i (x - e4 i)‖ ≤ M) :
    ‖(∑ i, if i ≠ μ then covDbw ε U i (w i) x else 0) -
      ∑ i, if i ≠ μ then dbw ε i (w i) x else 0‖ ≤ 3 * (2 * α * M) := by
  simp only [← sum_filter, filter_ne', ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ 2 * α * M) fun i hi ↦ ?_).trans_eq
    (by simp [card_erase_of_mem, nsmul_eq_mul])
  have hi := (mem_erase.1 hi).1
  rw [covDbw_eq_dbw_add, add_sub_cancel_left]
  exact (norm_ad_error_le (hU i hi).1.inv ((norm_inv_sub_one' (hU i hi).1).trans_le (hU i hi).2)
    hε _).trans (mul_le_mul_of_nonneg_left (hw i hi) (by positivity))

omit [NeZero n] in
/-- **The equation of the current with flat differences** (`d^*F = d^*K + dψ + O(η)` in the proof
of Supplement `eq:cut-holder`): if `D^*w = D^*K + Dψ + p` at a bond, for links within `αε` of one
and values bounded by `M`, `A`, `B` (all assumed here), the same equation with flat differences
holds up to `‖p‖` and `2α` times the seven transported values. -/
theorem norm_flat_residual_le {U : Fin 4 → Λ → GLN} {w k : Fin 4 → Fin 4 → Λ → Mat}
    {ψ : Λ → Mat} {p : Mat} {ε α M A B : ℝ} {x : Λ} {μ : Fin 4} (hε : 0 < ε) (hα : 0 ≤ α)
    (hU : IsU (U μ x) ∧ ‖(U μ x : Mat) - 1‖ ≤ α * ε)
    (hU' : ∀ i ≠ μ, IsU (U i (x - e4 i)) ∧ ‖(U i (x - e4 i) : Mat) - 1‖ ≤ α * ε)
    (hw : ∀ i ≠ μ, ‖w i μ (x - e4 i)‖ ≤ M) (hk : ∀ i ≠ μ, ‖k i μ (x - e4 i)‖ ≤ A)
    (hψ : ‖ψ (x + e4 μ)‖ ≤ B)
    (h : (∑ i, if i ≠ μ then covDbw ε U i (w i μ) x else 0) =
      (∑ i, if i ≠ μ then covDbw ε U i (k i μ) x else 0) + covDfw ε U μ ψ x + p) :
    ‖freeDs2 ε w μ x - freeDs2 ε k μ x - dfw ε μ ψ x‖ ≤ ‖p‖ + 2 * α * (3 * M + 3 * A + B) := by
  have h₁ := norm_sum_covDbw_sub_dbw_le (w := fun i ↦ w i μ) hε hα hU' hw
  have h₂ := norm_sum_covDbw_sub_dbw_le (w := fun i ↦ k i μ) hε hα hU' hk
  have h₃ := (norm_covDfw_sub_dfw_le hU.1 hU.2 hε ψ).trans
    (mul_le_mul_of_nonneg_left hψ (by positivity))
  rw [h] at h₁
  rw [← norm_neg] at h₁
  refine (norm_le_norm_add_norm_sub' _ p).trans ?_
  have e : ∀ W K K' D D' : Mat, W - K - D - p = -(K' + D' + p - W) + (K' - K) + (D' - D) := by
    intros; abel
  rw [e _ _ _ _ (covDfw ε U μ ψ x)]
  refine (add_le_add_right (norm_add₃_le.trans (add_le_add_three h₁ h₂ h₃)) _).trans_eq ?_
  ring

omit [NeZero n] in
/-- **Ordinary and transported differences** (Supplement, the proof of `eq:cut-holder`, "`K`, `ψ`
have ordinary `C^D` norms"): for a path `γ` of length `ε|γ| ≤ 1` whose bonds carry unitary values
within `αε` of one, `‖Ad_{U(γ)} Z - Y‖` and `‖Z - Y‖` differ by at most `2α‖Z‖(ε|γ|)^β`.  Here
`Z` and `Y` are the values of a function at the end and at the beginning of `γ`. -/
theorem abs_norm_Ad_hol_sub_sub_le {U : Config N n} {γ : List (Bond n)}
    (hγ : ∀ b ∈ γ, IsU (U.val b) ∧ ‖((U.val b : GLN) : Mat) - 1‖ ≤ α * ε)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ : β ≤ 1) (hd : ε * γ.length ≤ 1) (Z Y : Mat) :
    |‖Ad (U.hol γ) Z - Y‖ - ‖Z - Y‖| ≤ 2 * α * ‖Z‖ * (ε * γ.length) ^ β := by
  have h := norm_Ad_list_prod_sub_le (γ := γ.map U.val) (by simpa using hγ) hα hε hβ
    (by simpa using hd) Z Z
  rw [sub_self, norm_zero, zero_add, List.length_map] at h
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rwa [sub_sub_sub_cancel_right]

/-- For `2h + 1 < n`, the ordinary and transported differences along any list of bonds in the
cube with `ε|γ| ≤ 1` satisfy `abs_norm_Ad_hol_sub_sub_le`. The bound `αε` on positive offset
steps is assumed here (expected from the coordinate path gauge in Supplement `eq:cut-holder`). -/
theorem abs_norm_Ad_hol_sub_sub_le_of_cube_lt {V : Config N n} (hV : V.IsGaugeField) {h : ℕ}
    (hn : 2 * h + 1 < n) {y₀ : Site n}
    (hδ : ∀ (m : Fin 4 → ℤ) (ρ : Fin 4), (∀ σ, |m σ| ≤ h) →
      (∀ σ, |(m + Pi.single ρ 1 : Fin 4 → ℤ) σ| ≤ h) →
      ‖((V ρ (ofs y₀ m) : GLN) : Mat) - 1‖ ≤ α * ε)
    {γ : List (Bond n)} (hγ : ∀ b ∈ γ, b.site ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)) ∧
      b.plus ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)))
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ : β ≤ 1) (hd : ε * γ.length ≤ 1) (Z Y : Mat) :
    |‖Ad (V.hol γ) Z - Y‖ - ‖Z - Y‖| ≤ 2 * α * ‖Z‖ * (ε * γ.length) ^ β :=
  abs_norm_Ad_hol_sub_sub_le (fun b hb ↦ ⟨val_isU hV b,
    norm_val_sub_one_le_of_cube_lt hV hn hδ (hγ b hb).1 (hγ b hb).2⟩) hα hε hβ hd Z Y

/-- **Ordinary and transported differences on a cube** (Supplement, the proof of `eq:cut-holder`):
`abs_norm_Ad_hol_sub_sub_le` for a path in the cube `|m_σ| ≤ h` around `y₀`, from the bound of the
positive links in the form of `exists_gauge_near_one`. -/
theorem abs_norm_Ad_hol_sub_sub_le_of_cube {V : Config N n} (hV : V.IsGaugeField) {h : ℕ}
    (hn : 4 * h + 4 ≤ n) {y₀ : Site n}
    (hδ : ∀ (m : Fin 4 → ℤ) (ρ : Fin 4), (∀ σ, |m σ| ≤ h) →
      (∀ σ, |(m + Pi.single ρ 1 : Fin 4 → ℤ) σ| ≤ h) →
      ‖((V ρ (ofs y₀ m) : GLN) : Mat) - 1‖ ≤ α * ε)
    {γ : List (Bond n)} (hγ : ∀ b ∈ γ, b.site ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)) ∧
      b.plus ∈ boxR y₀ (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)))
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ : β ≤ 1) (hd : ε * γ.length ≤ 1) (Z Y : Mat) :
    |‖Ad (V.hol γ) Z - Y‖ - ‖Z - Y‖| ≤ 2 * α * ‖Z‖ * (ε * γ.length) ^ β :=
  abs_norm_Ad_hol_sub_sub_le_of_cube_lt hV (by omega) hδ hγ hα hε hβ hd Z Y

end TensorDivergence

end CoreLean.WilsonLoop
