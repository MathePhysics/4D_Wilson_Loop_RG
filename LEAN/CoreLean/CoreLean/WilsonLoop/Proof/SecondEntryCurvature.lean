module

public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.WilsonLoop.Core.CellsOn
import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
import CoreLean.WilsonLoop.Core.SiteBoxOscillation
import CoreLean.WilsonLoop.Core.SmoothPairSpace
import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity
import CoreLean.WilsonLoop.Proof.CurvatureHolder
import CoreLean.WilsonLoop.Proof.HolderBoundOnScale

/-!
# Curvature in the old units at the cut

## Main statements

* `exists_holder_curv_of_secondEntryForms_of_cube` bounds the curvature in supremum and
  transported Hölder norm at the old spacing used to measure the second entry, from inputs
  on a cube of fixed small side around each first site.
* `exists_holder_curv_of_secondEntryForms` is the case of a cube of one old spacing.
* `SecondEntryForms.isOfSizeOn_curv` gives the five size bounds for the triple with curvature
  as its only nonzero component on a receiving patch.

## Implementation notes

The current is represented on the interior bonds of `X`. We change units on `Z`, where all
the required bonds are interior. The first site of a Hölder pair lies in `Y`, with a
covering cube in `Z`. The second site and the box of both cells may range over `W ⊇ Z`.

The current does not read the diagonal of the two-form, so we apply the estimate with the
diagonal set to zero. The corners of the other plaquettes lie in `X` at interior bonds.

In units of the side `r = m a₀` of the cube, the mesh is `1 / m`. The two-form and the scalar
are multiplied by `r²`, the current and the remainder by `r³`. The transports are
unchanged. Since `r ≤ a_j`, inputs of size `η` in the unit `a_j` have size `η` in the unit
`r`. Returning to `a_j` costs powers of `a_j / r ≤ 1/c`. The pairs longer than `m` use the
supremum. Thus the same constant works at every scale, including `j = 0`.

## References

Supplement `eq:cut-holder`, `eq:cut-equal`, `eq:data-error`. Core `def:current`, `eq:current`,
`def:local-divergence-form`, `eq:local-divergence-size`, `lem:glued-admissible`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}

/-- The equation at a single bond in units of `r` (Core `eq:current`, `eq:divergence-form`).
Both differences contribute one power of `r` in addition to the two on the forms. -/
private theorem current_eq_rescaled [NeZero n] (hG : G.LieInput) {U : Config N n}
    {a : ℂ} (r : ℂ) {K : Form2 N n} {ψ : Form0 N n} {p : Form1 N n}
    {μ : Fin 4} {x : Site n}
    (he : current a hG U μ x = Ds2 a U K μ x + D0 a U ψ μ x + p μ x) :
    current (r⁻¹ * a) hG U μ x =
      Ds2 (r⁻¹ * a) U (r ^ 2 • K) μ x + D0 (r⁻¹ * a) U (r ^ 2 • ψ) μ x +
        (r ^ 3 • p) μ x := by
  rw [current_mul_spacing, Ds2_smul, D0_smul, Ds2_mul_spacing, D0_mul_spacing]
  simp only [inv_pow, inv_inv, Pi.smul_apply, he, smul_add, smul_smul, ← pow_succ]

/-- The Hölder bound of the components of `K` gives that of the components with the diagonal
set to `0` (`SecondEntryForms.offDiag`). The current does not read the diagonal. -/
theorem SecondEntryForms.holderBoundOn_offDiag_K {F : SecondEntryForms N n} {U : Config N n}
    {X T : Finset (Site n)} {s : ℕ} {c β : ℝ} (hc : 0 ≤ c)
    (h : HolderBoundOn U X T s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ F.K i.1 i.2) c β) :
    HolderBoundOn U X T s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ F.offDiag.K i.1 i.2) c β := by
  rintro ⟨μ, ν⟩ x x' γ hx hx' hγ h0 hd hbox
  by_cases hμν : μ = ν
  · subst hμν
    simp only [SecondEntryForms.offDiag_K_self]
    simpa [Ad] using mul_nonneg hc (Real.rpow_nonneg (by positivity) β)
  · simp only [F.offDiag_K_of_ne hμν]
    exact h (μ, ν) x x' γ hx hx' hγ h0 hd hbox

/-- Return the Hölder bound of the curvature from units of `r` to the mesh `a`
(Core `def:current`). -/
private theorem holderBoundOn_curv_of_rescaled [NeZero n] (hG : G.LieInput) {U : Config N n}
    {X T : Finset (Site n)} {s : ℕ} {a : ℂ} {r γ D : ℝ} (hr : 0 < r)
    (h : HolderBoundOn U X T s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ curv ((r : ℂ)⁻¹ * a) hG U i.1 i.2) γ D) :
    HolderBoundOn U X T s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ curv a hG U i.1 i.2) (γ / r ^ 2) D := by
  rw [curv_mul_spacing, inv_pow, inv_inv] at h
  change HolderBoundOn _ _ _ _ _ ((r : ℂ) ^ 2 •
    (fun i : Fin 4 × Fin 4 ↦ curv a hG U i.1 i.2)) _ _ at h
  have h' := h.smul (((r : ℂ) ^ 2)⁻¹)
  rwa [inv_smul_smul₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')), norm_inv, norm_pow,
    Complex.norm_of_nonneg hr.le, inv_mul_eq_div] at h'

variable {S : Scales} {U : Config N S.size} {X Z Y : Finset (Site S.size)}
  {F : SecondEntryForms N S.size} {j : ℕ} {D η : ℝ}

/-- The three pointwise bounds of Core `eq:local-divergence-size` in a unit `r ≤ a_j`, with the
diagonal of the two-form set to `0`. The corners of the plaquettes with `ν ≠ μ` lie in `X`
since the bond is interior. -/
private theorem SecondEntryForms.IsOfSizeOn.norm_offDiag_le_rescaled
    (h : F.IsOfSizeOn U X Z j D η) (hη : 0 ≤ η) {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ S.spacing j)
    {y : Site S.size} (hy : y ∈ Z) {μ : Fin 4} (hb : (μ, y) ∈ innerBondsIn X) :
    (∀ ν, ‖((r : ℂ) ^ 2 • F.offDiag.K) ν μ y‖ ≤ η) ∧
    ‖((r : ℂ) ^ 2 • F.offDiag.ψ) y‖ ≤ η ∧ ‖((r : ℂ) ^ 3 • F.offDiag.p) μ y‖ ≤ η := by
  have hyX : y ∈ X := (mem_bondsIn.mp (innerBondsIn_subset_bondsIn X hb)).1
  have hpow (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hle : S.spacing j ^ k * t ≤ η) : r ^ k * t ≤ η :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrj k) ht).trans hle
  simp only [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_of_nonneg hr,
    SecondEntryForms.offDiag_ψ, SecondEntryForms.offDiag_p]
  refine ⟨fun ν ↦ ?_, hpow 2 (norm_nonneg _) (h.ψ_le y hy hyX),
    hpow 3 (norm_nonneg _) (h.p_le (μ, y) hb hy)⟩
  by_cases hνμ : ν = μ
  · simpa [hνμ] using hη
  · rw [F.offDiag_K_of_ne hνμ]
    exact hpow 2 (norm_nonneg _) (h.K_le y hy ν μ (mem_innerBondsIn.mp hb ν hνμ).1)

/-- The Hölder bound of the two-form in Core `eq:local-divergence-size`, restricted to `Z`,
at a scale `m ≤ L^j` and in a unit `r ≤ a_j`, for Supplement `eq:cut-holder`. -/
private theorem SecondEntryForms.IsOfSizeOn.holderBoundOn_rescaled
    (h : F.IsOfSizeOn U X Z j D η) (hη : 0 ≤ η) (hD : 0 ≤ D) (hZX : Z ⊆ X)
    {m : ℕ} (hm : 0 < m) (hmL : m ≤ S.L ^ j) {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ S.spacing j) :
    HolderBoundOn U Z Z m (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ ((r : ℂ) ^ 2 • F.offDiag.K) i.1 i.2) η D := by
  have haj := S.spacing_pos j
  have hK := ((SecondEntryForms.holderBoundOn_offDiag_K (by positivity)
    (h.K_holder.mono hZX (Subset.refl Z))).of_scale_le (by positivity) hD hm hmL).smul
      ((r : ℂ) ^ 2)
  refine hK.mono_const ?_
  rw [norm_pow, Complex.norm_of_nonneg hr, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrj 2) hη

/-- The supremum in Supplement `eq:cut-holder` at one plaquette, from the plaquette bound. -/
theorem sq_mul_norm_curv_le_of_plaq [NeZero N] (hG : G.LieInput)
    (hU : LatticeKappa.IsGField G U) {μ ν : Fin 4} {y : Site S.size}
    (hplaq : ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      η * (S.spacing 0 / S.spacing j) ^ 2) :
    S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ Real.sqrt N * η :=
  sq_mul_norm_curv_le hG (S.spacing_pos 0) (S.spacing_pos j)
    (plaq_mem_carrier_of_bonds (hU μ y) (hU ν _) (hU μ _) (hU ν y))
    ((hs_le_opNorm (NeZero.pos N) _).trans hplaq)

/-- **The pairs inside the cube** in Supplement `eq:cut-holder`. The estimate on a covered set
in units of the side `m a₀` of the cube, returned to the physical mesh. The inputs in the unit
`a_j ≥ m a₀` are inputs of the same size in the smaller unit. -/
private theorem exists_holderBoundOn_curv_of_cube {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales) (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (m : ℕ), 0 < m → m ≤ S.L ^ j →
      ∀ (X Z Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn (S := S) U X Z j D η →
      (∀ y ∈ Z, ∀ μ, (μ, y) ∈ innerBondsIn X) →
      (∀ μ ν, ∀ y ∈ Z, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ Y, ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ m) → ofs x z ∈ Z) →
      HolderBoundOn U Z Y m (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (C * η / (m * S.spacing 0) ^ 2) D := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_current_on hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ m hm hmL X Z Y F hF hsize hb hplaq hY
  have ha := S.spacing_pos 0
  have haj := S.spacing_pos j
  have hr : 0 < m * S.spacing 0 := by positivity
  have hrj : m * S.spacing 0 ≤ S.spacing j := by
    rw [S.spacing_eq_pow_mul j]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmL) ha.le
  have hmesh : (m : ℝ)⁻¹ = S.spacing 0 / (m * S.spacing 0) := by field_simp
  have hmeshC : (((m : ℝ)⁻¹ : ℝ) : ℂ) = ((m * S.spacing 0 : ℝ) : ℂ)⁻¹ * S.spacing 0 := by
    rw [hmesh, Complex.ofReal_div, inv_mul_eq_div]
  have hZX : Z ⊆ X := fun y hy ↦
    (mem_bondsIn.mp (innerBondsIn_subset_bondsIn X (hb y hy 0))).1
  have HZ := H hG hm ((Nat.mul_le_mul_left 4 hmL).trans_lt (S.four_mul_pow_lt_size hj))
    U hU hη hΘ Z
    (fun μ ν y hy ↦ (hplaq μ ν y hy).trans (mul_le_mul_of_nonneg_left (by
      rw [hmesh]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha.le hr hrj) 2) hη))
    _ _ _ (fun μ y hy ↦ hsize.norm_offDiag_le_rescaled hη hr.le hrj hy (hb y hy μ))
    (hsize.holderBoundOn_rescaled hη hD.le hZX hm hmL hr.le hrj)
  rw [hmeshC] at HZ
  refine holderBoundOn_curv_of_rescaled hG hr (HZ (fun μ y hy ↦ ?_) Y hY).2
  exact current_eq_rescaled hG _ (by rw [F.Ds2_offDiag]; exact hF.eq (μ, y) (hb y hy μ))

/-- The constant of Supplement `eq:cut-holder` for a cube of the side `a_j / t`, where
`1 ≤ t ≤ 1/c`. -/
private theorem cube_const_le {c C M t D : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ht : 1 ≤ t) (htc : t ≤ c⁻¹) (hD : D ≤ 1) :
    (t ^ 2 * C + 2 * M) * t ^ D ≤ (C / c ^ 2 + 2 * M) / c := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have htD : t ^ D ≤ c⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le ht hD).trans (by rwa [Real.rpow_one])
  have ht2 : t ^ 2 * C ≤ C / c ^ 2 := by
    rw [div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ htc 2) hC
  rw [div_eq_mul_inv _ c]
  exact mul_le_mul (by linarith) htD (Real.rpow_nonneg ht₀ D) (by positivity)

/-- **Curvature at the cut on a cube of fixed small side** (Supplement `eq:cut-holder`, "Take a
cube of fixed small side around the point"). The cube has radius `m` fine steps with
`c L^j ≤ m ≤ L^j`. The constant depends on `c > 0`, the exponent, `N` and the common upper
bound `Θ` on the input sizes, and is uniform in the scale, the field and the sets.

Assume a global group field, the current representation after change of reference on `X`, and
its size at exponent `D` on `Z` (expected from Core `lem:glued-admissible`). It is still
assumed here that at every site of `Z` all outgoing bonds are interior to `X` (expected from
Core `def:chain-fields`). The cube around each site of `Y` lies in `Z` (expected from Core
`def:chain-fields`). The second sites range over `W`, which agrees with `Z` near `Y`. On `W`
only the plaquette bound is assumed, expected from the two field bounds of
`lem:glued-admissible`. It gives the supremum, which suffices for pairs longer than `m`. -/
theorem exists_holder_curv_of_secondEntryForms_of_cube {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales) (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (m : ℕ), m ≤ S.L ^ j → c * S.L ^ j ≤ m →
      ∀ (X Z W Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn (S := S) U X Z j D η →
      (∀ y ∈ Z, ∀ μ, (μ, y) ∈ innerBondsIn X) →
      (∀ μ ν, ∀ y ∈ W, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      Z ⊆ W → W ∩ siteNbhd Y (m + 2) ⊆ Z →
      (∀ x ∈ Y, ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ m) → ofs x z ∈ Z) →
      (∀ μ ν, ∀ y ∈ W, S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ C * η) ∧
      HolderBoundOn U W Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (C * η / S.spacing j ^ 2) D := by
  obtain ⟨C, hC, H⟩ := exists_holderBoundOn_curv_of_cube hD hD' N Θ
  refine ⟨Real.sqrt N + (C / c ^ 2 + 2 * Real.sqrt N) / c, by positivity, ?_⟩
  intro G hG S j hj U hU η hη hΘ m hmL hcm X Z W Y F hF hsize hb hplaq hZW hWZ hY
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr S.L_pos) j
  have hm' : (0 : ℝ) < m := (mul_pos hc hLj).trans_le hcm
  have hm : 0 < m := by exact_mod_cast hm'
  have ha := S.spacing_pos 0
  have haj := S.spacing_pos j
  have hsup (μ ν : Fin 4) (y) (hy : y ∈ W) := sq_mul_norm_curv_le_of_plaq hG hU (hplaq μ ν y hy)
  refine ⟨fun μ ν y hy ↦ (hsup μ ν y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hη), ?_⟩
  have hsup' (i : Fin 4 × Fin 4) (y) (hy : y ∈ W) :
      ‖curv (S.spacing 0) hG U i.1 i.2 y‖ ≤ Real.sqrt N * η / S.spacing j ^ 2 :=
    (le_div_iff₀' (by positivity)).mpr (hsup i.1 i.2 y hy)
  have hYW : Y ⊆ W := fun x hx ↦ hZW (by simpa only [ofs_zero] using hY x hx 0 (by simp))
  -- The pairs inside the cube, then the second sites in `W`, then the pairs beyond the cube.
  have hnear : HolderBoundOn U Z Y m _ _ _ _ := H hG S j hj U hU hη hΘ m hm hmL X Z Y F hF
    hsize hb (fun μ ν y hy ↦ hplaq μ ν y (hZW hy)) hY
  have hnearW := hnear.of_local (X := W) (fun _ _ ho ↦ mem_Icc_of_mem_plaqCell ho) hWZ
  refine (hnearW.of_le_scale hU.gauge (by positivity) hD.le hm hmL
    (fun i y hy _ ↦ hsup' i y (hYW hy)) (fun i y hy _ ↦ hsup' i y hy)).mono_const ?_
  have hconst := cube_const_le (t := ((S.L ^ j : ℕ) : ℝ) / m) hc hC (Real.sqrt_nonneg N)
    ((one_le_div₀ hm').mpr (by exact_mod_cast hmL))
    (by rw [div_le_iff₀ hm', ← div_eq_inv_mul, le_div_iff₀' hc]; exact_mod_cast hcm) hD'.le
  calc _ = (((S.L ^ j : ℕ) / m : ℝ) ^ 2 * C + 2 * Real.sqrt N) * ((S.L ^ j : ℕ) / m : ℝ) ^ D *
        (η / S.spacing j ^ 2) := by
        rw [S.spacing_eq_pow_mul j, Nat.cast_pow]
        field_simp
    _ ≤ (Real.sqrt N + (C / c ^ 2 + 2 * Real.sqrt N) / c) * (η / S.spacing j ^ 2) :=
        mul_le_mul_of_nonneg_right (hconst.trans (le_add_of_nonneg_left (Real.sqrt_nonneg N)))
          (by positivity)
    _ = _ := by ring

/-- **Curvature at the cut in physical units** (Supplement `eq:cut-holder`), the case `m = L^j`,
`W = Z` of `exists_holder_curv_of_secondEntryForms_of_cube`. Assume a global group field, the
current representation after change of reference and its size at exponent `D` (expected from
Core `lem:glued-admissible`), and the plaquette estimate expected from the two field bounds
there. At each site of `Z` assume all outgoing bonds are interior to `X`. For the room around
`Y` (expected from Core `def:chain-fields`), we assume a full cube of radius `L^j` in `Z`.

With a common upper bound `Θ` on the input sizes, the constant is uniform in the scale,
the field and the three sets. The supremum is on `Y` and the oscillation for pairs from
`Y` into `Z` at a single old spacing, as needed in `eq:cut-equal`. -/
theorem exists_holder_curv_of_secondEntryForms {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Z Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn (S := S) U X Z j D η →
      (∀ y ∈ Z, ∀ μ, (μ, y) ∈ innerBondsIn X) →
      (∀ μ ν, ∀ y ∈ Z, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ Y, ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ S.L ^ j) → ofs x z ∈ Z) →
      (∀ μ ν, ∀ y ∈ Y, S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ C * η) ∧
      HolderBoundOn U Z Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (C * η / S.spacing j ^ 2) D := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_secondEntryForms_of_cube hD hD' N Θ one_pos
  refine ⟨C, hC, fun hG S j hj U hU η hη hΘ X Z Y F hF hsize hb hplaq hY ↦ ?_⟩
  obtain ⟨hsup, hH⟩ := H hG S j hj U hU hη hΘ (S.L ^ j) le_rfl (by simp)
    X Z Z Y F hF hsize hb hplaq (Subset.refl Z) inter_subset_left
    (by simpa only [Nat.cast_pow] using hY)
  exact ⟨fun μ ν y hy ↦ hsup μ ν y (by simpa only [ofs_zero] using hY y hy 0 (by simp)), hH⟩

/-- On a receiving patch, the two bounds of Supplement `eq:cut-holder` give the five
numbers of Core `eq:local-divergence-size` for the curvature triple used in
`eq:cut-equal` and refreshed after `eq:data-error`. Only the size is asserted here.
The current representation and its projection are separate statements. -/
theorem SecondEntryForms.isOfSizeOn_curv (hG : G.LieInput) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsup : ∀ μ ν, ∀ y ∈ Y, S.spacing j ^ 2 * ‖curv (S.spacing 0) hG U μ ν y‖ ≤ γ)
    (hH : HolderBoundOn U Z Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ curv (S.spacing 0) hG U i.1 i.2) (γ / S.spacing j ^ 2) D)
    {W T : Finset (Site S.size)} (hW : W ⊆ Z) (hT : T ⊆ Y) :
    (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn U W T j D γ := by
  have hz := IsOfSizeOn.zero U W T j D hγ
  exact {
    K_le := fun y hy μ ν _ ↦ hsup μ ν y (hT hy)
    K_holder := hH.mono hW hT
    ψ_le := hz.ψ_le
    ψ_holder := hz.ψ_holder
    p_le := hz.p_le }

end CoreLean.WilsonLoop
