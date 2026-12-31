module

public import CoreLean.WilsonLoop.Core.CellIdentityTail
public import CoreLean.WilsonLoop.Core.NearChartCauchy

/-!
# The affine Hessian tail for the second family

Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-identity`(i), "of either kind". The proof reads a
term only at the pairs near the trivial one: it is holomorphic along the families of these pairs,
and bounded by `E₀ e^{-κ d(X)}`. So the estimate holds for every family with these two properties on
sets of pairs which contain the pairs of a size `ρ`, with `K₀ = ρ⁻¹`.

* `RegularFamily.sum_norm_mixedAffineForm_le`: the estimate for such a family.
* `RegularFamily.IsRegularAlong.sum_norm_mixedAffineForm_le`: the estimate for the families of
  Core `def:derived-terms`, which are regular along the pairs with their gauge fields, if the pairs
  near the trivial one lie in their class over the gauge field `1`. For the sets `𝔓_j(X)` this
  membership is Supplement `lem:free-field-pairs` over the trivial pair.

For the regular terms see `RegularFamily.exists_sum_norm_mixedAffineForm_le`, where the radius `ρ`
is that of the spaces `𝔘^c_j(X; α₀, α₁)`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.RegularFamily

open RetainedSmallField Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {E₀ κ β ρ : ℝ}
  {b : (C.pi (j + 1) hj).Idx} {o : Site C.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The affine Hessian of one term** (Supplement, the proof of `lem:cell-identity`(i)), for a
domain `X` through the cell `b` in the cube of half the side of the torus about it: Cauchy's
estimate, with one unit of the rate `κ` for the growth of the affine fields. -/
theorem norm_mixedAffineForm_le {X : Finset (C.pi (j + 1) hj).Idx} {z : (C.cells (j + 1) hj).Idx}
    {𝔇 : Set (PairOn N ((C.pi (j + 1) hj).unionSites X))}
    (hol : PairOn.HolomorphicAlong G Set.univ 𝔇 fun q ↦ E X q z)
    (hbound : ∀ q ∈ 𝔇, ‖E X q z‖ ≤ E₀ * Real.exp (-κ * (C.pi (j + 1) hj).linSize X))
    (h32 : 32 * (C.pi (j + 1) hj).side ≤ C.size) (hG : G.LieInput) (hρ : 0 < ρ)
    (hmem : ∀ {v : Form1 N C.size × Form1 N C.size},
      IsNearSize G C.toScales ((C.pi (j + 1) hj).unionSites X) (j + 1) β ρ v →
      nearPair (C.spacing 0 : ℂ) ((C.pi (j + 1) hj).unionSites X) v.1 v.2 ∈ 𝔇)
    (ho : o ∈ (C.pi (j + 1) hj).sites b) (hX : Cubes.IsConn X) (hb : b ∈ X)
    (hQ : (C.pi (j + 1) hj).unionSites X ⊆
      siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
    {F F' : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC) :
    ‖E.mixedAffineForm hG (C.spacing 0) o F F' X z‖ ≤
      1024 * ρ⁻¹ ^ 2 * E₀ * (C.M : ℝ) ^ 2 * C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F'‖ *
        Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) := by
  by_cases hf : F = 0
  · simp [hf, mixedAffineForm, Prod.mk_zero_zero]
  by_cases hf' : F' = 0
  · simp [hf', mixedAffineForm, Prod.mk_zero_zero]
  have hf₁ := norm_pos_iff.mpr hf
  have hf₂ := norm_pos_iff.mpr hf'
  have hd := (C.pi (j + 1) hj).linSize_nonneg X
  have hM : 0 < (C.M : ℝ) := by exact_mod_cast pow_pos C.L_pos C.eM
  have ha := C.spacing_pos (j + 1)
  have hB := (norm_nonneg _).trans
    (hbound _ (trivial_mem_of_forall_isNearSize (S := C.toScales) hG hρ.le hmem))
  have hE₀ : 0 ≤ E₀ := nonneg_of_mul_nonneg_left hB (Real.exp_pos _)
  refine (hol.norm_secondForm_nearChart_le (S := C.toScales) hbound hG hmem hρ
    (by positivity) (by positivity)
    (isNearSize_constCurvatureForm_affine hG h32 ho hX hb hQ hF β)
    (isNearSize_constCurvatureForm_affine hG h32 ho hX hb hQ hF' β)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) hB)
    (by positivity)).trans ?_
  exact (affine_decay_le hd hE₀ hf₁.le hf₂.le).trans_eq (by ring)

/-- **Supplement `lem:cell-identity`(i) for the families of either kind**, on one torus: let the
terms of `E` be holomorphic along the families of the pairs of `𝔇 X` and bounded there by
`E₀ e^{-κ d(X)}`, and let `𝔇 X` contain the pairs of the size `ρ`. Then the sum over the points of
the cell `b` and any collection of domains of sizes `d(X) ≥ D` through `b`, in the cube of half the
side of the torus about it, has the bound of the Supplement, with `K₀ = ρ⁻¹`. -/
theorem sum_norm_mixedAffineForm_le {𝔇 : PairSets N (C.pi (j + 1) hj)}
    (hol : ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
      ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
      PairOn.HolomorphicAlong G Set.univ (𝔇 X) fun q ↦ E X q z)
    (hbound : ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
      ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X), ∀ q ∈ 𝔇 X,
      ‖E X q z‖ ≤ E₀ * Real.exp (-κ * (C.pi (j + 1) hj).linSize X))
    (h32 : 32 * (C.pi (j + 1) hj).side ≤ C.size) (hG : G.LieInput) (hκ : kappaC + 1 ≤ κ)
    (hρ : 0 < ρ)
    (hmem : ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num, ∀ {v : Form1 N C.size × Form1 N C.size},
      IsNearSize G C.toScales ((C.pi (j + 1) hj).unionSites X) (j + 1) β ρ v →
      nearPair (C.spacing 0 : ℂ) ((C.pi (j + 1) hj).unionSites X) v.1 v.2 ∈ 𝔇 X)
    (ho : o ∈ (C.pi (j + 1) hj).sites b)
    {F F' : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    {D : ℝ} {s : Finset (Finset (C.pi (j + 1) hj).Idx)}
    (hs : ∀ X ∈ s, Cubes.IsConn X ∧ b ∈ X ∧ D ≤ (C.pi (j + 1) hj).linSize X ∧
      (C.pi (j + 1) hj).unionSites X ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) :
    ∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b), ∑ X ∈ s,
        ‖E.mixedAffineForm hG (C.spacing 0) o F F' X z‖ ≤
      1024 * PolymerGrid.D7 * ρ⁻¹ ^ 2 * E₀ * C.M ^ 6 *
        Real.exp (-(κ - kappaC - 1) * D) * C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F'‖ := by
  have hmem_unionSites {X : Finset (C.pi (j + 1) hj).Idx} (hb : b ∈ X)
      {z : (C.cells (j + 1) hj).Idx}
      (hz : z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)) :
      z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X) := by
    rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites,
      CubeGrid.mem_sites.mp (CubeGrid.mem_pointsIn.mp hz)]
    exact hb
  obtain ⟨A, hA⟩ : ∃ A, A = 1024 * ρ⁻¹ ^ 2 * E₀ * (C.M : ℝ) ^ 2 * C.spacing (j + 1) ^ 4 *
    ‖F‖ * ‖F'‖ := ⟨_, rfl⟩
  have hsum (z) (hz : z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b)) :
      ∑ X ∈ s, ‖E.mixedAffineForm hG (C.spacing 0) o F F' X z‖ ≤
        A * Real.exp (-((κ - 1 - kappaC) * D)) * PolymerGrid.D7 := by
    have hb₁ : ({b} : Finset _) ∈ Cubes.domains (C.pi (j + 1) hj).num :=
      Cubes.mem_domains.2 (Cubes.isConn_singleton b)
    have hE₀ : 0 ≤ E₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      (hbound _ hb₁ z (hmem_unionSites (mem_singleton_self b) hz) _
        (trivial_mem_of_forall_isNearSize (S := C.toScales) hG hρ.le (hmem _ hb₁))))
      (Real.exp_pos _)
    have ht := CubeGrid.norm_sum_domains_le (π := C.pi (j + 1) hj) (κ := κ - 1) (D := D)
      (A := A) (by linarith) (by rw [hA]; positivity) b (s := s)
      (fun X hX ↦ ⟨(hs X hX).1, (hs X hX).2.1⟩)
      (fun X hX ↦ (hs X hX).2.2.1)
      (fun X ↦ (‖E.mixedAffineForm hG (C.spacing 0) o F F' X z‖ : ℂ)) fun X hX ↦ by
        obtain ⟨hXc, hb, -, hQ⟩ := hs X hX
        have hXd := Cubes.mem_domains.2 hXc
        rw [Complex.norm_real, norm_norm, hA]
        exact norm_mixedAffineForm_le (hol X hXd z (hmem_unionSites hb hz))
          (hbound X hXd z (hmem_unionSites hb hz)) h32 hG hρ (hmem X hXd) ho hXc hb hQ hF hF'
    rwa [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)] at ht
  refine (sum_le_card_nsmul _ _ _ hsum).trans_eq ?_
  rw [CubeSystem.card_pointsIn_pi hj, nsmul_eq_mul, Nat.cast_pow,
    show κ - 1 - kappaC = κ - kappaC - 1 by ring, neg_mul, hA]
  ring

/-- **Supplement `lem:cell-identity`(i) for the second family** (Core `def:derived-terms`), on one
torus: for a family which is regular along the pairs of `𝔒` with their gauge fields, if the pairs of
the size `ρ` lie in `𝔒` over the gauge field `1`; here `K₀ = ρ⁻¹`. -/
theorem IsRegularAlong.sum_norm_mixedAffineForm_le {𝔒 : PairSetsOver N (C.pi (j + 1) hj)}
    (hE : E.IsRegularAlong G 𝔒 E₀ κ)
    (h32 : 32 * (C.pi (j + 1) hj).side ≤ C.size) (hG : G.LieInput) (hκ : kappaC + 1 ≤ κ)
    (hρ : 0 < ρ)
    (hmem : ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num, ∀ {v : Form1 N C.size × Form1 N C.size},
      IsNearSize G C.toScales ((C.pi (j + 1) hj).unionSites X) (j + 1) β ρ v →
      (nearPair (C.spacing 0 : ℂ) ((C.pi (j + 1) hj).unionSites X) v.1 v.2, 1) ∈ 𝔒 X)
    (ho : o ∈ (C.pi (j + 1) hj).sites b)
    {F F' : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    {D : ℝ} {s : Finset (Finset (C.pi (j + 1) hj).Idx)}
    (hs : ∀ X ∈ s, Cubes.IsConn X ∧ b ∈ X ∧ D ≤ (C.pi (j + 1) hj).linSize X ∧
      (C.pi (j + 1) hj).unionSites X ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) :
    ∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b), ∑ X ∈ s,
        ‖E.mixedAffineForm hG (C.spacing 0) o F F' X z‖ ≤
      1024 * PolymerGrid.D7 * ρ⁻¹ ^ 2 * E₀ * C.M ^ 6 *
        Real.exp (-(κ - kappaC - 1) * D) * C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F'‖ :=
  RegularFamily.sum_norm_mixedAffineForm_le (𝔇 := fun X ↦ {q | (q, 1) ∈ 𝔒 X})
    (fun X hX z hz ↦ hE.holomorphicAlong X hX z hz 1)
    (fun X hX z hz q hq ↦ hE.norm_le X hX z hz q ⟨1, hq⟩) h32 hG hκ hρ hmem ho hF hF' hs

end CoreLean.WilsonLoop.RegularFamily

end
