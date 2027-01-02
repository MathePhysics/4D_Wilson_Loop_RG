module

public import CoreLean.MovedPlaquette
public import CoreLean.WilsonLoop.Core.AverageCurvature
public import CoreLean.WilsonLoop.FixedVolumeGap.Bianchi
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.ProdEqOne

/-!
# The linear Bianchi identity with a quadratic error

The proof of Supplement `eq:cut-holder` uses two first-order equations for the curvature `F` of a
gauge field near `1`.  The second is `dF = O(η²)`, with the flat forward exterior difference `d`:
"multiply the six oriented faces of an elementary cube, transported to one corner in the order
cancelling their edges. The linear part is the alternating sum of the six deviations [...].
Removing the transports costs `Cη²b³`. Apply the linear map `π Im` and divide by `b³`."

The product of the six faces is the lattice Bianchi identity `TorusField.plaq_bianchi`.  This file
takes its linear part.  For directions `μ, ν, ρ` at `x` the alternating sum is
`(P_{νρ}(x + e_μ) - P_{νρ}(x)) - (P_{μρ}(x + e_ν) - P_{μρ}(x)) + (P_{μν}(x + e_ρ) - P_{μν}(x))`,
the exterior difference of `TorusCochain.coboundary_triple`; the `1` in the deviations `P - 1`
cancels in each bracket.

## Main definitions

* `TorusField.edgeTransport`: the transport from `x` to `x + e_μ` along the opposite edge in the
  direction `ρ`.
* `TorusSite.bianchiFaces`, `TorusSite.bianchiBonds`: the faces and the bonds of the three-cell at
  which smallness is assumed.

## Main statements

* `TorusField.norm_plaq_bianchi_linear_le`: the alternating sum of the transported faces is at most
  `12 t²`, if the plaquettes are within `t` of `1`.
* `TorusField.norm_plaq_exteriorDiff_le`: without the transports it is at most `12 t² + 14 a t`, if
  the bonds are within `a` of `1`.
* `GField.norm_curv_exteriorDiff_le`: `‖dF‖ ≤ 26 √N K²` at mesh `b ≤ 1`, if the plaquettes are
  within `K b²` and the bonds within `K b` of `1`.

## Implementation notes

The factors are unitary, so the quadratic errors hold for every `t`, without `t ≤ 1`.  No smallness
of the face `P_{μν}(x)` is assumed: the identity expresses it by the other five.

## References

* Supplement `eq:cut-holder`; Core `def:current`, `lem:norms`(iv).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths MovedPlaquette

variable {N : ℕ} {G : GaugeGroup N} {d : ℕ} {n : Fin d → ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "e" => TorusSite.unit

/-- The five faces `p_{μρ}(x)`, `p_{νρ}(x)`, `p_{νρ}(x + e_μ)`, `p_{μρ}(x + e_ν)`, `p_{μν}(x + e_ρ)`
of the three-cell `μ, ν, ρ` at `x`, all but `p_{μν}(x)`. -/
def TorusSite.bianchiFaces (μ ν ρ : Fin d) (x : TorusSite n) :
    Set (Fin d × Fin d × TorusSite n) :=
  {(μ, ρ, x), (ν, ρ, x), (ν, ρ, x + e μ), (μ, ρ, x + e ν), (μ, ν, x + e ρ)}

/-- The five bonds of the three-cell `μ, ν, ρ` at `x` which transport its far faces to `x`. -/
def TorusSite.bianchiBonds (μ ν ρ : Fin d) (x : TorusSite n) : Set (Fin d × TorusSite n) :=
  {(ρ, x), (μ, x + e ρ), (ρ, x + e μ), (ν, x + e ρ), (ρ, x + e ν)}

namespace TorusField

open TorusSite

/-- The transport `U_ρ(x) U_μ(x + e_ρ) U_ρ(x + e_μ)⁻¹` from `x` to `x + e_μ` along the three other
bonds of the plaquette in the directions `ρ, μ`. -/
def edgeTransport (V : TorusField G n) (ρ μ : Fin d) (x : TorusSite n) : G.carrier :=
  V ρ x * V μ (x + e ρ) * (V ρ (x + e μ))⁻¹

private theorem isU (g : G.carrier) : IsU (g : GLN) := G.unitary _ g.2

/-- A unitary matrix has norm at most `1`, also in size `0`. -/
private theorem norm_coe_le_one (g : G.carrier) : ‖((g : GLN) : Mat)‖ ≤ 1 := by
  cases isEmpty_or_nonempty (Fin N)
  · rw [Subsingleton.elim ((g : GLN) : Mat) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary (isU g)).le

/-- The deviation of a conjugate `g P g⁻¹` from `1` is that of `P`. -/
private theorem norm_conj_sub_one (g P : G.carrier) :
    ‖((↑(g * P * g⁻¹) : GLN) : Mat) - 1‖ = ‖((P : GLN) : Mat) - 1‖ := by
  simpa using norm_conj_sub_one' (h := (P : GLN)) (isU g)

/-- `P⁻¹ - 1` is `-(P - 1)` up to `‖P - 1‖²`. -/
private theorem norm_inv_add_sub_two_le (P : G.carrier) {t : ℝ}
    (hP : ‖((P : GLN) : Mat) - 1‖ ≤ t) :
    ‖(((↑(P⁻¹) : GLN) : Mat) - 1) + (((P : GLN) : Mat) - 1)‖ ≤ t ^ 2 := by
  have h : (((↑(P⁻¹) : GLN) : Mat) - 1) + (((P : GLN) : Mat) - 1) =
      -((((↑(P⁻¹) : GLN) : Mat) - 1) * (((P : GLN) : Mat) - 1)) := by
    rw [Subgroup.coe_inv, sub_mul, mul_sub, Units.inv_mul]
    noncomm_ring
  have hinv : ‖((↑(P⁻¹) : GLN) : Mat) - 1‖ ≤ t := by
    rwa [Subgroup.coe_inv, norm_inv_sub_one' (isU P)]
  rw [h, norm_neg, sq]
  exact (norm_mul_le _ _).trans
    (mul_le_mul hinv hP (norm_nonneg _) ((norm_nonneg _).trans hP))

/-- Removing a transport within `a` of `1` from a plaquette within `t` of `1` costs `2 a t`. -/
private theorem norm_sub_conj_le (g P : G.carrier) {a t : ℝ}
    (hg : ‖((g : GLN) : Mat) - 1‖ ≤ a) (hP : ‖((P : GLN) : Mat) - 1‖ ≤ t) :
    ‖((P : GLN) : Mat) - ((↑(g * P * g⁻¹) : GLN) : Mat)‖ ≤ 2 * a * t := by
  have h : ((P : GLN) : Mat) - ((↑(g * P * g⁻¹) : GLN) : Mat) =
      (((P : GLN) : Mat) - 1) - Ad (g : GLN) (((P : GLN) : Mat) - 1) := by
    simp [Ad, mul_sub, sub_mul]
  have ha := (norm_nonneg _).trans hg
  rw [h]
  exact (norm_sub_Ad_le G g.2 _).trans (by gcongr)

/-- The transport along three bonds within `a` of `1` is within `3 a` of `1`. -/
theorem norm_edgeTransport_sub_one_le (V : TorusField G n) (ρ μ : Fin d) (x : TorusSite n) {a : ℝ}
    (h₁ : ‖((V ρ x : GLN) : Mat) - 1‖ ≤ a) (h₂ : ‖((V μ (x + e ρ) : GLN) : Mat) - 1‖ ≤ a)
    (h₃ : ‖((V ρ (x + e μ) : GLN) : Mat) - 1‖ ≤ a) :
    ‖((V.edgeTransport ρ μ x : GLN) : Mat) - 1‖ ≤ 3 * a := by
  have h₄ := norm_mul_sub_one_le (h := ((V ρ (x + e μ))⁻¹ : GLN)) ((isU (V ρ x)).mul
    (isU (V μ (x + e ρ))))
  rw [norm_inv_sub_one' (isU _)] at h₄
  have h₅ := norm_mul_sub_one_le (h := (V μ (x + e ρ) : GLN)) (isU (V ρ x))
  simp only [edgeTransport, Subgroup.coe_mul, Subgroup.coe_inv]
  linarith

/-- **The linear Bianchi identity with transports** (Supplement, the proof of `eq:cut-holder`): the
alternating sum of the deviations from `1` of the six faces of a three-cell, those not at `x`
transported to `x`, is at most `12 t²`, if the five faces `bianchiFaces μ ν ρ x` are within `t` of
`1`.  The product of five factors costs `10 t²`, the two inverse faces `t²` each. -/
theorem norm_plaq_bianchi_linear_le (V : TorusField G n) (μ ν ρ : Fin d) (x : TorusSite n) {t : ℝ}
    (h : ∀ p ∈ bianchiFaces μ ν ρ x, ‖((V.plaq p.1 p.2.1 p.2.2 : GLN) : Mat) - 1‖ ≤ t) :
    ‖(((↑(V.edgeTransport ρ μ x * V.plaq ν ρ (x + e μ) * (V.edgeTransport ρ μ x)⁻¹) : GLN) : Mat) -
          ((V.plaq ν ρ x : GLN) : Mat)) -
        (((↑(V.edgeTransport ρ ν x * V.plaq μ ρ (x + e ν) * (V.edgeTransport ρ ν x)⁻¹) : GLN) :
          Mat) - ((V.plaq μ ρ x : GLN) : Mat)) +
        (((↑(V ρ x * V.plaq μ ν (x + e ρ) * (V ρ x)⁻¹) : GLN) : Mat) -
          ((V.plaq μ ν x : GLN) : Mat))‖ ≤ 12 * t ^ 2 := by
  simp only [bianchiFaces, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨hA, hE, hB, hD, hC⟩ := h
  -- The five factors of the Bianchi identity.
  set A := V.plaq μ ρ x
  set E := V.plaq ν ρ x
  set B := V.edgeTransport ρ μ x * V.plaq ν ρ (x + e μ) * (V.edgeTransport ρ μ x)⁻¹ with hBdef
  set D := V.edgeTransport ρ ν x * V.plaq μ ρ (x + e ν) * (V.edgeTransport ρ ν x)⁻¹ with hDdef
  set C := V ρ x * V.plaq μ ν (x + e ρ) * (V ρ x)⁻¹ with hCdef
  have hP : V.plaq μ ν x = A * B * C * D⁻¹ * E⁻¹ := by
    rw [plaq_bianchi V μ ν ρ x, hDdef, _root_.conj_inv]
    rfl
  rw [← norm_conj_sub_one (V.edgeTransport ρ μ x), ← hBdef] at hB
  rw [← norm_conj_sub_one (V.edgeTransport ρ ν x), ← hDdef] at hD
  rw [← norm_conj_sub_one (V ρ x), ← hCdef] at hC
  have hinv (Q : G.carrier) (hQ : ‖((Q : GLN) : Mat) - 1‖ ≤ t) :
      ‖((↑(Q⁻¹) : GLN) : Mat) - 1‖ ≤ t := by
    rwa [Subgroup.coe_inv, norm_inv_sub_one' (isU Q)]
  have hprod := List.norm_prod_sub_one_sub_sum_le_choose (t := t)
    (l := [A, B, C, D⁻¹, E⁻¹].map fun Q : G.carrier ↦ ((Q : GLN) : Mat))
    (by simp only [List.forall_mem_map]; exact fun Q _ ↦ norm_coe_le_one Q)
    (by simpa using ⟨hA, hB, hC, by simpa using hinv D hD, by simpa using hinv E hE⟩)
  have hsum := norm_add₃_le.trans (add_le_add_three hprod
    (norm_inv_add_sub_two_le D hD) (norm_inv_add_sub_two_le E hE))
  refine (le_of_eq ?_).trans (hsum.trans_eq ?_)
  · rw [hP, ← norm_neg]
    congr 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, Subgroup.coe_mul, Units.val_mul, mul_one, mul_assoc]
    abel
  · simp [Nat.choose]
    ring

/-- **The linear Bianchi identity** (Supplement, the proof of `eq:cut-holder`): the exterior
difference of the plaquettes on a three-cell is at most `12 t² + 14 a t`, if the faces
`bianchiFaces μ ν ρ x` are within `t` and the bonds `bianchiBonds μ ν ρ x` within `a` of `1`. -/
theorem norm_plaq_exteriorDiff_le (V : TorusField G n) (μ ν ρ : Fin d) (x : TorusSite n) {a t : ℝ}
    (h : ∀ p ∈ bianchiFaces μ ν ρ x, ‖((V.plaq p.1 p.2.1 p.2.2 : GLN) : Mat) - 1‖ ≤ t)
    (ha : ∀ b ∈ bianchiBonds μ ν ρ x, ‖((V b.1 b.2 : GLN) : Mat) - 1‖ ≤ a) :
    ‖(((V.plaq ν ρ (x + e μ) : GLN) : Mat) - ((V.plaq ν ρ x : GLN) : Mat)) -
        (((V.plaq μ ρ (x + e ν) : GLN) : Mat) - ((V.plaq μ ρ x : GLN) : Mat)) +
        (((V.plaq μ ν (x + e ρ) : GLN) : Mat) - ((V.plaq μ ν x : GLN) : Mat))‖ ≤
      12 * t ^ 2 + 14 * a * t := by
  have h₀ := V.norm_plaq_bianchi_linear_le μ ν ρ x h
  simp only [bianchiFaces, bianchiBonds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at h ha
  obtain ⟨-, -, hB, hD, hC⟩ := h
  obtain ⟨hρ, hμρ, hρμ, hνρ, hρν⟩ := ha
  have h₁ := norm_sub_conj_le _ _ (V.norm_edgeTransport_sub_one_le ρ μ x hρ hμρ hρμ) hB
  have h₂ := norm_sub_conj_le _ _ (V.norm_edgeTransport_sub_one_le ρ ν x hρ hνρ hρν) hD
  have h₃ := norm_sub_conj_le _ _ hρ hC
  rw [← norm_neg] at h₂
  have hsum := (norm_add_le _ _).trans (add_le_add h₀
    (norm_add₃_le.trans (add_le_add_three h₁ h₂ h₃)))
  refine (le_of_eq ?_).trans (hsum.trans_eq (by ring))
  congr 1
  abel

end TorusField

/-- **`dF = O(η²)`** (Supplement, the proof of `eq:cut-holder`): at mesh `0 < b ≤ 1`, the flat
forward exterior difference of the curvature `F = b⁻² π Im U(∂p)` on a three-cell is at most
`26 √N K²`, if the faces `bianchiFaces μ ν ρ x` are within `K b²` and the bonds
`bianchiBonds μ ν ρ x` within `K b` of `1`.  Both are assumed here (expected from the plaquette
bound and the gauge of coordinate paths in the proof of `eq:cut-holder`, with `K = C η`). -/
theorem GField.norm_curv_exteriorDiff_le [NeZero N] {m : ℕ} [NeZero m] (hG : G.LieInput)
    (V : GField G m) (μ ν ρ : Fin 4) (x : Site m) {b K : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (h : ∀ p ∈ TorusSite.bianchiFaces (n := fun _ ↦ m) μ ν ρ x,
      ‖((plaq V.toConfig p.1 p.2.1 p.2.2 : GLN) : Mat) - 1‖ ≤ K * b ^ 2)
    (ha : ∀ c ∈ TorusSite.bianchiBonds (n := fun _ ↦ m) μ ν ρ x,
      ‖((V c.1 c.2 : GLN) : Mat) - 1‖ ≤ K * b) :
    ‖b⁻¹ • ((curv b hG V.toConfig ν ρ (x + unit m μ) - curv b hG V.toConfig ν ρ x) -
        (curv b hG V.toConfig μ ρ (x + unit m ν) - curv b hG V.toConfig μ ρ x) +
        (curv b hG V.toConfig μ ν (x + unit m ρ) - curv b hG V.toConfig μ ν x))‖ ≤
      26 * Real.sqrt N * K ^ 2 := by
  have hcurv (i j : Fin 4) (y : Site m) : curv b hG V.toConfig i j y =
      (b ^ 2)⁻¹ • piIm hG (((plaq V.toConfig i j y : GLN) : Mat) - 1) := by
    have hp : ((plaq V.toConfig i j y : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
      rw [← TorusField.coe_plaq_const]
      exact G.unitary _ (Subtype.property _)
    rw [curv, piIm_sub_one hG hp, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  simp only [← TorusField.coe_plaq_const] at h
  have hd := TorusField.norm_plaq_exteriorDiff_le (n := fun _ ↦ m) V μ ν ρ x h ha
  simp only [TorusField.coe_plaq_const, TorusSite.unit_const] at hd
  simp only [hcurv, ← smul_sub, ← smul_add, ← map_sub, ← map_add, sub_sub_sub_cancel_right]
  rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ b⁻¹ * (b ^ 2)⁻¹ *
        (Real.sqrt N * (12 * (K * b ^ 2) ^ 2 + 14 * (K * b) * (K * b ^ 2))) := by
        gcongr
        exact (norm_piIm_le hG _).trans (by gcongr)
    _ = Real.sqrt N * K ^ 2 * (12 * b + 14) := by field_simp
    _ ≤ Real.sqrt N * K ^ 2 * (12 * 1 + 14) := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
