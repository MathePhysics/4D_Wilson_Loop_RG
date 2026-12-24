module

public import CoreLean.LAStepGridRep

@[expose] public section

/-! # The constants of `def:derived-minimiser` with the conditions of the grid maps exist

`GridGood` asks that the radius `a^{v'}₁` of the moved data is small compared with numbers which depend on `G` and `h` only, with
the other constants fixed. The constants keep their properties when `a^{v'}₁` is replaced by a smaller positive number: it is
only the bound of the data in `DerivedConstants.uniform`, and `DerivedConstants.Good` does not concern it. So the constants of
`derivedConstants_exist_good` with a smaller `a^{v'}₁` satisfy `Good` and `GridGood`.
* `DerivedConstants.shrink`, `exists_gridGood`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedSmallField GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- The constants with a smaller radius of the moved data. -/
def _root_.CoreLean.RetainedSmallField.DerivedConstants.shrink {L : ℕ} (P : DerivedConstants hG L) (a : ℝ) (h0 : 0 < a)
    (h : a ≤ P.aV1') : DerivedConstants hG L :=
  { P with
    aV1' := a
    aV1'_pos := h0
    aV1'_le := h.trans P.aV1'_le
    uniform := fun S hS hm h1 h2 h3 h4 W hW ε hε hε' => P.uniform S hS hm h1 h2 h3 h4 W hW ε hε (hε'.trans h) }

/-- A condition of the grid maps holds for small `a^{v'}₁`. -/
theorem exists_gridCond {L : ℕ} (P : DerivedConstants hG L) (ha : 0 < P.aV1) {c C r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a (h0 : 0 < a) (h : a ≤ P.aV1'), a ≤ a₀ → GridCond c C r (P.shrink a h0 h) := by
  have hd := P.C_d'_pos
  have key : ∀ X t : ℝ, 0 < t → ∀ a : ℝ, 0 < a → a ≤ t / (|X| + 1) → X * a ≤ t := fun X t ht a h0 h => by
    have hX : 0 < |X| + 1 := by positivity
    calc X * a ≤ (|X| + 1) * a := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self X]) h0.le
      _ ≤ t := (le_div_iff₀' hX).1 h
  have h1 : 0 < P.C_d' * min P.aV1 r := mul_pos hd (lt_min ha hr)
  have h2 : 0 < c * P.C_d' := mul_pos hc hd
  refine ⟨min (P.C_d' * min P.aV1 r / (|C * P.C_d| + 1)) (c * P.C_d' / (|(L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d))| + 1)),
    lt_min (by positivity) (by positivity), fun a h0 h ha' => ⟨?_, ?_⟩⟩
  · exact key _ _ h1 a h0 (ha'.trans (min_le_left _ _))
  · have := key _ _ h2 a h0 (ha'.trans (min_le_right _ _))
    show (L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d * a)) ≤ c * P.C_d'
    linarith only [this]

/-- **The constants with the orbit clause and the conditions of the grid maps exist**, for every `C_d ≥ 1`, `C'_d > 0`, and
exponent `β_b ∈ (0, 1)`. -/
theorem exists_gridGood (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) (mMin : ℕ) {C_d C_d' : ℝ}
    (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d') {βb : ℝ} (hβb : 0 < βb) (hβb' : βb < 1) :
    ∃ P : DerivedConstants hG R.L, P.C_d = C_d ∧ P.C_d' = C_d' ∧ P.βb = βb ∧ mMin ≤ P.m₁ ∧ P.Good ∧
      GridGood G hG hGc hconn h hh P := by
  obtain ⟨P, h1, h2, h3, h4, hP⟩ := derivedConstants_exist_good R hG hGc hconn mMin hC_d hC_d' hβb hβb'
  have ha : 0 < P.aV1 := hP.2.2.2.2.1
  have s1 := (critical_transported G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  have s2 := (cube_inputs_transported G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  have s3 := (derivedBoundsA_map_S G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  obtain ⟨a₁, p1, H1⟩ := exists_gridCond P ha (C := LAc.ch3_2 (critical_transported G hG hGc hconn h hh)) s1.1 s1.2.2.1
  obtain ⟨a₂, p2, H2⟩ := exists_gridCond P ha (C := (cubeC G hG hGc hconn h hh).2.1) s2.1 s2.2.2.1
  obtain ⟨a₃, p3, H3⟩ := exists_gridCond P ha (C := LAc.ch3_2 (derivedBoundsA_map_S G hG hGc hconn h hh)) s3.1 s3.2.2.1
  have hm : 0 < min P.aV1' (min a₁ (min a₂ a₃)) := lt_min P.aV1'_pos (lt_min p1 (lt_min p2 p3))
  have l1 : min P.aV1' (min a₁ (min a₂ a₃)) ≤ min a₁ (min a₂ a₃) := min_le_right _ _
  exact ⟨P.shrink _ hm (min_le_left _ _), h1, h2, h3, h4, hP,
    ⟨H1 _ hm (min_le_left _ _) (l1.trans (min_le_left _ _)),
      H2 _ hm (min_le_left _ _) (l1.trans ((min_le_right _ _).trans (min_le_left _ _))),
      H3 _ hm (min_le_left _ _) (l1.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

end RetainedUnit
end CoreLean
