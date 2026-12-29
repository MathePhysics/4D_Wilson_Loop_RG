module

public import CoreLean.OpNorm
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.TreeLoopsTorus

/-!
# A field with small plaquettes outside a box has an extension with small plaquettes

Let `P' ⊂ P` be two boxes on the torus, `P'` in the interior of `P`, and let `V` be a field whose plaquettes with their four corners in `P \ P'` are at most `η`. In
the gauge in which `V` is trivial on the tree of `(P, P')` it is within `5√N K²η` of `1` on the bonds of `P \ P'`, by the fillings of the closed paths of the tree
(`Core/TwoBoxLoops.lean`, `Core/TwoBoxSeam.lean`). In this gauge the extension is `1` on the bonds with an end in `P'`.

* `LatticePath.coord`: the coordinates of a point relative to a corner, as integers.
* `LatticePath.exists_extension_plaqDev_le`: the extension (Core, `lem:box-extension`, the first assertion).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.LatticePath

variable {m : ℕ} [NeZero m]

/-- The coordinates of the point `x` relative to the corner `x₀`. -/
def coord (x₀ x : Site m) : Pt := fun μ => ((x μ - x₀ μ).val : ℤ)

theorem proj_coord (x₀ x : Site m) : proj x₀ (coord x₀ x) = x := by
  funext μ
  simp [proj, coord]

variable {x₀ : Site m} {ℓv r s : Fin 4 → ℕ} {hr : ∀ μ, 0 < r μ} {hs : ∀ μ, 0 < s μ} {hrs : ∀ μ, r μ + s μ < ℓv μ}

theorem shell_coord (hℓ : ∀ μ, ℓv μ < m) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s) :
    (shellBoxes ℓv r s hr hs hrs).Shell (coord x₀ x) := by
  rw [mem_sdiff, mem_box_iff_val, mem_box_pt_iff_val fun μ => (hrs μ).trans (hℓ μ)] at hx
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨μ, hμ⟩ := not_forall.1 h2
  refine ⟨fun ν => ⟨Int.natCast_nonneg _, ?_⟩, μ, ?_⟩
  · have := h1 ν
    change ((x ν - x₀ ν).val : ℤ) ≤ (ℓv ν : ℤ) - 1
    omega
  · have := hs μ
    change ((x μ - x₀ μ).val : ℤ) < (r μ : ℤ) ∨ (r μ : ℤ) + s μ - 1 < ((x μ - x₀ μ).val : ℤ)
    omega

theorem coord_add_unit (hℓ : ∀ μ, ℓv μ < m) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv) (μ : Fin 4) : coord x₀ (x + unit m μ) = coord x₀ x + e μ := by
  have h1 := mem_box_iff_val.1 hx μ
  have h2 := hℓ μ
  funext ν
  have h3 := val_add_unit_sub (show (x μ - x₀ μ).val + 1 < m by omega) ν
  rw [coord, h3, Pi.add_apply, coord, e, Pi.single_apply]
  push_cast
  rfl

/-- A neighbour of a point of the inner box lies in the outer box. -/
theorem add_unit_mem_box (hr : ∀ μ, 0 < r μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) (hℓ : ∀ μ, ℓv μ < m) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv)
    {μ : Fin 4} (h : (x μ - x₀ μ).val < r μ + s μ) : x + unit m μ ∈ Cubes.box x₀ ℓv :=
  (add_unit_mem_box_iff_val hℓ hx μ).2 (by have := hrs μ; omega)

section Extension

variable {N : ℕ} {G : GaugeGroup N}

/-- **A field with small plaquettes outside a box has an extension with small plaquettes** (Core, `lem:box-extension`): for boxes `P' ⊂ P` on the torus with at most
`K` points on a side of `P`, a field `V` whose plaquettes with their four corners in `P \ P'` are at most `η` agrees off the bonds with an end in `P'` with a field
whose plaquettes with a corner in `P'` are at most `15 √N K² η`. -/
theorem exists_extension_plaqDev_le (hN : 0 < N) (hr : ∀ μ, 0 < r μ) (hs : ∀ μ, 0 < s μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) (hℓ : ∀ μ, ℓv μ < m) {K : ℕ}
    (hK : ∀ μ, ℓv μ ≤ K) (V : GField G m) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ p : Site m × Fin 4 × Fin 4, plaqCorners p.1 p.2.1 p.2.2 ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s → (plaqDev V p : ℝ) ≤ η) :
    ∃ V' : GField G m, (∀ μ x, x ∉ Cubes.box (pt x₀ r) s → x + unit m μ ∉ Cubes.box (pt x₀ r) s → V' μ x = V μ x) ∧
      ∀ p : Site m × Fin 4 × Fin 4, ¬ Disjoint (plaqCorners p.1 p.2.1 p.2.2) (Cubes.box (pt x₀ r) s) →
        (plaqDev V' p : ℝ) ≤ 15 * Real.sqrt N * K ^ 2 * η := by
  classical
  set B := shellBoxes ℓv r s hr hs hrs with hB
  set P := Cubes.box x₀ ℓv
  set P' := Cubes.box (pt x₀ r) s
  have hKB : ∀ ν, B.b ν - B.a ν < K := fun ν => by change (ℓv ν : ℤ) - 1 - 0 < K; have := hK ν; omega
  have hK1 : 1 ≤ K := by have := hK 0; have := hrs 0; have := hr 0; omega
  set F : Path →* G.carrier := FreeGroup.lift fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2) with hF
  have hbd : ∀ μ z, F (bd μ z) = V μ (proj x₀ z) := fun μ z => by simp [hF, bd]
  set η' := Real.sqrt N * η with hη'
  have hη'0 : 0 ≤ η' := mul_nonneg (Real.sqrt_nonneg _) hη
  -- the plaquettes of the fillings
  have hplq : ∀ q : Plq, q.In B.Shell → dev (F (bdry q.1.1 q.1.2 q.2)) ≤ η' := by
    rintro ⟨⟨μ, ν⟩, z⟩ ⟨h0, h1, h2, h3⟩
    have hc : plaqCorners (proj x₀ z) μ ν ⊆ P \ P' := by
      intro y hy
      simp only [plaqCorners, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact proj_mem hℓ h0
      · exact proj_add_e x₀ z μ ▸ proj_mem hℓ h1
      · exact proj_add_e x₀ z ν ▸ proj_mem hℓ h2
      · rw [← proj_add_e, ← proj_add_e]; exact proj_mem hℓ h3
    have h4 := h (proj x₀ z, μ, ν) hc
    have h5 : F (bdry μ ν z) = V μ (proj x₀ z) * V ν (proj x₀ z + unit m μ) * (V μ (proj x₀ z + unit m ν))⁻¹ * (V ν (proj x₀ z))⁻¹ := by
      simp only [bdry, map_mul, map_inv, hbd, proj_add_e]
    have h6 := opNorm_le_sqrt_mul_hs (((plaq V.toConfig μ ν (proj x₀ z) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1)
    rw [coe_plaqDev] at h4
    have h7 : dev (F (bdry μ ν z)) = ‖((plaq V.toConfig μ ν (proj x₀ z) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
      rw [dev, h5, plaq_eq]; rfl
    exact h7.trans_le (h6.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)))
  -- the gauge of the tree
  let u : Site m → G.carrier := fun x => if x ∈ P \ P' then F (B.tau (coord x₀ x)) else 1
  let V' : GField G m := fun μ x => if x ∈ P' ∨ x + unit m μ ∈ P' then (u x)⁻¹ * u (x + unit m μ) else V μ x
  have hin : ∀ μ x, x ∈ P' ∨ x + unit m μ ∈ P' → V'.gauge u μ x = 1 := fun μ x hx => by
    simp only [GField.gauge, V', ite_eq_left hx]; group
  have hout : ∀ μ x, x ∈ P → x + unit m μ ∈ P → dev (V'.gauge u μ x) ≤ 5 * K ^ 2 * η' := by
    intro μ x hx hx'
    by_cases hP : x ∈ P' ∨ x + unit m μ ∈ P'
    · rw [hin μ x hP, dev]
      simpa using by positivity
    obtain ⟨h1, h2⟩ := not_or.1 hP
    have m1 := mem_sdiff.2 ⟨hx, h1⟩
    have m2 := mem_sdiff.2 ⟨hx', h2⟩
    have s1 : B.Shell (coord x₀ x) := shell_coord hℓ m1
    have s2 : B.Shell (coord x₀ x + e μ) := coord_add_unit hℓ hx μ ▸ shell_coord hℓ m2
    have e1 : V'.gauge u μ x = F (B.tau (coord x₀ x) * bd μ (coord x₀ x) * (B.tau (coord x₀ x + e μ))⁻¹) := by
      simp only [GField.gauge, V', ite_eq_right hP, u, ite_eq_left m1, ite_eq_left m2, map_mul, map_inv, hbd, proj_coord, coord_add_unit hℓ hx μ]
    have hfill : ∃ Q : Multiset Plq, IsFilling (B.tau (coord x₀ x) * bd μ (coord x₀ x) * (B.tau (coord x₀ x + e μ))⁻¹) Q ∧ Q.card ≤ 5 * K ^ 2 ∧
        ∀ q ∈ Q, q.In B.Shell := by
      by_cases hsm : μ = 0 ∧ coord x₀ x 0 = B.c 0
      · obtain ⟨rfl, h0⟩ := hsm
        obtain ⟨Q, q1, q2, q3, -⟩ := B.exists_isFilling_seam hKB s1 h0
        exact ⟨Q, q1, q2, q3⟩
      · obtain ⟨Q, q1, q2, q3, -⟩ := B.exists_isFilling_bond hKB s1 s2 hsm
        exact ⟨Q, q1, q2.trans (by rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul (by omega) le_rfl |>.trans (Nat.mul_le_mul_right K (Nat.le_mul_of_pos_right 5 hK1))), q3⟩
    obtain ⟨Q, q1, q2, q3⟩ := hfill
    have h8 := q1.norm_lift_sub_one_le (V := fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) fun q hq => hplq q (q3 q hq)
    rw [e1]
    refine (show dev _ ≤ _ from h8).trans (mul_le_mul_of_nonneg_right ?_ hη'0)
    exact_mod_cast q2
  refine ⟨V', fun μ x h1 h2 => ite_eq_right (not_or.2 ⟨h1, h2⟩), ?_⟩
  rintro ⟨x, μ, ν⟩ hd
  have hC : 0 ≤ 5 * (K : ℝ) ^ 2 * η' := by positivity
  have hR : 15 * Real.sqrt N * K ^ 2 * η = 3 * (5 * (K : ℝ) ^ 2 * η') := by rw [hη']; ring
  rw [← plaqDev_gauge V' u, coe_plaqDev, hR]
  refine (hs_le_opNorm hN _).trans ?_
  set W := V'.gauge u with hW
  have hdev : ‖((plaq W.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ =
      dev (W μ x * W ν (x + unit m μ) * (W μ (x + unit m ν))⁻¹ * (W ν x)⁻¹) := by rw [dev, plaq_eq]; rfl
  rw [hdev]
  have d1 : dev (1 : G.carrier) = 0 := by simp [dev]
  by_cases hμν : μ = ν
  · subst hμν
    rw [mul_inv_cancel_right, mul_inv_cancel, d1]
    positivity
  -- the corners lie in the outer box
  obtain ⟨y, hy, hyP⟩ := not_disjoint_iff.1 hd
  have hPy := (mem_box_pt_iff_val fun κ => (hrs κ).trans (hℓ κ)).1 hyP
  have hyPP : y ∈ P := mem_box_iff_val.2 fun κ => by have := hPy κ; have := hrs κ; omega
  have step : ∀ z ∈ P, ∀ κ, (z κ - x₀ κ).val < r κ + s κ → z + unit m κ ∈ P := fun z hz κ hκ => add_unit_mem_box hr hrs hℓ hz hκ
  have back : ∀ z κ, z + unit m κ ∈ P → 0 < ((z + unit m κ) κ - x₀ κ).val → z ∈ P := fun z κ hz hκ => by
    have := (sub_unit_mem_box_iff_val hℓ hz κ).2 hκ
    rwa [add_sub_cancel_right] at this
  have other : ∀ (z : Site m) (κ l : Fin 4), l ≠ κ → (z + unit m κ) l = z l := fun z κ l hl => by simp [unit, hl]
  have pos : ∀ κ, 0 < (y κ - x₀ κ).val := fun κ => (hr κ).trans_le (hPy κ).1
  have hcor : x ∈ P ∧ x + unit m μ ∈ P ∧ x + unit m ν ∈ P ∧ x + unit m μ + unit m ν ∈ P := by
    simp only [plaqCorners, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · have h1 := step y hyPP μ (hPy μ).2
      exact ⟨hyPP, h1, step y hyPP ν (hPy ν).2, step _ h1 ν (by rw [other _ _ _ (Ne.symm hμν)]; exact (hPy ν).2)⟩
    · have h1 := back x μ hyPP (pos μ)
      exact ⟨h1, hyPP, step x h1 ν (by have := (hPy ν).2; rwa [other _ _ _ (Ne.symm hμν)] at this), step _ hyPP ν (hPy ν).2⟩
    · have h1 := back x ν hyPP (pos ν)
      exact ⟨h1, step x h1 μ (by have := (hPy μ).2; rwa [other _ _ _ hμν] at this), hyPP, by rw [add_right_comm]; exact step _ hyPP μ (hPy μ).2⟩
    · have h1 := back (x + unit m μ) ν hyPP (pos ν)
      have h2 : x + unit m ν ∈ P := by
        have h3 := pos μ
        rw [add_right_comm] at hyPP h3
        exact back _ μ hyPP h3
      exact ⟨back x μ h1 (by have := pos μ; rwa [other _ _ _ hμν] at this), h1, h2, hyPP⟩
  obtain ⟨c0, c1, c2, c3⟩ := hcor
  have b1 := hout μ x c0 c1
  have b2 := hout ν (x + unit m μ) c1 c3
  have b3 := hout μ (x + unit m ν) c2 (by rwa [add_right_comm])
  have b4 := hout ν x c0 c2
  have t : dev (W μ x * W ν (x + unit m μ) * (W μ (x + unit m ν))⁻¹ * (W ν x)⁻¹) ≤
      dev (W μ x) + dev (W ν (x + unit m μ)) + dev (W μ (x + unit m ν)) + dev (W ν x) := by
    refine (dev_mul_le _ _).trans (add_le_add ((dev_mul_le _ _).trans (add_le_add (dev_mul_le _ _) (dev_inv _).le)) (dev_inv _).le)
  refine t.trans ?_
  simp only [plaqCorners, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [hin μ y (.inl hyP), d1]; linarith only [b2, b3, b4]
  · rw [hin μ x (.inr hyP), d1]; linarith only [b2, b3, b4]
  · rw [hin ν x (.inr hyP), d1]; linarith only [b1, b2, b3]
  · rw [hin ν (x + unit m μ) (.inr hyP), d1]; linarith only [b1, b3, b4]

end Extension

end CoreLean.WilsonLoop.LatticePath
