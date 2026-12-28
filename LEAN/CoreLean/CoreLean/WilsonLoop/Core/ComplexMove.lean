module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.Lattice.ConfigMoveMove

/-!
# A small complex move of a configuration on a set of bonds

In `prop:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) and its proof the
configurations at a pair are compared with gauge fields on a set of bonds, where they are `e^{iB}V`
with a form `B` with values in `𝔤^c` which is at most `ε`.  Here this relation is a predicate.

## Main definitions

* `CoreLean.GaugeGroup.IsMoveOn`: `W = e^{iB}V` on the bonds of `T`, with `B` in `𝔤^c` and
  `‖B‖ ≤ ε`.

## Main statements

* `CoreLean.GaugeGroup.IsMoveOn.exists_form`: the matrices `B` as one field on `T`.
* `CoreLean.GaugeGroup.IsMoveOn.exists_move_between`: two small moves of one configuration differ by
  a move.
* `CoreLean.GaugeGroup.IsMoveOn.norm_mul_inv_sub_one_le`: `‖W V⁻¹ - 1‖ ≤ 2 ε` for `ε ≤ 1`.
* `CoreLean.GaugeGroup.IsMoveOn.bondDeviation_le`: the deviation of a small move of a gauge field.
* `CoreLean.GaugeGroup.IsMoveOn.norm_sub_one_le`: `‖W - 1‖ ≤ 2 ε + ‖V - 1‖` for a unitary `V`.
* `CoreLean.GaugeGroup.IsMoveOn.exists_path`: a move `e^{iB}V` is the end of the holomorphic path
  `t ↦ e^{itB}V`.

## References

* Core, `prop:box-pair`, `def:box-pair`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open AverageHolo WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`W` is a small complex move of `V` on the bonds of `T`** (Core, before `def:box-pair`, where
`W = M^n(𝐔)`, `V = M^n(U)` and `T` consists of the bonds in `X` with no end in `Λ_X`): on every bond
of `T` it is `e^{iB}V` with `B` in `𝔤^c` and `‖B‖ ≤ ε`. -/
def GaugeGroup.IsMoveOn (G : GaugeGroup N) (T : Finset (Fin 4 × Site n)) (V : Config N n) (ε : ℝ)
    (W : Config N n) : Prop :=
  ∀ b ∈ T, ∃ B ∈ G.lieC, ‖B‖ ≤ ε ∧ W b.1 b.2 = expU (Complex.I • B) * V b.1 b.2

namespace GaugeGroup.IsMoveOn

variable {T T' : Finset (Fin 4 × Site n)} {V W : Config N n} {ε ε' : ℝ}

/-- A move on `T` is one on a smaller set, and with a larger bound. -/
theorem mono (h : G.IsMoveOn T V ε W) (hT : T' ⊆ T) (hε : ε ≤ ε') : G.IsMoveOn T' V ε' W :=
  fun b hb ↦
    let ⟨B, hB, hBε, hW⟩ := h b (hT hb)
    ⟨B, hB, hBε.trans hε, hW⟩

/-- A configuration is a move of itself. -/
theorem self (hG : G.LieInput) (hε : 0 ≤ ε) : G.IsMoveOn T V ε V := fun _ _ ↦
  ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hε, by simp⟩

/-- The matrices `B` of the bonds as one field on `T`, of the norm at most `ε`. -/
theorem exists_form (h : G.IsMoveOn T V ε W) (hG : G.LieInput) (hε : 0 ≤ ε) :
    ∃ B : T → G.lieCSubmodule hG, ‖B‖ ≤ ε ∧
      ∀ b, W b.1.1 b.1.2 = expU (Complex.I • (B b : Mat)) * V b.1.1 b.1.2 := by
  choose B hB hBε hW using h
  exact ⟨fun b ↦ ⟨B b.1 b.2, hB b.1 b.2⟩,
    (pi_norm_le_iff_of_nonneg hε).2 fun b ↦ hBε b.1 b.2, fun b ↦ hW b.1 b.2⟩

/-- **The quotient of two moves of one configuration** (Core, `lem:product`): if `W₁` and `W₂` are
moves of `V` by at most `ε₁` and `ε₂` with `ε₁ + ε₂ ≤ 1/256`, then `W₂ = e^{iY}W₁` with
`‖Y‖ ≤ (5/4)(ε₁ + ε₂)`. -/
theorem exists_move_between {W₁ W₂ : Config N n} {ε₁ ε₂ : ℝ} (h₁ : G.IsMoveOn T V ε₁ W₁)
    (h₂ : G.IsMoveOn T V ε₂ W₂) (hε : ε₁ + ε₂ ≤ 1 / 256) {b : Fin 4 × Site n} (hb : b ∈ T) :
    ∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ 5 / 4 * (ε₁ + ε₂) ∧
      W₂ b.1 b.2 = expU (Complex.I • Y) * W₁ b.1 b.2 := by
  obtain ⟨Y₁, -, hY₁, e₁⟩ := h₁ b hb
  obtain ⟨Y₂, -, hY₂, e₂⟩ := h₂ b hb
  have hle : ‖Y₂‖ + ‖-Y₁‖ ≤ ε₁ + ε₂ := by rw [norm_neg]; linarith
  obtain ⟨e, hY⟩ := LatticeKappa.expU_mul_expU_of_add_le (hle.trans hε)
  refine ⟨_, hY.trans (by gcongr), ?_⟩
  rw [← e, e₁, e₂, smul_neg, ← expU_inv, mul_assoc, inv_mul_cancel_left]

/-- The quotient of a small move and the configuration is near `1`. -/
theorem norm_mul_inv_sub_one_le (h : G.IsMoveOn T V ε W) (hε : ε ≤ 1) {b : Fin 4 × Site n}
    (hb : b ∈ T) : ‖((W b.1 b.2 * (V b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * ε := by
  obtain ⟨B, -, hB, hW⟩ := h b hb
  rw [hW, mul_inv_cancel_right]
  exact (norm_expU_I_smul_sub_one_le_two_mul (hB.trans hε)).trans
    (mul_le_mul_of_nonneg_left hB zero_le_two)

/-- **The deviation of a small real move** (Core, `lem:logarithm`): if the field `V'` is a move of
the field `V` by at most `ε ≤ 1`, then `‖V'(b)V(b)⁻¹ - 1‖ ≤ 2ε`. -/
theorem bondDeviation_le {V V' : GField G n} (h : G.IsMoveOn T V.toConfig ε V'.toConfig)
    (hε : ε ≤ 1) {b : Fin 4 × Site n} (hb : b ∈ T) :
    bondDeviation V' V b ≤ ENNReal.ofReal (2 * ε) := by
  rw [bondDeviation_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (h.norm_mul_inv_sub_one_le hε hb)

/-- A small move of a unitary matrix near `1` is near `1`. -/
theorem norm_sub_one_le (h : G.IsMoveOn T V ε W) (hε : ε ≤ 1) {b : Fin 4 × Site n} (hb : b ∈ T)
    (hV : (V b.1 b.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(W b.1 b.2 : Mat) - 1‖ ≤ 2 * ε + ‖(V b.1 b.2 : Mat) - 1‖ := by
  have e : (W b.1 b.2 : Mat) - 1 = (((W b.1 b.2 * (V b.1 b.2)⁻¹ : GLN) : Mat) - 1) *
      (V b.1 b.2 : Mat) + ((V b.1 b.2 : Mat) - 1) := by
    rw [sub_mul, ← Units.val_mul, inv_mul_cancel_right]
    noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_left ((CStarRing.norm_mul_mem_unitary _ hV).trans_le
    (h.norm_mul_inv_sub_one_le hε hb)) _)

/-- A move of a field with values in `G` has its values in the group generated by the complexified
group and `G`. -/
theorem mem_sup {V : GField G n} (h : G.IsMoveOn T V.toConfig ε W) {b : Fin 4 × Site n}
    (hb : b ∈ T) : W b.1 b.2 ∈ G.complexified ⊔ G.carrier := by
  obtain ⟨B, hB, -, hW⟩ := h b hb
  exact hW ▸ mul_mem (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨B, hB, rfl⟩))
    (Subgroup.mem_sup_right (V b.1 b.2).2)

/-- The path from `V` to a move `W = e^{iB}V` of it on `T`: `e^{itB}V` on `T`, and `V` off `T`. -/
theorem exists_path (h : G.IsMoveOn T V ε W) (hG : G.LieInput) (hε : 0 ≤ ε) :
    ∃ p : ℂ → Config N n, p 0 = V ∧ (∀ b ∈ T, p 1 b.1 b.2 = W b.1 b.2) ∧
      (∀ t, G.IsMoveOn T V (‖t‖ * ε) (p t)) ∧
      ∀ (b : Fin 4 × Site n) (t : ℂ), AnalyticAt ℂ (fun t ↦ (p t b.1 b.2 : Mat)) t := by
  classical
  obtain ⟨B, hB, hW⟩ := h.exists_form hG hε
  refine ⟨fun t μ x ↦ if hb : (μ, x) ∈ T then expU (Complex.I • t • (B ⟨_, hb⟩ : Mat)) * V μ x
    else V μ x, ?_, fun b hb ↦ ?_, fun t b hb ↦ ?_, fun b t ↦ ?_⟩
  · funext μ x
    dsimp only
    split_ifs
    · refine Units.ext ?_
      simp
    · rfl
  · dsimp only
    rw [dite_eq_left (show (b.1, b.2) ∈ T from hb), one_smul]
    exact (hW ⟨b, hb⟩).symm
  · refine ⟨t • (B ⟨b, hb⟩ : Mat), (G.lieCSubmodule hG).smul_mem _ (B ⟨b, hb⟩).2, ?_,
      dite_eq_left (show (b.1, b.2) ∈ T from hb)⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm B _).trans hB) (norm_nonneg _)
  · dsimp only
    split_ifs
    · simp only [Units.val_mul, expU_val]
      exact ((NormedSpace.exp_analytic _).comp_of_eq
        ((analyticAt_id.smul analyticAt_const).fun_const_smul) rfl).fun_mul analyticAt_const
    · exact analyticAt_const

end GaugeGroup.IsMoveOn

end CoreLean
