module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.AxialSmallTransports

/-!
# A field on the two blocks of a coarse bond, with small plaquettes and small transports

Core `lem:block-bond-comparison` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares two fields
`V`, `V̂` on the two blocks `B¹(c)` of a bond `c` of `T^{(n+1)}` which have the same average on `c`.
Its proof bounds each field separately, "A bond": if the plaquettes of `V` in `B¹(c)` are at most
`η` in the operator norm and its transports `V_𝔱(y, x)` from the centres `y` of the two blocks
are within `η'` of `1`, then on every bond `b` of `B¹(c)`

`‖V(b) - R‖ ≤ 2η'' + 180 L² η = 2η' + 564 L² η`,   `η'' = η' + 192 L² η`,

where `R = 1` if both ends of `b` lie in one block and `R = M(V)(c)` if `b` runs from the block of
`c₋` to that of `c₊` (`R` depends on `V` only through `M(V)(c)`).  The comparison of the two fields
is then the triangle inequality (`exists_norm_mul_inv_sub_one_le_of_stepAverage_eq`,
`Core/LargeFieldFactors.lean`).

This file proves the two cases, a bond in one block, where the Core's bound is
`2η'' + 36 L² η = 2η' + 420 L² η`, and a bond between the blocks, with a number `η₀ > 0` which
depends only on the group and the radius `r_G` of its logarithm.

## Main statements

* `CoreLean.WilsonLoop.Scales.plaquettesIn_blockPts_nonempty`: a block contains a plaquette.
* `CoreLean.WilsonLoop.exists_norm_sub_one_le_of_parent_eq`: "A bond" in one block `B¹(y)`,
  `‖V(b) - 1‖ ≤ 2η' + 420 L² η`.
* `CoreLean.WilsonLoop.exists_norm_sub_stepAverage_le_of_parent_eq`: "A bond" between the
  blocks, `‖V(b) - M(V)(c)‖ ≤ 2η' + 564 L² η`.

## Implementation notes

* **A bond in one block** is proved by the gauge transformation by the transports, which makes
  them trivial, and `lem:axial-smallness` in the operator norm with a constant uniform in `L`
  (`exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le`, `Core/AxialSmallnessOp.lean`),
  against the trivial field.  This gives `2η' + 59 L² η`; the Core's own route through the closed
  paths of the block gives `2η' + 420 L² η`, the statement.
* **A bond between the blocks** is the Core's route: the bond is within `26 L² η` of
  `V_𝔱(c₋, x)⁻¹ M(V)(c) V_𝔱(c₊, x + e_ρ)` (`exists_norm_val_sub_transport_mul_stepAverage_le`,
  `Core/AxialSmallnessBetweenOp.lean`, uniform in `L`), and the transports are within `η'` of
  `1`.  This gives `2η' + 26 L² η`; the statement is the Core's `2η' + 564 L² η`.
* The fields are gauge fields on the torus `T^{(n)}`, read on `B¹(y)` (`Scales.blockPts`) or on
  `B¹(c)` (`Scales.bondPts`), and the rules are the Core's `ax` and `m`
  (`TransportRule.eq_ax_or_eq_mean_iff`).

## References

* Core, `lem:block-bond-comparison` and its proof, `def:transports`, `def:average`,
  `lem:group-mean`, `lem:axial-poincare`, `lem:axial-smallness`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Finset LatticePaths

namespace WilsonLoop

open CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The bonds of the two blocks of a coarse bond -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **A block of order one contains a plaquette**: the plaquette `p_{01}` at the centre of the
block, whose corners lie within the distance `1 ≤ (L - 1)/2` of the centre. -/
theorem plaquettesIn_blockPts_nonempty (y : Site (S.cellNum (n + 1))) :
    (plaquettesIn (S.blockPts hn y)).Nonempty := by
  set z := S.centreChild n hn y
  have hz : S.blockCentre n hn z = z := S.blockCentre_centreChild hn y
  have hL : 1 ≤ (S.L - 1) / 2 := by have := S.three_le_L; omega
  have hmem : ∀ m : Fin 4 → ℤ, (∀ σ, (m σ).natAbs ≤ 1) → ofs z m ∈ S.blockPts hn y :=
    fun m hm ↦ mem_blockPts.2 ((congrArg _ (congrArg (ofs · m) hz.symm)).trans
      ((S.parent_ofs_blockCentre hn fun σ ↦ (hm σ).trans hL).trans
        (S.parent_centreChild hn y)))
  have e : ∀ (w : Fin 4 → ℤ) (σ : Fin 4), ofs z (w + Pi.single σ 1) = ofs z w + unit _ σ :=
    fun w σ ↦ RegularAverages.ofs1 z w σ
  refine ⟨(z, 0, 1), mem_plaquettesIn.2 ⟨Fin.zero_lt_one, fun w hw ↦ ?_⟩⟩
  simp only [plaqCorners, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · simpa only [ofs_zero] using hmem 0 (by simp)
  · have := hmem (0 + Pi.single 0 1) fun τ ↦ by fin_cases τ <;> simp
    rwa [e, ofs_zero] at this
  · have := hmem (0 + Pi.single 1 1) fun τ ↦ by fin_cases τ <;> simp
    rwa [e, ofs_zero] at this
  · have := hmem (0 + Pi.single 0 1 + Pi.single 1 1) fun τ ↦ by fin_cases τ <;> simp
    rwa [e, e, ofs_zero] at this

end Scales

/-! ### A field with small plaquettes and small transports -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **A bond in one block** (Core, the proof of `lem:block-bond-comparison`, "A bond", with
`y = y'`): there is a number `η₀ > 0`, depending only on the group and on the radius `r_G` of its
logarithm, with the following property.  Let `𝔱` be one of the Core's rules `ax`, `m`, `y` a point
of `T^{(n+1)}`, and `V` a gauge field on `T^{(n)}` whose plaquettes in the block `B¹(y)` are at
most `η` in the operator norm and whose transports from the centre of the block to its points are
within `η'` of `1`.  If `1200 L² η ≤ η₀`, then `‖V(b) - 1‖ ≤ 2η' + 420 L² η` on the bonds `b` of
`B¹(y)`: the Core's `2η'' + 36 L² η`, `η'' = η' + 192 L² η`.

The proof makes the transports trivial by the gauge transformation `u(z) = V_𝔱(y, z)`, which
moves the bond by at most `2η'` and keeps the plaquettes, and compares the transform with the
trivial field by `lem:axial-smallness` in the operator norm
(`exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le`), which gives `59 L² η`. -/
theorem exists_norm_sub_one_le_of_parent_eq (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (𝔱 : TransportRule G S),
      (𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG) →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (y : Site (S.cellNum (n + 1)))
        (V : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ →
      (∀ p ∈ plaquettesIn (S.blockPts hn y),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.blockPts hn y, ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ (μ : Fin 4) (x : Site (S.cellNum n)),
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = y →
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) = y →
        ‖(((V μ x : G.carrier) : GLN) : Mat) - 1‖ ≤ 2 * η' + 420 * S.L ^ 2 * η := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- no matrices of size `0` differ
    refine ⟨1, one_pos, fun S 𝔱 _ n hn y V η η' _ hP hT μ x hx _ ↦ ?_⟩
    obtain ⟨p, hp⟩ := S.plaquettesIn_blockPts_nonempty hn y
    have hη : 0 ≤ η := (norm_nonneg _).trans (hP p hp)
    have hη' : 0 ≤ η' := (norm_nonneg _).trans (hT x (Scales.mem_blockPts.2 hx))
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ‖M‖ = 0 := fun M ↦ by
      rw [Subsingleton.elim M 0, norm_zero]
    rw [h0]
    positivity
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c, hc, H⟩ := exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le hr hG
  refine ⟨1200 * c, by positivity, fun S 𝔱 h𝔱 n hn y V η η' hη hP hT μ x hx hx' ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (TransportRule.eq_ax_or_eq_mean_iff hr hG).1 h𝔱
  set 𝔱 := TransportRule.ofRetained S hr hG t
  obtain ⟨p, hp⟩ := S.plaquettesIn_blockPts_nonempty hn y
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hP p hp)
  set u := 𝔱.transport n hn V
  -- the transform by the transports against the trivial field
  have key := H S t n hn 1 (V.gauge u) η hη0 (by linarith) y
    (fun q _ ↦ by simp [hη0])
    (fun q hq ↦ by
      rw [GField.toConfig_gauge, plaq_gauge]
      exact (norm_conj_sub_one' (G.unitary _ (u q.1).2)).trans_le (hP q hq))
    (fun z _ ↦ by
      rw [𝔱.transport_gauge_transport hn V z, TransportRule.ofRetained_transportsOne hr hG t])
    μ x hx hx'
  simp only [Pi.one_apply, inv_one, mul_one] at key
  -- the transform moves the bond by at most `2η'`
  have hu : ‖(((V μ x * (V.gauge u μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 2 * η' := by
    have hη' : 0 ≤ η' := (norm_nonneg _).trans (hT x (Scales.mem_blockPts.2 hx))
    refine (bondDeviation_le_ofReal_iff (V := V) (W := V.gauge u) (b := (μ, x))
      (by positivity)).1 ?_
    rw [bondDeviation_comm]
    refine (bondDeviation_gauge_self_le V u (μ, x)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [two_mul]
    exact add_le_add (hT x (Scales.mem_blockPts.2 hx)) (hT _ (Scales.mem_blockPts.2 hx'))
  have e : V μ x = V μ x * (V.gauge u μ x)⁻¹ * V.gauge u μ x := (inv_mul_cancel_right _ _).symm
  have hL : 0 ≤ (S.L : ℝ) ^ 2 * η := by positivity
  calc ‖(((V μ x : G.carrier) : GLN) : Mat) - 1‖
      = ‖(((V μ x * (V.gauge u μ x)⁻¹ * V.gauge u μ x : G.carrier) : GLN) : Mat) - 1‖ := by
        rw [← e]
    _ ≤ ‖(((V μ x * (V.gauge u μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ +
        ‖(((V.gauge u μ x : G.carrier) : GLN) : Mat) - 1‖ := by
      rw [Subgroup.coe_mul]
      exact norm_mul_sub_one_le (G.unitary _ (Subtype.prop _))
    _ ≤ 2 * η' + 59 * S.L ^ 2 * η := add_le_add hu key
    _ ≤ 2 * η' + 420 * S.L ^ 2 * η := by linarith

/-- **A bond between the two blocks** (Core, the proof of `lem:block-bond-comparison`, "A bond",
with `y = c₋`, `y' = c₊`): there is a number `η₀ > 0`, depending only on the group and on the
radius `r_G` of its logarithm, with the following property.  Let `𝔱` be one of the Core's rules
`ax`, `m`, `c = (ρ, c₋)` a bond of `T^{(n+1)}`, and `V` a gauge field on `T^{(n)}` whose
plaquettes in `B¹(c)` are at most `η` in the operator norm and whose transports from the centres
of the two blocks to their points are within `η'` of `1`.  If `1200 L² η ≤ η₀`, then
`‖V(b) - M(V)(c)‖ ≤ 2η' + 564 L² η` on the bonds `b = (x, x + e_ρ)` from the block of `c₋` to
that of `c₊`: the Core's `2η'' + 180 L² η` with `η'' = η' + 192 L² η`.

The bond is within `26 L² η` of `V_𝔱(c₋, x)⁻¹ M(V)(c) V_𝔱(c₊, x + e_ρ)`
(`exists_norm_val_sub_transport_mul_stepAverage_le`), and the two transports are within `η'` of
`1`, which gives `2η' + 26 L² η`. -/
theorem exists_norm_sub_stepAverage_le_of_parent_eq (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (𝔱 : TransportRule G S),
      (𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG) →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1)))
        (V : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ x : Site (S.cellNum n),
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = c.2 →
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ c.1) =
          c.2 + unit _ c.1 →
        ‖(((V c.1 x : G.carrier) : GLN) : Mat) -
          (((stepAverage S hr n hn V c.1 c.2 : G.carrier) : GLN) : Mat)‖ ≤
          2 * η' + 564 * S.L ^ 2 * η := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- no matrices of size `0` differ
    refine ⟨1, one_pos, fun S 𝔱 _ n hn c V η η' _ hP hT x hx _ ↦ ?_⟩
    obtain ⟨p, hp⟩ := S.plaquettesIn_blockPts_nonempty hn c.2
    have hη : 0 ≤ η := (norm_nonneg _).trans
      (hP p (plaquettesIn_mono (S.blockPts_subset_bondPts (Or.inl rfl)) hp))
    have hη' : 0 ≤ η' := (norm_nonneg _).trans (hT x (Scales.mem_bondPts.2 (Or.inl hx)))
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ‖M‖ = 0 := fun M ↦ by
      rw [Subsingleton.elim M 0, norm_zero]
    rw [h0]
    positivity
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c₀, hc₀, H⟩ := exists_norm_val_sub_transport_mul_stepAverage_le hr hG
  refine ⟨1200 * c₀, by positivity, fun S 𝔱 h𝔱 n hn c V η η' hη hP hT x hx hx' ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (TransportRule.eq_ax_or_eq_mean_iff hr hG).1 h𝔱
  obtain ⟨p, hp⟩ := S.plaquettesIn_blockPts_nonempty hn c.2
  have hη0 : 0 ≤ η := (norm_nonneg _).trans
    (hP p (plaquettesIn_mono (S.blockPts_subset_bondPts (Or.inl rfl)) hp))
  have hL : 0 ≤ (S.L : ℝ) ^ 2 * η := by positivity
  -- the bond against the transports and the average
  have key := H S t n hn V η hη0 (by linarith) c.1 c.2 hP x hx hx'
  -- the transports against `1`
  have hT₁ := hT x (Scales.mem_bondPts.2 (Or.inl hx))
  set T := (TransportRule.ofRetained S hr hG t).transport n hn V x
  set T' := (TransportRule.ofRetained S hr hG t).transport n hn V (x + unit _ c.1)
  set M := stepAverage S hr n hn V c.1 c.2
  have hT₂ : ‖((T' : GLN) : Mat) - 1‖ ≤ η' := hT _ (Scales.mem_bondPts.2 (Or.inr hx'))
  have e := norm_mul_mul_sub_mul_mul_le (LatticeKappa.isU_of_mem T.2).inv
    (LatticeKappa.isU_of_mem M.2) (LatticeKappa.isU_of_mem T'.2) IsU.one
    (LatticeKappa.isU_of_mem M.2) IsU.one
  simp only [one_mul, mul_one, sub_self, norm_zero, add_zero, Units.val_one] at e
  rw [norm_inv_sub_one' (LatticeKappa.isU_of_mem T.2)] at e
  have t₁ := norm_sub_le_norm_sub_add_norm_sub (((V c.1 x : G.carrier) : GLN) : Mat)
    (((T⁻¹ * M * T' : G.carrier) : GLN) : Mat) (((M : G.carrier) : GLN) : Mat)
  push_cast at t₁ key e ⊢
  linarith

end WilsonLoop

end CoreLean
