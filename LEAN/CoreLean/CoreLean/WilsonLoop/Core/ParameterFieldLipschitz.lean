module

public import CoreLean.ParamCanonical3
public import CoreLean.ParamFieldH
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# The bound of the functions with parameters by their data and their source

The function `𝓗(s; 𝔟)` with a source term `𝔣` is Lipschitz in `(𝔟, 𝔣)` in the weighted norms
`‖·‖_{1,β}`, and vanishes at `(0, 0)`.  For run B of a step of two runs, whose source term is
`G̃^B(s)𝐉^B`, this bounds the field `𝓗^B` by `‖𝔟‖_{∞,(-1)} + γ`.

## Main statements

* `ParameterFamilies.IsDefinedAt.exists_fixedPointsAt`: the conclusions of Core
  `prop:triple-fixed-points` for the operators with parameters, with the sizes of the constants.
* `ParameterFamilies.response_solutionAt_sub_le`: the Lipschitz bound of `𝓗(s; 𝔟)` in the data and
  the source term.
* `ParameterFamilies.IsDefinedAt.a₃_pos`, `ParameterFamilies.IsDefinedAt.a₅_pos`,
  `ParameterFamilies.IsDefinedAt.solutionAt_zero`.
* `ParameterFamilies.IsTripleAt.responseNorm_force_le`: the bound (T3) of `G̃(s)f_𝔱` by the norm of
  `𝔱` on a set which contains the enlargement of `Z(σ)`.
* `TwoRunStep.isParameter_Y`, `TwoRunStep.a₃_pos`, `TwoRunStep.a₅_pos`, `TwoRunStep.C₁₉_nonneg`:
  every step admits the empty set of parameter cubes and has `0 < a₃`, `0 < a₅` and `0 ≤ C₁₉`.
* `ParameterFamilies.IsDefinedAt.lieSource`, `TwoRunStep.IsParameter.sourceNorm_enlargement_le`: the
  source `(K, ψ, p)` has values in `𝔤ᶜ`, and that of run B is at most `γ` near `Z(σ)`.
* `TwoRunStep.IsParameter.normB_force_le`: the source term of run B is at most `|B_s| γ`.
* `TwoRunStep.exists_normB_fieldB_le_of_mem_lieC`: the bound of `𝓗^B`, for complex parameters and
  data in `𝔤ᶜ`.

## Implementation notes

The source bounds `𝓗^B` by `eq:triple-fixed-bounds`, whose right side has terms of the second order,
and the lift (T1).  Here the bound is `eq:triple-solution-decay`, integrated along the segment from
`(0, 0)` to the data (`WalkLocal.tripleSolCan_lipschitz`).

## References

* Core `prop:triple-fixed-points`(iv), `eq:triple-fixed-bounds`, `eq:triple-solution-decay`,
  `prop:parameter-field`(ix).
* Supplement `prop:two-run-parameter-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The functions of a sequence -/

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

/-- **The fixed-point theorem for the operators with parameters** (Core `prop:parameter-field`(ix)):
the conclusions of `prop:triple-fixed-points` hold at the quadruple with the radii `a₃`, `a₅` of the
families, a bound `B' ≤ C₁₉ e^{16κ}` of `H₀(s)`, and a constant `C₇ ≤ C₁₉ e^{112κ}`. -/
theorem IsDefinedAt.exists_fixedPointsAt (h : E.IsDefinedAt Yc σ s Φ) :
    ∃ B' c₄ κ₀ κ₀' C₇ γ' : ℝ, E.a₃ = retainedLinearisingRadius T.L c₄ κ₀ κ₀' B' ∧ 0 < E.a₅ ∧
      4 * E.a₅ ≤ E.a₃ ∧ 1 ≤ C₇ ∧ 0 < B' ∧ B' ≤ E.C₁₉ * Real.exp (16 * κ) ∧
      C₇ ≤ E.C₁₉ * Real.exp (112 * κ) ∧
      (∀ 𝔟 : retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat, (∀ c, 𝔟 c ∈ G.lieC) →
        landauFieldNorm Φ.U (fun _ ↦ 1) ((E.operators Yc σ s Φ).H₀ 𝔟).val ≤
          B' * retainedTripleSetLayerNorm _ (fun _ ↦ 1) 𝔟) ∧
      RetainedTripleSetFixedPointsAt hG (ZSigma E.hD m n Yc σ) (0 : ℂ) (fun _ ↦ Φ.U)
        (fun _ ↦ (Φ.K, Φ.ψ, Φ.p)) (fun _ ↦ E.operators Yc σ s Φ) E.β B' E.θ γ' c₄ κ₀ κ₀' E.a₅
        C₇ := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨B', c₄, κ₀, κ₀', C₇, h₃, h₅, h₄, hC₇, hB, hB', hC₇', hH₀, hF⟩ :=
    (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.2.2.1
  exact ⟨B', c₄, κ₀, κ₀', C₇, _, h₃, h₅, h₄, hC₇, hB, hB', hC₇', hH₀, hF⟩

/-- The radius `a₅` of the families is positive (Core `prop:triple-fixed-points`). -/
theorem IsDefinedAt.a₅_pos (h : E.IsDefinedAt Yc σ s Φ) : 0 < E.a₅ := by
  obtain ⟨-, -, -, -, -, -, -, h₅, -⟩ := h.exists_fixedPointsAt
  exact h₅

/-- The radius `a₃` of the families is positive (Core `prop:triple-fixed-points`). -/
theorem IsDefinedAt.a₃_pos (h : E.IsDefinedAt Yc σ s Φ) : 0 < E.a₃ := by
  obtain ⟨-, -, -, -, -, -, -, h₅, h₄, -⟩ := h.exists_fixedPointsAt
  linarith

/-- **The function `𝓗(s; 𝔟)` vanishes for the data `0` and the source term `0`** (Core
`prop:parameter-field`(vii)). -/
theorem IsDefinedAt.solutionAt_zero (h : E.IsDefinedAt Yc σ s Φ) :
    E.solutionAt Yc σ s Φ 0 0 = 0 := by
  obtain ⟨B', c₄, κ₀, κ₀', C₇, γ', h₃, h₅, h₄, -, -, -, -, -, hF⟩ := h.exists_fixedPointsAt
  have := tripleSolCan_zero hF h₅ (h₃ ▸ h₄)
  rwa [← h₃] at this

/-- **The function `𝓗(s; 𝔟)` is Lipschitz in the data and the source term**, in every weighted norm
of the rate `θ/2` (Core `prop:triple-fixed-points`(iv), `eq:triple-solution-decay`, integrated along
the segment): for data in `𝔤ᶜ` on the rows of `Z(σ)` with `C₁₉ e^{16κ} ‖𝔟‖ < a₅`, and source terms
with `‖𝔣‖_{∞,*} < a₅/4`. -/
theorem response_solutionAt_sub_le (h : E.IsDefinedAt Yc σ s Φ) {𝔟 𝔟' : LBond T → Mat}
    {𝔣 𝔣' : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)}
    (h𝔟 : ∀ c, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c ∈ G.lieC)
    (h𝔟' : ∀ c, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟' c ∈ G.lieC)
    (hle : E.C₁₉ * Real.exp (16 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ)
      (fun _ ↦ 1) (rowsOf _ 𝔟) < E.a₅)
    (hle' : E.C₁₉ * Real.exp (16 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ)
      (fun _ ↦ 1) (rowsOf _ 𝔟') < E.a₅)
    (h𝔣 : landauFieldNorm Φ.U (fun _ ↦ 1) 𝔣.val < E.a₅ / 4)
    (h𝔣' : landauFieldNorm Φ.U (fun _ ↦ 1) 𝔣'.val < E.a₅ / 4)
    {w : Bp T → ℝ} (hw : landauWeightOfRate (E.θ / 2) w) :
    retainedTripleResponseNorm Φ.U w E.β
        ((E.solutionAt Yc σ s Φ 𝔟 𝔣).val - (E.solutionAt Yc σ s Φ 𝔟' 𝔣').val) ≤
      E.C₁₉ * Real.exp (112 * κ) *
        (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) w (rowsOf _ 𝔟 - rowsOf _ 𝔟') +
          retainedTripleResponseNorm Φ.U w E.β (𝔣 - 𝔣').val) := by
  obtain ⟨B', c₄, κ₀, κ₀', C₇, γ', h₃, h₅, h₄, hC₇, hB, hB', hC₇', hH₀, hF⟩ :=
    h.exists_fixedPointsAt
  have hsmall {𝔠 : LBond T → Mat} (hc : E.C₁₉ * Real.exp (16 * κ) * retainedTripleSetLayerNorm
      (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔠) < E.a₅) :
      B' * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔠) < E.a₅ :=
    (mul_le_mul_of_nonneg_right hB' (retainedTripleSetLayerNorm_nonneg _ _
      (fun _ ↦ zero_le_one) _)).trans_lt hc
  have key := tripleSolCan_lipschitz hF h₅ (h₃ ▸ h₄) hw (fun c ↦ h𝔟 c c.prop)
    (fun c ↦ h𝔟' c c.prop) (hsmall hle).le (hsmall hle').le
    ((hH₀ _ fun c ↦ h𝔟 c c.prop).trans_lt (hsmall hle))
    ((hH₀ _ fun c ↦ h𝔟' c c.prop).trans_lt (hsmall hle')) h𝔣 h𝔣' hB.le (zero_le_one.trans hC₇)
  rw [← h₃] at key
  refine key.trans (mul_le_mul_of_nonneg_right hC₇' (add_nonneg
    (retainedTripleSetLayerNorm_nonneg _ _ (fun y ↦ (hw.1 y).le) _) ?_))
  exact (landauFieldNorm_nonneg _ _ (fun y ↦ (hw.1 y).le) _).trans
    (retainedTripleResponseNorm_field_le _ _ hw.1 _ _)

/-- The source `(K, ψ, p)` of a quadruple at which the operators with parameters are defined has
values in `𝔤ᶜ`, and `K` is antisymmetric (Core `prop:parameter-field`). -/
theorem IsDefinedAt.lieSource (h : E.IsDefinedAt Yc σ s Φ) :
    RetainedTripleLieSource G (Φ.K, Φ.ψ, Φ.p) :=
  ⟨h.lie.2.1, h.skew, h.lie.2.2.1, h.lie.2.2.2⟩

/-- **The bound (T3) for a source on a set `Y` which contains the enlargement of `Z(σ)`** (Core
`def:operator-triple`): `‖G̃(s)f_𝔱‖_{1,b} ≤ |B| ‖𝔱‖_{b,1}`, with the norm of `𝔱` on `Y`. -/
theorem IsTripleAt.responseNorm_force_le {b B θ : ℝ} (h : E.IsTripleAt Yc σ s Φ b B θ)
    (hθ : 0 ≤ θ) {𝔱 : Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)} (h𝔱 : RetainedTripleLieSource (S := T) G 𝔱)
    {Y : Set (Tor (ellT T.L T.mT))}
    (hY : ∀ x, T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) → T.ef x ∈ Y) :
    retainedTripleResponseNorm Φ.U (fun _ ↦ 1) b
        (E.force Yc σ s Φ (retainedTripleSource Φ.U 𝔱)).val ≤
      |B| * retainedTripleSetSourceNorm Y Φ.U (fun _ ↦ 1) b 𝔱 := by
  obtain ⟨hK, hskew, hψ, hp⟩ := h𝔱
  refine (force_bound hG h.bounds (retainedLinearisingWeight_one _ hθ)
    (fun i j x _ ↦ ⟨hK i j x, hskew i j x⟩) (fun x _ ↦ hψ x) fun i x _ ↦ hp i x).trans ?_
  exact mul_le_mul (le_abs_self _)
    (retainedTripleSetSourceNorm_mono hY _ (fun _ ↦ zero_le_one) _ _)
    (sourceNorm_nonneg _ _ (fun _ ↦ one_pos) _ _) (abs_nonneg _)

end ParameterFamilies

/-! ### Parameters and constants of a step of two runs -/

namespace TwoRunStep

variable {ν : TwoRunNumbers}

/-- Taking `Y` itself as centre and no parameter cubes satisfies Supplement
`def:two-run-step`(i). -/
theorem isParameter_Y (T : TwoRunStep hG ν) : T.IsParameter T.Y ∅ 0 where
  centre := T.isCellUnion
  cells := by simp
  norm_le := by simp
  region_subset := by simp [ParameterFamilies.region]

/-- The common fixed point radius is positive at any step of two runs (Supplement
`prop:two-run-parameter-fields`, Core `prop:triple-fixed-points`). -/
theorem a₅_pos (T : TwoRunStep hG ν) : 0 < ν.a₅ :=
  T.numB.a₅_eq ▸ T.isParameter_Y.isDefinedAtB.a₅_pos

/-- The common radius of the linearising map is positive at any step of two runs (Supplement
`lem:two-run-linearising`, Core `prop:triple-fixed-points`). -/
theorem a₃_pos (T : TwoRunStep hG ν) : 0 < ν.a₃ :=
  T.numB.a₃_eq ▸ T.isParameter_Y.isDefinedAtB.a₃_pos

/-- The common field bound is nonnegative at any step of two runs (Supplement
`prop:two-run-parameter-fields`). -/
theorem C₁₉_nonneg (T : TwoRunStep hG ν) : 0 ≤ ν.C₁₉ :=
  T.numB.C₁₉_eq ▸ T.famB.hC

/-! ### The field of run B -/

section Force

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The points of the finest lattice of run B in the enlargement of `Z(σ)` lie in `Y`. -/
theorem IsParameter.mem_of_mem_enlargement (hs : T.IsParameter Yc σ s)
    {x : Site (SequenceAverages.N0 T.shift.fine)}
    (hx : T.shift.fine.ef x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) :
    T.shift.fine.ef x ∈ T.Y :=
  hs.region_subset ((mem_sitesB_of_mem_enlargement hx).1 0 0).1

/-- The norm of the source `𝔰 = (K, ψ, p)` of run B on the enlargement of `Z(σ)` is at most `γ`
(Supplement `def:two-run-step`(ii)). -/
theorem IsParameter.sourceNorm_enlargement_le (hs : T.IsParameter Yc σ s) :
    retainedTripleSetSourceNorm (S := T.shift.fine)
      (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1) ν.β₀
      (T.quadB.K, T.quadB.ψ, T.quadB.p) ≤ T.γ :=
  (retainedTripleSetSourceNorm_mono (S := T.shift.fine) (fun _ ↦ hs.mem_of_mem_enlargement) _
    (fun _ ↦ zero_le_one) _ _).trans T.source_le

/-- **The source term of run B** (Supplement `prop:two-run-parameter-fields`, the first step of the
proof): `‖G̃^B(s)𝐉^B‖^B_{1,β₀} ≤ |B_s| γ`, by (T3) at the exponent `β₀`. -/
theorem IsParameter.normB_force_le (hs : T.IsParameter Yc σ s) :
    T.normB (T.famB.force Yc σ s T.quadB T.quadB.J).val ≤ |ν.Bs| * T.γ := by
  exact ((T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).responseNorm_force_le ν.θ_pos.le
    hs.isDefinedAtB.lieSource fun _ ↦ id).trans
      (mul_le_mul_of_nonneg_left hs.sourceNorm_enlargement_le (abs_nonneg _))

end Force

variable (hG ν) in
/-- **The bound of the field of run B for complex parameters and data** (Supplement
`prop:two-run-parameter-fields`, the first step of the proof): for `α + γ ≤ c` and data in `𝔤ᶜ` at
the bonds of `Z(σ)` with `‖𝔟‖_{∞,(-1)} ≤ c`, `‖𝓗^B‖^B_{1,β₀} ≤ C (‖𝔟‖_{∞,(-1)} + γ)`. -/
theorem exists_normB_fieldB_le_of_mem_lieC :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c →
        T.normB (T.fieldB Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ) := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h₀ | h
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h₀.false T).elim⟩
  obtain ⟨T₀⟩ := h
  have ha := T₀.a₅_pos
  have hC := T₀.C₁₉_nonneg
  have hB := abs_nonneg ν.Bs
  set M := ν.C₁₉ * Real.exp (16 * ν.κfam) + |ν.Bs| + 1 with hM
  have hE : 0 ≤ ν.C₁₉ * Real.exp (16 * ν.κfam) := by positivity
  have hM₀ : 0 < M := by positivity
  -- the threshold `c = a₅ / (4M)` makes the data and the source term small
  have hc {K t : ℝ} (hK : 0 ≤ K) (hKM : K + 1 ≤ M) (ht : t ≤ ν.a₅ / (4 * M)) :
      K * t < ν.a₅ / 4 := by
    refine (mul_le_mul_of_nonneg_left ht hK).trans_lt ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨ν.a₅ / (4 * M), by positivity,
    ν.C₁₉ * Real.exp (112 * ν.κfam) * max 1 |ν.Bs|, by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 hs h𝔟 hle
  have hdef := hs.isDefinedAtB
  have hforce := hs.normB_force_le
  have h𝔣 : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
      (T.famB.force Yc σ s T.quadB T.quadB.J).val < T.famB.a₅ / 4 := by
    rw [T.numB.a₅_eq]
    exact ((retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _).trans hforce).trans_lt
      (hc hB (by linarith) (by linarith [T.α_nonneg]))
  have hzero : rowsOf (T.zB Yc σ) (0 : LBond T.shift.fine → Mat) = 0 := rfl
  have key := ParameterFamilies.response_solutionAt_sub_le hdef (𝔟 := 𝔟) (𝔟' := 0)
    (𝔣 := T.famB.force Yc σ s T.quadB T.quadB.J) (𝔣' := 0) h𝔟
    (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem)
    (by
      rw [T.numB.a₅_eq, T.numB.C₁₉_eq]
      exact (hc hE (by linarith) hle).trans (by linarith))
    (by
      rw [hzero, layerNorm_zero', mul_zero]
      exact hdef.a₅_pos) h𝔣
    (by
      rw [ZeroMemClass.coe_zero, landauFieldNorm_zero']
      linarith [hdef.a₅_pos])
    (retainedLinearisingWeight_one _ (half_pos T.famB.hθ).le)
  rw [hdef.solutionAt_zero, ZeroMemClass.coe_zero, sub_zero, hzero, sub_zero, sub_zero,
    T.numB.C₁₉_eq, T.numB.β_eq] at key
  refine key.trans ?_
  rw [mul_assoc _ (max 1 |ν.Bs|)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (T.normData_nonneg Yc σ 𝔟) (le_max_left _ _))
    (hforce.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) T.γ_nonneg))

end TwoRunStep

end CoreLean.WilsonLoop
