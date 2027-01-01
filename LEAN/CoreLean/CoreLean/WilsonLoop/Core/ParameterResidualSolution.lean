module

public import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
import CoreLean.ParamFieldT

/-!
# A solution identified by its translated fixed-point residual

The function `𝓗(𝔟; 𝔣) = T(𝒜(H₀𝔟; 𝔣) + H₀𝔟)` of the triple of a point (Core `def:operator-triple`,
`prop:parameter-field`(vii)) is read off from *any* fixed point of the map `Φ` of Core
`eq:triple-map` in the ball of radius `a₅`, not only from the canonical one; and a point `y` whose
residual `R = y - Φ_𝔣(y)` is known is the fixed point of the map with the translated source
`𝔣 - R`.  This is the last step of the proof of Supplement `prop:two-run-parameter-fields`: with
`y = A'' - 𝔄^A` and the residual of `eq:parameter-residual`,
`T^A(A'') = 𝓗^A(𝔟; 𝔣^A - R)`.

## Main statements

* `WalkFamilies.tripleFixedMapCan_sub_source`: `Φ_{𝔣 - R}(A) = Φ_𝔣(A) + R`.
* `WalkFamilies.tripleSolCan_eq_of_fixedPoint`: the reconstructed solution at a fixed point of the
  map in the ball.
* `ParameterFamilies.unshift_coe`: `T(A) = A - H 𝖣(A)` for a form supported in `Z(σ)`.
* `ParameterFamilies.IsDefinedAt.solutionAt_eq_unshift_of_fixedPoint`,
  `ParameterFamilies.IsDefinedAt.exists_solutionAt_fixedPoint`,
  `ParameterFamilies.IsDefinedAt.unshift_eq_solutionAt_sub_of_residual`: the same for the
  operators with parameters, at an admissible point.

## Implementation notes

All sizes are the field norm `‖·‖_{∞,*}` (`landauFieldNorm` with the weight `1`) of the ball of
Core `prop:triple-fixed-points`(ii); no bound of the solution in a response norm is assumed.

## References

* Core `eq:triple-map`, `def:operator-triple`, `prop:triple-fixed-points`(ii),
  `prop:parameter-field`(vii).
* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SequenceAverages SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Z : Set (Tor (ellT S.L S.mT))}

/-- **The source term enters the map of the fixed point by translation** (Core `eq:triple-map`):
`Φ_{𝔣 - R}(A) = Φ_𝔣(A) + R`. -/
theorem tripleFixedMapCan_sub_source (V : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (op : RetainedTripleSetOperators hG Z) (a₃ : ℝ) (Abar f R A : retainedTripleFineSpace hG Z) :
    tripleFixedMapCan hG Z V s op a₃ Abar (f - R) A =
      tripleFixedMapCan hG Z V s op a₃ Abar f A + R := by
  unfold tripleFixedMapCan
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E}
  {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)}
  {op : E → RetainedTripleSetOperators hG Z} {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The reconstructed solution at a fixed point of the map** (Core `def:operator-triple`,
`prop:triple-fixed-points`(ii)): for data `ν` with `‖H₀ν‖ ≤ a₅` and a source term with
`‖𝔣‖ ≤ a₅/4`, every fixed point `A` of the map with `‖A‖ ≤ a₅` gives
`𝓗(ν; 𝔣) = A + H₀ν - H 𝖣(A + H₀ν)`. -/
theorem tripleSolCan_eq_of_fixedPoint
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (ha₅ : 0 < a₅)
    (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    {ν : retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ} {f A : retainedTripleFineSpace hG Z}
    (hν : landauFieldNorm (V q₀) (fun _ ↦ 1) ((op q₀).H₀ ν).val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ ↦ 1) f.val ≤ a₅ / 4)
    (hA : landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅)
    (hfix : tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
      ((op q₀).H₀ ν) f A = A) :
    tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ν f =
      A + (op q₀).H₀ ν - (op q₀).H (tripleDcan hG Z (V q₀) (op q₀)
        (retainedLinearisingRadius S.L c₄ κ κ' B) (A + (op q₀).H₀ ν)) := by
  dsimp only [tripleSolCan]
  rw [tripleFcan_eq_of hFP ha₅ h4 hν hf A hA hfix, retainedTripleCompress_self]

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SequenceAverages SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`T(A) = A - H 𝖣(A)` for a form supported in `Z(σ)`** (Core `def:operator-triple`), with the
linearising map `tripleDcan` of the triple. -/
theorem unshift_coe (A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    E.unshift Yc σ s Φ A.val = (A - (E.operators Yc σ s Φ).H
      (tripleDcan hG _ Φ.U (E.operators Yc σ s Φ) E.a₃ A)).val := by
  rw [unshift, linearise_eq_tripleDcan, Submodule.coe_sub]

/-- **The function `𝓗(s; 𝔟)` with a source term, at a fixed point of the map** (Core
`prop:parameter-field`(vii), `def:operator-triple`): at an admissible point, for the lift
`𝔄 = H₀(s)𝔟` with `‖𝔄‖_{∞,*} ≤ a₅` and a source term with `‖𝔣‖_{∞,*} ≤ a₅/4`, every fixed point
`y` of the map `Φ` of Core `eq:triple-map` with the data `𝔄` and the source `𝔣` and with
`‖y‖_{∞,*} ≤ a₅` gives `𝓗(s; 𝔟; 𝔣) = T(y + 𝔄)`. -/
theorem IsDefinedAt.solutionAt_eq_unshift_of_fixedPoint (h : E.IsDefinedAt Yc σ s Φ)
    {𝔟 : LBond T → Mat} {f y : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)}
    (hlift : landauFieldNorm Φ.U (fun _ ↦ 1)
      ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val ≤ E.a₅)
    (hf : landauFieldNorm Φ.U (fun _ ↦ 1) f.val ≤ E.a₅ / 4)
    (hy : landauFieldNorm Φ.U (fun _ ↦ 1) y.val ≤ E.a₅)
    (hfix : tripleFixedMapCan hG _ Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ) E.a₃
      ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)) f y = y) :
    (E.solutionAt Yc σ s Φ 𝔟 f).val =
      E.unshift Yc σ s Φ (y + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val := by
  obtain ⟨_, _, _, _, _, _, h₃, h₅, h₄, -, -, -, -, -, _, -, hFP⟩ := h.exists_fixedPointsAt
  rw [h₃] at hfix
  have key := tripleSolCan_eq_of_fixedPoint hFP h₅ (h₃ ▸ h₄) hlift hf hy hfix
  rw [← h₃] at key
  rw [unshift_coe]
  exact congrArg Subtype.val key

/-- **The function `𝓗(s; 𝔟)` with a source term is read off from the fixed point** (Core
`prop:triple-fixed-points`(ii), `prop:parameter-field`(vii)): under the bounds of
`IsDefinedAt.solutionAt_eq_unshift_of_fixedPoint`, the map `Φ` of Core `eq:triple-map` has a fixed
point `y` with `‖y‖_{∞,*} ≤ a₅`, and `𝓗(s; 𝔟; 𝔣) = T(y + H₀(s)𝔟)`. -/
theorem IsDefinedAt.exists_solutionAt_fixedPoint (h : E.IsDefinedAt Yc σ s Φ)
    {𝔟 : LBond T → Mat}
    (hlift : landauFieldNorm Φ.U (fun _ ↦ 1)
      ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val ≤ E.a₅)
    (f : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))
    (hf : landauFieldNorm Φ.U (fun _ ↦ 1) f.val ≤ E.a₅ / 4) :
    ∃ y : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ),
      landauFieldNorm Φ.U (fun _ ↦ 1) y.val ≤ E.a₅ ∧
      tripleFixedMapCan hG _ Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ) E.a₃
        ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)) f y = y ∧
      (E.solutionAt Yc σ s Φ 𝔟 f).val =
        E.unshift Yc σ s Φ (y + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val := by
  obtain ⟨_, _, _, _, _, _, h₃, h₅, h₄, -, -, -, -, -, _, -, hFP⟩ := h.exists_fixedPointsAt
  obtain ⟨hb, hfix, -⟩ := tripleFcan_spec hFP h₅ (h₃ ▸ h₄) hlift hf
  rw [← h₃] at hb hfix
  exact ⟨_, hb, hfix, h.solutionAt_eq_unshift_of_fixedPoint hlift hf hb hfix⟩

/-- **A point identified by its residual** (Supplement `prop:two-run-parameter-fields`, the fixed
point of run A, with the residual `R` of `eq:parameter-residual`): at an admissible point, if
`‖H₀(s)𝔟‖_{∞,*} ≤ a₅`, `‖𝔣 - R‖_{∞,*} ≤ a₅/4`, `‖y‖_{∞,*} ≤ a₅` and `y - Φ_𝔣(y) = R` for the
map `Φ` of Core `eq:triple-map` with the data `H₀(s)𝔟`, then `T(y + H₀(s)𝔟) = 𝓗(s; 𝔟; 𝔣 - R)`.
Only the translated source needs to lie in the ball. -/
theorem IsDefinedAt.unshift_eq_solutionAt_sub_of_residual (h : E.IsDefinedAt Yc σ s Φ)
    {𝔟 : LBond T → Mat}
    (hlift : landauFieldNorm Φ.U (fun _ ↦ 1)
      ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val ≤ E.a₅)
    {f R y : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)}
    (hf : landauFieldNorm Φ.U (fun _ ↦ 1) (f - R).val ≤ E.a₅ / 4)
    (hy : landauFieldNorm Φ.U (fun _ ↦ 1) y.val ≤ E.a₅)
    (hR : y - tripleFixedMapCan hG _ Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ) E.a₃
      ((E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)) f y = R) :
    E.unshift Yc σ s Φ (y + (E.operators Yc σ s Φ).H₀ (rowsOf _ 𝔟)).val =
      (E.solutionAt Yc σ s Φ 𝔟 (f - R)).val := by
  refine (h.solutionAt_eq_unshift_of_fixedPoint hlift hf hy ?_).symm
  rw [tripleFixedMapCan_sub_source, ← hR, add_sub_cancel]

end CoreLean.WilsonLoop.ParameterFamilies
