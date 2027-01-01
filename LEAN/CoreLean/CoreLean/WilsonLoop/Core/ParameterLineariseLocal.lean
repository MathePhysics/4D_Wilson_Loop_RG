module

public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient
public import CoreLean.WilsonLoop.Core.ParameterFamilyTerms
import CoreLean.CubeRepCharts
import CoreLean.LAFieldCongr
import CoreLean.ParamLocF
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic

/-!
# The linearising map reads the quadruple and the form in `Y(σ)`

The operators with parameters are sums over walks in `Y(σ)`, and the averages at the rows of `Z(σ)`
read the configuration and the form in cubes which lie in `Y(σ)`.  So the linearising map `𝖣` is the
same for two quadruples and two forms which agree in `Y(σ)`, and its analyticity passes from one to
the other.

## Main statements

* `ParameterFamilies.operators_congr`: the operators `H(s)`, `H₀(s)`, `G̃(s)` read the quadruple in
  `Y(σ)`.
* `ParameterFamilies.linearise_congr_of_support`: `𝖣` reads the form on the support boxes of the
  rows of `Z(σ)`.
* `ParameterFamilies.linearise_congr`: `𝖣` reads the quadruple and the form in `Y(σ)`.
* `ParameterFamilies.analyticAt_linearise_congr`: `𝖣` is analytic at a form if it is so for another
  quadruple at another form, which agree with the given ones in `Y(σ)`.

## Implementation notes

No statement asks that the quadruples are admissible, or that the forms are small: the two
equations which define `𝖣` are the same.

## References

* Core `def:parameter-operators`(ii), `def:operator-triple`, `lem:walk-expansion-parameters`,
  `prop:parameter-field`(iv).
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkFamilies SequenceOperators
  BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedVariational RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {X X' : Form1 N (SequenceAverages.N0 T)}

omit [NeZero N] in
/-- The projection of a one-form to the forms with values in `𝔤ᶜ` acts at each bond (Core
`def:operator-triple`). -/
theorem retainedLieProjection_apply (hG : G.LieInput) (X : Form1 N (SequenceAverages.N0 T))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    (retainedLieProjection hG X).val μ x = piProj hG (X μ x) := by
  change (bondsOf Set.univ μ).indicator (fun y ↦ piProj hG (X μ y)) x = piProj hG (X μ x)
  exact Set.indicator_of_mem (show x ∈ bondsOf Set.univ μ from ⟨trivial, trivial⟩) _

namespace ParameterFamilies

/-- An operator with parameters is the same at two quadruples which agree in `Y(σ)`: the walks with
a nonzero parameter run there (Core `lem:walk-expansion-parameters`(ii)). -/
private theorem opParam_congr_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {κ₁ : ObjKind (S := T) F} {κ₂ : ObjKind (S := T) (Form1 N (SequenceAverages.N0 T))}
    {𝔔 : DomFamily (S := T) (hM := E.hM) (hR := E.hR) (N := N)} {B δ : ℝ} {p : ℤ} {I : Type*}
    {ω : I → RWalk E.hD E.RW} {b : I → ℝ}
    {K : I → Quad T N → F →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hF : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) :
    opParam m n Yc ω K (extendParam σ fun c ↦ s c) Φ =
      opParam m n Yc ω K (extendParam σ fun c ↦ s c) Φ' := by
  funext f
  refine tsum_congr fun i ↦ ?_
  by_cases hi : walkParam (S := T) m n Yc (extendParam σ fun c ↦ s c) (ω i) = 0
  · rw [hi, zero_smul, zero_smul]
  · rw [hF.local_quad i Φ Φ' (hΦ.mono (walkParam_sub_YSigma E.le_top (ω i) hi))]

/-- **The operators with parameters read the quadruple in `Y(σ)` only** (Core
`def:parameter-operators`(ii)).  Neither quadruple is asked to be admissible. -/
theorem operators_congr (hE : E.HasWalkTerms) (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) :
    E.operators Yc σ s Φ = E.operators Yc σ s Φ' := by
  obtain ⟨_, hH⟩ := hE.lift
  obtain ⟨_, hH₀⟩ := hE.lift₀
  unfold operators paramTripleOps
  rw [opParam_congr_eqOn hH hΦ, opParam_congr_eqOn hH₀ hΦ, opParam_congr_eqOn E.famT hΦ]

/-- The cubes which the averages at the rows of `Z(σ)` read lie in `Y(σ)` (Core
`def:parameter-operators`(i), the margin of `Z(σ)`). -/
theorem tripleSetCube_subset_region (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    {y : Tor (ellT T.L T.mT)} (hy : y ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ))
    {z : Site (SequenceAverages.N0 T)} (hz : T.ef z ∈ retainedTripleSetCube y) :
    T.ef z ∈ region T m n Yc σ := by
  have h12 : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast (calc 12 * T.L ^ 2 ≤ T.L * T.L ^ 2 := Nat.mul_le_mul_right _ hL
      _ = T.L ^ 3 := (pow_succ' T.L 2).symm
      _ ≤ T.L ^ T.mM := Nat.pow_le_pow_right T.Lpos h₃)
  obtain ⟨_, ⟨q, hq, hY, w, hw, rfl⟩, hyw⟩ := hy
  exact hY (enl_mono q (by norm_num) (cube_in_enl5 E.hD hq E.hR h12 hw hyw hz))

/-- The averages at the rows of `Z(σ)` read a form on the bonds of `Y(σ)`. -/
theorem layerAverageSupport_subset_bondsOf (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    (b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ))
    {e : Site (SequenceAverages.N0 T) × Fin 4} (he : e ∈ layerAverageSupport T b.val) :
    e.1 ∈ bondsOf (YSigma (S := T) m n Yc σ) e.2 := by
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := by exact_mod_cast E.two_mul_L_le
  have hb : b.val.val.2.1 ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) :=
    retainedTripleSet_mem_enlargement b.property
      (by rw [dist_self]; exact (SequenceAverages.a0_pos T).le)
  obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 he
  exact ⟨tripleSetCube_subset_region (E := E) h₃ hL hb
      (retainedTripleSet_row_box hRM b (Xc_subset_rowBox T b.val h₁)).2,
    tripleSetCube_subset_region (E := E) h₃ hL hb
      (retainedTripleSet_row_box hRM b (Xc_subset_rowBox T b.val h₂)).2⟩

/-- **The averaging remainder at the rows of `Z(σ)`** reads the configuration in `Y(σ)`, and the
form on the support boxes of the rows (Core `def:operator-triple`, the map `𝖢`). -/
theorem remainder_congr_of_support (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    {U U' : Config N (SequenceAverages.N0 T)}
    (hU : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, U μ x = U' μ x)
    (hX : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      ∀ e ∈ layerAverageSupport T b.val, X e.2 e.1 = X' e.2 e.1) :
    retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) U X =
      retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) U' X' := by
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := by exact_mod_cast E.two_mul_L_le
  funext b
  have hcube {z : Site (SequenceAverages.N0 T)}
      (hz : T.ef z ∈ retainedTripleSetCube b.val.val.2.1) : z ∈ YSigma (S := T) m n Yc σ := by
    exact tripleSetCube_subset_region (E := E) h₃ hL (retainedTripleSet_mem_enlargement b.property
      (by rw [dist_self]; exact (SequenceAverages.a0_pos T).le)) hz
  exact remainder_row_congr (level_size_all T (by have := T.mM_le; omega)) hRM U U' b
    (fun i x hx ↦ hU i x ⟨hcube hx.1, hcube hx.2⟩) X X' (hX b)

/-- **The averaging remainder at the rows of `Z(σ)` reads the configuration and the form in `Y(σ)`**
(Core `def:operator-triple`, the map `𝖢`). -/
theorem remainder_congr (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L) {U U' : Config N (SequenceAverages.N0 T)}
    (hU : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, U μ x = U' μ x)
    (hX : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, X μ x = X' μ x) :
    retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) U X =
      retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) U' X' :=
  remainder_congr_of_support h₃ hL hU fun b e he ↦
    hX e.2 e.1 (layerAverageSupport_subset_bondsOf h₃ hL b he)

/-- **The linearising map `𝖣` reads the quadruple in `Y(σ)`, and the form on the support boxes of
the rows of `Z(σ)`** (Core `def:operator-triple`; Supplement `prop:two-run-gradients`): for two
quadruples and two forms which agree there, the equations which define `𝖣` are the same.  No
smallness is asked. -/
theorem linearise_congr_of_support (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ))
    (hX : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      ∀ e ∈ layerAverageSupport T b.val, X e.2 e.1 = X' e.2 e.1) :
    E.linearise Yc σ s Φ X = E.linearise Yc σ s Φ' X' := by
  have hC (ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ) :
      retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
          ((retainedLieProjection hG X).val - ((E.operators Yc σ s Φ).H ν).val) =
        retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ'.U
          ((retainedLieProjection hG X').val - ((E.operators Yc σ s Φ').H ν).val) := by
    refine remainder_congr_of_support hE.three_le hL
      (fun μ x hx ↦ (hΦ.2.1 μ x hx.1 hx.2).1) fun b e he ↦ ?_
    rw [operators_congr hE hΦ]
    refine congrArg (· - ((E.operators Yc σ s Φ').H ν).val e.2 e.1) ?_
    rw [retainedLieProjection_apply, retainedLieProjection_apply, hX b e he]
  have key : ∀ p q : (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) →
      Matrix (Fin N) (Fin N) ℂ) → Prop, p = q →
      (open Classical in if h : ∃ ν, p ν then h.choose else 0) =
        open Classical in if h : ∃ ν, q ν then h.choose else 0 := by
    rintro p _ rfl
    rfl
  exact key _ _ (funext fun ν ↦ by rw [hC])

/-- **The linearising map `𝖣` reads the quadruple and the form in `Y(σ)` only** (Core
`def:operator-triple`; Supplement `prop:two-run-gradients`): for two quadruples and two forms which
agree there, the equations which define `𝖣` are the same.  No smallness is asked. -/
theorem linearise_congr (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ))
    (hX : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, X μ x = X' μ x) :
    E.linearise Yc σ s Φ X = E.linearise Yc σ s Φ' X' :=
  linearise_congr_of_support hE hL hΦ fun b e he ↦
    hX e.2 e.1 (layerAverageSupport_subset_bondsOf hE.three_le hL b he)

/-- **The linearising map is analytic at a form if it is so for another quadruple at another form**,
which agree with the given ones in `Y(σ)` (Core `def:operator-triple`; Supplement
`prop:two-run-gradients`).  The given quadruple and form are free outside `Y(σ)`. -/
theorem analyticAt_linearise_congr (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ))
    (hX : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, X μ x = X' μ x)
    (h : AnalyticAt ℂ (E.linearise Yc σ s Φ') X') : AnalyticAt ℂ (E.linearise Yc σ s Φ) X := by
  have heq : E.linearise Yc σ s Φ = fun W ↦ E.linearise Yc σ s Φ' (W + (X' - X)) :=
    funext fun W ↦ linearise_congr hE hL hΦ fun μ x hx ↦ by
      rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, hX μ x hx, sub_self, add_zero]
  rw [heq]
  exact h.comp_of_eq (analyticAt_id.add analyticAt_const) (add_sub_cancel X X')

end ParameterFamilies

end CoreLean.WilsonLoop
