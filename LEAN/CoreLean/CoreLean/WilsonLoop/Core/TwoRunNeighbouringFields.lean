module

public import CoreLean.WilsonLoop.Core.TwoRunParameterFieldReal
public import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
public import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions
import CoreLean.WilsonLoop.Core.ParameterFieldDecay
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.StraightLiftStar
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The fields of the two runs in a flat gauge

In the proof of Supplement `prop:two-run-gradients` an argument `A'` of run B, with no condition on
its support, gives the fields `A^B = T^B(A')` of run B and `A^A = T^A(A'')` of run A, where
`A'' = Q₁A' + e_T(A')` is the shifted argument.  This file proves `A^A = Y(A^B)`
(`eq:two-run-linearising`) for such `A'`, and compares `A^A` with `A^B` and `A''` with `A'` at
neighbouring bonds, in a gauge which is flat for both runs.

## Main definitions

* `WilsonLoop.TwoRunStep.HasNearFields`: the values in `𝔤`, the sizes and the distance, in a gauge,
  of a form of run A at a site and of a form of run B near this site, and the size of the first
  differences of the form of run A.

## Main statements

* `WilsonLoop.ParameterFamilies.linearise_mem_lie_of_row_bounds`: the linearising map has values in
  `𝔤` at a form with values in `𝔤`, with no condition on its support.
* `WilsonLoop.TwoRunStep.IsParameter.linearise_unshift_shiftedArgument`: `𝖣^A(A'') = ν` and
  `T^A(A'') = Y(T^B(A'))`, from the bounds of the shifted argument in `Y(σ)`.
* `WilsonLoop.TwoRunStep.exists_linearise_unshift_shiftedArgument`: these identities at every `A'`
  with values in `𝔤ᶜ` and small `‖A'‖^B_{∞,(-1)}`.
* `WilsonLoop.TwoRunStep.exists_normA_shiftError_sub_firstRemainder_le`: for `A'` with
  values in `𝔤ᶜ` and small `‖A'‖^B_{1,β₀}`, the same identities and
  `‖e_T(A') - r₁(T^B(A'))‖_{1,β} ≤ C ε_n (‖A'‖^B_{1,β₀})²`.
* `WilsonLoop.TwoRunStep.exists_unshiftB_mem_lie`: `T^B(A')` has values in `𝔤` at every `A'` with
  values in `𝔤` and `‖A'‖^B_{∞,(-1)} < a₃`.
* `WilsonLoop.TwoRunStep.exists_hasNearFields`: `(A^A, A^B)` and `(A'', A')` near `Z^B(σ)`.

## Implementation notes

* The source bounds `‖r₁‖_{1,β}` and `‖e_T(A')‖_{1,β}` on the whole lattice.  The curvature of `U^B`
  is bounded in `Y` only, so for an `A'` which is not supported in `Z(σ)` these bounds are not
  available.  The difference `e_T(A') - r₁(T^B(A'))` is in the range of the lifts `H` and it reads
  `r₁` at the rows of `Z(σ)`, so it is bounded everywhere; `r₁` itself is bounded near `Z(σ)`.
* The comparisons are stated in the units of `a_n`, as those of `TwoRunFlatGauge`.

## References

Supplement `prop:two-run-gradients`, `eq:neighbouring-fields`, `lem:two-run-linearising`,
`eq:shifted-argument`, `eq:two-run-linearising`, `lem:moved-average`. Core `def:operator-triple`,
`prop:triple-fixed-points`, `lem:real-walk-families`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete LatticePaths BlockHolonomies RelativeAverage RegularAverages Blocks
open SequenceOperators (bondsOf)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The linearising map at a real form -/

/-- **The linearising map is real at a real form** (Core `prop:triple-fixed-points`, uniqueness;
`lem:real-walk-families`(ii)): for operators and averages which are real, `𝖣(X)` has values in `𝔤`
if `X` has and `‖X‖_{∞,(-1)} < a₃`, with no condition on the support of `X`.  The hypotheses on the
rows of `𝖢`, the operators and the radius are those of `analyticAt_linearise_of_row_bounds`. -/
theorem ParameterFamilies.linearise_mem_lie_of_row_bounds {T : SeqDom} {m n : ℕ} {κ : ℝ}
    {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    {ε C₂ C₃ C_Q C_K β B θ : ℝ} (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B)
    (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Form1 N (SequenceAverages.N0 T), A ∈ lieForms hG →
      (T.L : ℝ) * landauValueNorm (S := T) (fun _ ↦ 1) (-1) A ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) (hreal : E.IsRealAt Yc σ s Φ)
    (hav : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → IsRealRemainderAt T Φ.U c)
    {X : Form1 N (SequenceAverages.N0 T)} (hXl : ∀ μ x, X μ x ∈ G.lie)
    (hX : landauValueNorm (S := T) (fun _ ↦ 1) (-1) X < E.a₃) (c) :
    E.linearise Yc σ s Φ X c ∈ G.lie := by
  have ha : 0 ≤ E.a₃ := (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _).trans hX.le
  have hl (t : ℝ) (μ x) : ((t : ℂ) • X) μ x ∈ G.lieC :=
    G.lie_subset_lieC (G.smul_mem_lie (hXl μ x) t)
  have hu {t : ℝ} (ht : |t| ≤ 1) :
      landauValueNorm (S := T) (fun _ ↦ 1) (-1) ((t : ℂ) • X) < E.a₃ :=
    (landauValueNorm_ofReal_smul_le ht X).trans_lt hX
  have hproj (t : ℝ) : (retainedLieProjection (S := T) hG ((t : ℂ) • X)).val = (t : ℂ) • X :=
    congrArg Subtype.val (retainedLieProjection_self (S := T) hG ⟨_, hl t⟩)
  obtain ⟨_, -, hval⟩ :=
    exists_analyticAt_eq_linearise hε hC₂ hC₃ hB hθ hrow hop hlie ha hrad hsmall
  have h := mem_lie_of_linearising_ray (Z := ZSigma E.hD m n Yc σ) (fun c ↦ hav c.val c.property)
    ⟨hreal.lift, hreal.lift₀, hreal.green⟩ hXl
    (f := fun t : ℝ ↦ E.linearise Yc σ s Φ ((t : ℂ) • X)) (a := E.a₃) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) (fun t ht ν hν hνb hνe ↦ ?_) c
  · simpa using h
  · have h₁ := (analyticAt_linearise_of_row_bounds hε hC₂ hC₃ hB hθ hrow hop hlie hrad hsmall
      ((hproj t).symm ▸ hu (abs_le.2 ⟨by linarith [ht.1], ht.2⟩))).1.restrictScalars (𝕜 := ℝ)
    have h₂ : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ) • X) t :=
      (Complex.ofRealCLM.analyticAt t).smul analyticAt_const
    exact AnalyticAt.comp (f := fun t : ℝ ↦ (t : ℂ) • X) h₁ h₂
  · have h₁ := hval ((t : ℂ) • X) ((hproj t).symm ▸ (hu ht).le)
    rw [hproj] at h₁
    refine ⟨E.linearise_mem_lieC Yc σ s Φ _, h₁.2.1.trans ?_, h₁.2.2.1⟩
    have h₀ : 0 ≤ landauValueNorm (S := T) (fun _ ↦ 1) (-1) ((t : ℂ) • X) :=
      landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
    have h₂ := mul_le_mul_of_nonneg_left (hu ht).le
      (by positivity : 0 ≤ 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2))
    nlinarith [hu ht]
  · exact (linearise_eq_of_row_bounds hε hC₂ hC₃ hB hθ hrow hop hlie hrad hsmall (hl t)
      (hu ht).le hν hνb hνe).symm

namespace TwoRunStep

variable {ν : TwoRunNumbers}

section Scales

variable (T : TwoRunStep hG ν)

/-- `a₀/a_n ≤ ε_n`, since `γ_u ≤ 1`. -/
theorem a0_div_spacing_le_ε : a0 T.A / T.spacing ≤ T.ε := by
  have h := Real.rpow_le_rpow_of_exponent_ge (div_pos (a0_pos T.A) T.spacing_pos)
    ((div_le_one T.spacing_pos).2 T.a0_le_spacing)
    (ν.γu_le_one_sub_β.trans (sub_le_self 1 ν.β_pos.le))
  rwa [Real.rpow_one] at h

/-- `13a₀ ≤ a_n`, since `n ≥ 1` and `L ≥ 28`. -/
theorem thirteen_mul_a0_le_spacing : 13 * a0 T.A ≤ T.spacing := by
  have hL : (13 : ℝ) ≤ T.A.L := by exact_mod_cast (by have := T.setting.L_ge; omega : 13 ≤ T.A.L)
  have h₁ : sp T.A.L T.A.k 1 ≤ T.spacing := T.A.sp_mono T.one_le_n
  have h₂ : sp T.A.L T.A.k 1 = T.A.L * a0 T.A := by rw [← T.A.sp_zero, sp, sp]; ring
  nlinarith [mul_le_mul_of_nonneg_right hL (a0_pos T.A).le]

/-- **Locality for the lift and its transpose** (Supplement `lem:form-lift`(ii), (iv)).
If a fine site within `9h + 3` steps of the coarse site `y` is within `2a_n` of `p`, then
`y` is within `3a_n` of `p`. Here `L = 2h + 1`, so the first distance is at most `5a₀`. -/
theorem dist_ef_le_of_dist_fine_ef_le
    {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    {z : Site (SequenceAverages.N0 T.shift.fine)} {p : Tor (ellT T.A.L T.A.mT)}
    (hz : Blocks.dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 9 * hS T.A + 3)
    (hd : dist (T.shift.fine.ef z) p ≤ 2 * T.spacing) :
    dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤ 3 * T.spacing :=
  (dist_triangle_left _ _ _).trans ((add_le_add
    (T.shift.dist_fine_ef_le_of_dinf_up_le (j := 5) (hz.trans (by omega))) hd).trans
      (by norm_num; linarith only [T.thirteen_mul_a0_le_spacing, a0_pos T.A]))

end Scales

section Parameter

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The solution of the linearising equation of run A is unique** (Supplement
`lem:two-run-linearising`; Core `prop:triple-fixed-points`): if `η = 𝖢^A(X - H^A(s)η)`, where `X`
and `η` have values in `𝔤ᶜ` and norm `‖·‖_{∞,(-1)}` at most `a₃`, then `𝖣^A(X) = η`, with no
condition on the support of `X`. -/
theorem IsParameter.lineariseA_eq_of_eq_remainder (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hle : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X ≤ ν.a₃)
    {η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat} (hη : ∀ c, η c ∈ G.lieC)
    (hηb : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η ≤ ν.a₃)
    (hηe : η = retainedTripleSetRemainder (S := T.A) (T.zA Yc σ) T.quadA.U
      (X - ((T.opsA Yc σ s).H η).val)) :
    T.famA.linearise Yc σ s T.quadA X = η := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  obtain ⟨hb, hlie⟩ := B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA
  have hrad := B.linearising.a₃_lt
  have hsmall := B.linearising.two_mul_a₃_le
  rw [← T.numA.a₃_eq] at hle hrad hsmall hηb
  rw [← T.numA.L_eq] at hrad hsmall
  exact ParameterFamilies.linearise_eq_of_row_bounds B.ε_pos B.C₂_nonneg B.C₃_nonneg
    B.linearising.one_le_Bs ν.θ_pos.le hb
    (T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds (fun A hA hsize ↦ (hlie A hA hsize).1) hrad
    hsmall hX hle hη hηb hηe

/-- **The linearising transformations of the two runs** (Supplement `lem:two-run-linearising`,
`eq:two-run-linearising`), with no condition on the support of `A'`: under the bounds of the shifted
argument in `Y(σ)` with the constant `C`, if `C ‖A'‖_{∞,(-1)}` and `C ‖A'‖²_{∞,(-1)}` are at most
`a₃`, then `𝖣^A(A'') = ν^B - Q^A r₁(T^B(A'))` and `T^A(A'') = Y(T^B(A'))`.  The form `A''` is
controlled in `Y(σ)` only, and `𝖣^A` reads it there. -/
theorem IsParameter.linearise_unshift_shiftedArgument (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {C : ℝ}
    (h : T.HasShiftedBounds Yc σ s A' C) (hC : 0 ≤ C)
    (h₁ : C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ ν.a₃)
    (h₂ : C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ^ 2 ≤ ν.a₃) :
    T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        T.shiftedLinearise Yc σ s A' ∧
      T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
          (T.famB.unshift Yc σ s T.quadB A') := by
  have hr : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  obtain ⟨X₀, h₀, heq, hle₀⟩ := T.exists_mem_lieC_eqOn_bondsOf Yc σ h.argument_mem
    (mul_nonneg hC hr) h.norm_argument_le
  have hlin : T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
      T.shiftedLinearise Yc σ s A' := by
    rw [ParameterFamilies.linearise_congr T.termsA T.twelve_le_L
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ heq]
    refine hs.lineariseA_eq_of_eq_remainder hν h₀ (hle₀.trans h₁) h.linearise_mem
      (h.norm_linearise_le.trans h₂) (h.linearise_eq.trans ?_)
    refine ParameterFamilies.remainder_congr (E := T.famA) T.termsA.three_le T.twelve_le_L
      (fun _ _ _ ↦ rfl) fun μ x hx ↦ ?_
    rw [← shiftedArgument_sub_H_eq, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      heq μ x hx]
  exact ⟨hlin, by rw [ParameterFamilies.unshift, hlin, shiftedArgument_sub_H_eq]⟩

/-- **The box of a bond near `Z^B(σ)` lies in `Y`** (Supplement `def:two-run-step`): the two blocks
of a bond of run A which begins within `4a_n` of `Z^B(σ)`. -/
theorem IsParameter.boxR_subset_of_dist_zB (hs : T.IsParameter Yc σ s)
    {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
    {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    (hd : dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤ 4 * T.spacing)
    (μ : Fin 4) :
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
      T.shift.fine.ef ⁻¹' T.Y :=
  fun _ hz ↦ hs.boxR_union_cPlus_subset_of_dist_zB hp hd μ μ (Or.inl hz)

end Parameter

/-! ### The sizes of the fields -/

variable (hG) in
/-- **The sizes of `𝖣^B(A')` and `T^B(A')`** (Supplement `lem:two-run-linearising`): for a form `A'`
with values in `𝔤ᶜ` and `‖A'‖^B_{1,β₀} ≤ c`, with no condition on its support,
`‖𝖣^B(A')‖_{∞,(-1)} ≤ K (‖A'‖^B_{1,β₀})²` and `‖T^B(A')‖^B_{1,β₀} ≤ 2 ‖A'‖^B_{1,β₀}`. -/
theorem exists_layerNorm_lineariseB_le_and_normB_unshift_le (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ K, 0 ≤ K ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
      (∀ μ x, A' μ x ∈ G.lieC) → T.normB A' ≤ c →
        retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
            (T.famB.linearise Yc σ s T.quadB A') ≤ K * T.normB A' ^ 2 ∧
          T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨K, hK, H⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  refine ⟨min (ν.a₃ / 2) (1 / (|ν.Bs| * K + 1)), by positivity, K, hK,
    fun T Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  rw [le_div_iff₀ (by positivity)] at hle₂
  have hu := T.landauValueNorm_le_normB A'
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have h := (H T Yc σ s hs A' (by
    rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩]
    change landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < _
    linarith)).2
  rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩] at h
  have hlin := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀ hu 2) hK)
  exact ⟨hlin, hs.normB_unshift_le hlin (by linarith [T.normB_nonneg A'])⟩

variable (hG) in
/-- **The linearising transformations of the two runs** (Supplement `lem:two-run-linearising`,
`eq:two-run-linearising`): if the plaquettes of `U^B` in `Y` are below the threshold of the
averages, then for every form `A'` of run B with values in `𝔤ᶜ` and `‖A'‖^B_{∞,(-1)} ≤ c`,
`𝖣^A(A'') = ν^B - Q^A r₁(T^B(A'))` and `T^A(A'') = Y(T^B(A'))`. -/
theorem exists_linearise_unshift_shiftedArgument (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ c →
        T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
          T.shiftedLinearise Yc σ s A' ∧
        T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
          firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
            (T.famB.unshift Yc σ s T.quadB A') := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c, hc, C, hC, H⟩ := exists_hasShiftedBounds hG hGc hν
  refine ⟨min c (min 1 (ν.a₃ / (C + 1))), by positivity, fun T hT Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂, hle₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hu₀ : 0 ≤ landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' :=
    landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  rw [le_div_iff₀ (by positivity)] at hle₃
  have hCu : C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ ν.a₃ := by nlinarith
  exact hs.linearise_unshift_shiftedArgument hν (H T hT Yc σ s hs A' hA' hle₁) hC hCu
    ((mul_le_mul_of_nonneg_left (by nlinarith) hC).trans hCu)

variable (hG) in
/-- **The shifted argument without a condition on the support** (Supplement
`lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`): let the operators of
the two runs be within `D ε_n`.  For `α ≤ c` and a form `A'` of run B with values in `𝔤ᶜ` and
`‖A'‖^B_{1,β₀} ≤ c`,
`‖e_T(A') - r₁(T^B(A'))‖_{1,β} ≤ C ε_n (‖A'‖^B_{1,β₀})²`, `𝖣^A(A'') = ν^B - Q^A r₁(T^B(A'))` and
`T^A(A'') = Y(T^B(A'))`.  The source bounds `e_T(A')` itself; for a field supported in `Z(σ)` see
`exists_normA_shiftError_le_sq`.  The closeness of the operators is assumed here;
`exists_hasCloseOperators` gives it (Supplement `lem:two-run-parameter-operators`). -/
theorem exists_normA_shiftError_sub_firstRemainder_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
        T.normA (T.shiftError Yc σ s A' - T.firstRemainderB Yc σ s A') ≤
          C * T.ε * T.normB A' ^ 2 ∧
        T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
          T.shiftedLinearise Yc σ s A' ∧
        T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
          firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
            (T.famB.unshift Yc σ s T.quadB A') := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_firstRemainder_le_of_dist hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_Qseq_quadA_row hG ν hGc
  obtain ⟨c₃, hc₃, C₃, -, H₃⟩ := exists_hasShiftedBounds hG hGc hν
  obtain ⟨c₄, hc₄, K, hK, H₄⟩ := exists_layerNorm_lineariseB_le_and_normB_unshift_le hG hν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min (c₁ / 2) c₂) (min (min c₃ c₄) (min c₅ (averageThreshold G hGc ν.L))),
    by positivity, D * K + |ν.Bs| * (C₂ * (4 * C₁)), by positivity,
    fun T hT Yc σ s hs hclose A' hA' hle ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, -, -, hTθ⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, -⟩, ⟨hle₃, hle₄⟩, hle₅, -⟩ : (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  have hP : T.HasSmallPlaquettes hGc := T.hasSmallPlaquettes_of_α_le hTθ
  have hr := T.normB_nonneg A'
  have hu := T.landauValueNorm_le_normB A'
  have hb := H₃ T hP Yc σ s hs A' hA' (hu.trans hle₃)
  obtain ⟨hlin, hB⟩ := H₄ T Yc σ s hs A' hA' hle₄
  refine ⟨?_, H₅ T hP Yc σ s hs A' hA' (hu.trans hle₅)⟩
  -- the remainder at the rows of `Z(σ)`
  have hq : 0 ≤ a0 T.A / T.spacing := (div_pos (a0_pos T.A) T.spacing_pos).le
  have hQ : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U (T.firstRemainderB Yc σ s A'))) ≤
        C₂ * (4 * C₁) * T.ε * T.normB A' ^ 2 := by
    have hε := T.ε_pos.le
    refine ParameterFamilies.layerNorm_rowsOf_le _ (by positivity) fun b hb ↦ ?_
    rw [show b.ac = T.spacing from congrArg (sp T.A.L T.A.k) (T.isFullA.scale_eq b)]
    refine ((H₂ T hT₂ Yc σ s hs _ b hb).1
      (C₁ * (a0 T.A / T.spacing) * T.normB (T.famB.unshift Yc σ s T.quadB A') ^ 2)
      (by positivity) fun μ x hx ↦ (H₁ T (by linarith) Yc σ s hs _ (by linarith) x
        ⟨_, T.zA_subset_zB hs hb, hx.trans (by linarith [T.spacing_pos])⟩ μ 0).1).trans ?_
    calc _ ≤ C₂ * (C₁ * T.ε * (2 * T.normB A') ^ 2) := by
          have := T.a0_div_spacing_le_ε
          have := T.normB_nonneg (T.famB.unshift Yc σ s T.quadB A')
          gcongr
      _ = _ := by ring
  have hQ₀ := retainedTripleSetLayerNorm_nonneg (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one)
    (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U (T.firstRemainderB Yc σ s A')))
  refine (hclose.normA_shiftError_sub_firstRemainderB_le hs A'
    ((T.rowsOf_firstRemainderB_mem_lieC_iff Yc σ s A' hs).2 hb.linearise_mem)).trans ?_
  calc _ ≤ D * T.ε * (K * T.normB A' ^ 2) +
        |ν.Bs| * (C₂ * (4 * C₁) * T.ε * T.normB A' ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hlin (mul_nonneg hD T.ε_pos.le))
          (mul_le_mul (le_abs_self _) hQ hQ₀ (abs_nonneg _))
    _ = _ := by ring

/-! ### The values in `𝔤` -/

variable (hG ν) in
/-- **The moved field and its two parts near `Z^B(σ)`** (Supplement `lem:moved-average`,
`eq:moved-average-field`): for `α ≤ c` and a form `X` of run B with `‖X‖_{∞,(-1)} ≤ c`, at the bonds
of run A which begin within `4a_n` of `Z^B(σ)`, `a_n‖Y(X)‖ ≤ C ‖X‖_{∞,(-1)}`, and if `X` has values
in `𝔤`, so have `Y(X)` and `r₁(X)`. -/
theorem exists_firstMovedField_mem_lie_of_dist (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ c →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing) → ∀ μ,
        T.spacing * ‖firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X μ x‖ ≤
          C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ∧
        ((∀ ρ z, X ρ z ∈ G.lie) →
          firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (a0 T.shift.fine) X μ x ∈ G.lie ∧
            firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (a0 T.shift.fine) X μ x ∈ G.lie) := by
  obtain ⟨c₁, hc₁, C₁, -, H₁⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_firstMovedField_mem_lieC_and_norm_le hG ν hGc
  obtain ⟨c₃, hc₃, H₃⟩ := QLie.exists_rayLie_of_plaqBoundHS G hGc ((ν.L - 1) / 2)
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min c₁ c₂) (min c₃ (averageThreshold G hGc ν.L)), by positivity, C₂, hC₂,
    fun T hT Yc σ s hs X hX x ⟨p, hp, hd⟩ μ ↦ ?_⟩
  obtain ⟨-, hT₃, hTθ⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨hX₁, hX₂⟩, -⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hX
  have hP : T.HasSmallPlaquettes hGc := T.hasSmallPlaquettes_of_α_le hTθ
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H₃
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hbox := hs.boxR_subset_of_dist_zB hp hd μ
  refine ⟨(H₂ T hP X hX₂ μ y hbox).2, fun hXl ↦ ?_⟩
  have hY := ((H₁ T hP X hX₁ μ y hbox).real hXl).1
  refine ⟨hY, ?_⟩
  have hω : T.α * (a0 T.shift.fine / T.spacing) ^ 2 ≤ c₃ :=
    (mul_le_of_le_one_right T.α_nonneg (pow_le_one₀
      (div_pos (a0_pos _) T.spacing_pos).le
      ((div_le_one T.spacing_pos).2 T.a0_fine_le_spacing))).trans hT₃
  have h12 := T.twelve_le_L
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have hQ : firstQ (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U X μ
      (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ G.lie := by
    refine (congrArg (· ∈ G.lie) ((T.shift.firstQ_apply_cast T.quadB.U X μ y).trans
      (Qstep_apply (V := T.quadB.U) (B := X) (κ := μ) (y := y)))).mpr ?_
    exact QLie.Qlin_mem_lie hG hGc (H₃ T.gauge
      (four_mul_add_four_le_nn (by omega) T.A.one_le_mT (Nat.succ_pos _)) _ μ
      (T.curvature.mono hbox hω)) hXl
  have hE := congrFun (congrFun (firstMovedField_eq (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    T.quadB.U (a0 T.shift.fine) X (Complex.ofReal_ne_zero.2 (a0_pos _).ne')) μ)
    (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))
  exact (congrArg (· ∈ G.lie) (sub_eq_of_eq_add' hE).symm).mpr (hG.sub_mem hY hQ)

variable (hG ν) in
/-- **The map `𝖣^B` of run B is real** (Supplement `prop:two-run-gradients`,
`lem:two-run-linearising`; Core `prop:triple-fixed-points`): for `α ≤ c`, at real parameters,
`𝖣^B(A')` has values in `𝔤` for a form `A'` with values in `𝔤` and `‖A'‖_{∞,(-1)} < a₃`.  The form
is free outside `Z(σ)`. -/
theorem exists_lineariseB_mem_lie (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃ →
        ∀ b, T.famB.linearise Yc σ s T.quadB A' b ∈ G.lie := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_isRealRemainderAt_quadB hG ν
  obtain ⟨B⟩ := hν.exists_rowBounds
  refine ⟨c₁, hc₁, fun T hT Yc σ s hs him A' hA' hle ↦ ?_⟩
  obtain ⟨hb, hlie⟩ := B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB
  have hrad := B.linearising.a₃_lt
  have hsmall := B.linearising.two_mul_a₃_le
  rw [← T.numB.a₃_eq] at hle hrad hsmall
  rw [← T.numB.L_eq] at hrad hsmall
  exact ParameterFamilies.linearise_mem_lie_of_row_bounds B.ε_pos B.C₂_nonneg B.C₃_nonneg
    B.linearising.one_le_Bs ν.θ_pos.le hb (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds
    (fun A hA hsize ↦ (hlie A hA hsize).1) hrad hsmall (T.opsRealB Yc σ s hs him)
    (H₁ T hT Yc σ s hs) hA' hle

variable (hG ν) in
/-- **The field `T^B(A')` of run B is real** (Supplement `prop:two-run-gradients`,
`lem:two-run-linearising`): for `α ≤ c`, at real parameters, for a form `A'` with values in `𝔤` and
`‖A'‖_{∞,(-1)} < a₃`.  The form is free outside `Z(σ)`. -/
theorem exists_unshiftB_mem_lie (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃ →
        ∀ μ x, T.famB.unshift Yc σ s T.quadB A' μ x ∈ G.lie := by
  obtain ⟨c, hc, H⟩ := exists_lineariseB_mem_lie hG ν hν
  exact ⟨c, hc, fun T hT Yc σ s hs him A' hA' hle μ x ↦ hG.sub_mem (hA' μ x)
    ((T.opsRealB Yc σ s hs him).lift _ (H T hT Yc σ s hs him A' hA' hle) μ x)⟩

variable (hG) in
/-- **The linearising data of the two runs are real** (Supplement `lem:two-run-linearising`,
`def:two-run-step`; Core `lem:real-walk-families`(ii)): for `α ≤ c`, real parameters and a form `A'`
with values in `𝔤` and `‖A'‖^B_{1,β₀} ≤ c`, `T^B(A')` and `ν = ν^B - Q^A r₁(T^B(A'))` have values
in `𝔤`. -/
theorem exists_unshiftB_mem_lie_and_shiftedLinearise_mem_lie (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ q ∈ σ, (s q).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
        (∀ μ x, T.famB.unshift Yc σ s T.quadB A' μ x ∈ G.lie) ∧
          ∀ b, T.shiftedLinearise Yc σ s A' b ∈ G.lie := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c₁, hc₁, H₁⟩ := exists_lineariseB_mem_lie hG ν hν
  obtain ⟨c₂, hc₂, C₂, -, H₂⟩ := exists_Qseq_quadA_row hG ν hGc
  obtain ⟨c₃, hc₃, C₃, -, H₃⟩ := exists_firstMovedField_mem_lie_of_dist hG ν hGc
  obtain ⟨c₄, hc₄, K, -, H₄⟩ := exists_layerNorm_lineariseB_le_and_normB_unshift_le hG hν
  refine ⟨min (min c₁ c₂) (min (c₃ / 2) (min c₄ (ν.a₃ / 2))), by positivity,
    fun T hT Yc σ s hs him A' hA' hle ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, hT₃, -⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨-, hle₃, hle₄, hle₅⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hlinB := H₁ T hT₁ Yc σ s hs him A' hA'
    (by linarith [T.landauValueNorm_le_normB A'])
  have hun (μ x) : T.famB.unshift Yc σ s T.quadB A' μ x ∈ G.lie :=
    hG.sub_mem (hA' μ x) ((T.opsRealB Yc σ s hs him).lift _ hlinB μ x)
  refine ⟨hun, fun b ↦ ?_⟩
  have hB := (H₄ T Yc σ s hs A' (fun μ x ↦ G.lie_subset_lieC (hA' μ x)) hle₄).2
  rw [shiftedLinearise, Pi.sub_apply, T.rowsA_apply Yc σ s hs]
  refine hG.sub_mem (hlinB _) ((H₂ T hT₂ Yc σ s hs _ b.val b.property).2 fun μ x hx ↦ ?_)
  exact ((H₃ T (by linarith) Yc σ s hs _ ((T.landauValueNorm_le_normB _).trans (by linarith)) x
    ⟨_, T.zA_subset_zB hs b.property, hx.trans (by linarith [T.spacing_pos])⟩ μ).2 hun).2

/-! ### The fields in a flat gauge -/

/-- **Two fields at neighbouring bonds of the two runs** (Supplement `prop:two-run-gradients`,
proof, after `eq:neighbouring-fields`): the form `XA` of run A at the site `x` and the form `XB` of
run B within `10a₀` of `x` have values in `𝔤` and size at most `M/a_n`, the covariant differences
of `XA` at `x` are at most `M/a_n²`, and in the gauge `u` the values of the two forms at parallel
bonds are within `d/a_n` of each other. -/
structure HasNearFields (T : TwoRunStep hG ν) (u : Site (SequenceAverages.N0 T.shift.fine) → GLN)
    (XA : Form1 N (SequenceAverages.N0 T.A)) (XB : Form1 N (SequenceAverages.N0 T.shift.fine))
    (x : Site (SequenceAverages.N0 T.A)) (M d : ℝ) : Prop where
  /-- The form of run A has values in `𝔤` at `x`. -/
  memA : ∀ κ, XA κ x ∈ G.lie
  /-- The form of run B has values in `𝔤` near `x`. -/
  memB : ∀ κ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A → XB κ z ∈ G.lie
  /-- `a_n ‖XA(x)‖ ≤ M`. -/
  norm_formA_le : ∀ κ, T.spacing * ‖XA κ x‖ ≤ M
  /-- `a_n² ‖(∇_Ũ XA)(x)‖ ≤ M`. -/
  norm_gradA_le : ∀ κ l, T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U l (XA κ) x‖ ≤ M
  /-- `a_n ‖XB(z)‖ ≤ M` near `x`. -/
  norm_formB_le : ∀ κ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A →
    T.spacing * ‖XB κ z‖ ≤ M
  /-- `a_n ‖XA(x) - XB(z)‖ ≤ d` in the gauge `u`, near `x`. -/
  dist_le : ∀ κ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A →
    T.spacing * ‖AdF1 (u ∘ T.fineBase) XA κ x - AdF1 u XB κ z‖ ≤ d

variable (hG ν) in
/-- **The neighbouring fields with an error** (Supplement `eq:neighbouring-fields`): in a flat gauge
on the ball of radius `3a_n` about `x₀`, with the constant `δ ≤ c`, the values of `Q₁X + R` at the
bonds which begin at a site `x` within `2a_n` of `x₀` are within
`(C ‖X‖^B_{1,β₀} a₀/a_n + e)/a_n` of those of `X` at the parallel bonds of run B within `10a₀` of
`x`, if `a_n‖R‖ ≤ e` at `x`. -/
theorem exists_fieldMap_add_sub_le_of_isFlatGauge :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A))
      {δ : ℝ} {u : Site (SequenceAverages.N0 T.shift.fine) → GLN},
      T.IsFlatGauge x₀ (3 * T.spacing) δ u → δ ≤ c →
      ∀ (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (R : Form1 N (SequenceAverages.N0 T.A))
        {e : ℝ} (x : Site (SequenceAverages.N0 T.A)),
        dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing → (∀ κ, T.spacing * ‖R κ x‖ ≤ e) →
        ∀ κ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 10 * a0 T.A →
          T.spacing * ‖AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X + R) κ x -
            AdF1 u X κ z‖ ≤ C * T.normB X * (a0 T.A / T.spacing) + e := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_fieldMap_sub_le_of_isFlatGauge hG ν
  refine ⟨c, hc, C, hC, fun T x₀ δ u hu hδ X R e x hx hR κ z hz ↦ ?_⟩
  have h := H T x₀ hu hδ X x (by linarith [T.thirteen_mul_a0_le_spacing])
    (fun κ κ' z _ ↦ T.sample_le_normB X κ κ' z z) κ z hz
  have hadd : AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X + R) κ x =
      AdF1 (u ∘ T.fineBase) (T.shift.fieldMap T.quadB.U X) κ x +
        Ad (u (T.fineBase x)) (R κ x) := by
    simp only [AdF1, Pi.add_apply, Ad_add, Function.comp_apply]
  rw [hadd, add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) T.spacing_pos.le).trans ?_
  rw [mul_add, G.opNorm_Ad (hu.mem _)]
  exact add_le_add h (hR κ)

omit [NeZero N] in
private theorem norm_Dfw_add_le {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (l : Fin 4)
    (f g : Form0 N n) (x : Site n) : ‖Dfw a U l (f + g) x‖ ≤ ‖Dfw a U l f x‖ + ‖Dfw a U l g x‖ :=
  (congrArg norm (Dfw_add'' a U l f g x)).trans_le (norm_add_le _ _)

variable (hG ν) in
/-- **The first differences of the averaged field with an error** (Supplement
`eq:neighbouring-fields`, the second term): in a flat gauge on the ball of radius `3a_n` about `x₀`,
with the constant `δ ≤ c`, at a site `x` within `2a_n` of `x₀`,
`a_n² ‖∇_Ũ(Q₁X + R)‖ ≤ C ‖X‖^B_{1,β₀} + e` if `a_n² ‖∇_Ũ R‖ ≤ e`. -/
theorem exists_norm_Dfw_fieldMap_add_le_of_isFlatGauge :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (x₀ : Site (SequenceAverages.N0 T.A))
      {δ : ℝ} {u : Site (SequenceAverages.N0 T.shift.fine) → GLN},
      T.IsFlatGauge x₀ (3 * T.spacing) δ u → δ ≤ c →
      ∀ (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (R : Form1 N (SequenceAverages.N0 T.A))
        {e : ℝ} (x : Site (SequenceAverages.N0 T.A)),
        dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing →
        ∀ κ l, T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U l (R κ) x‖ ≤ e →
          T.spacing ^ 2 *
              ‖Dfw (aC T.A) T.quadA.U l ((T.shift.fieldMap T.quadB.U X + R) κ) x‖ ≤
            C * T.normB X + e := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_Dfw_fieldMap_le_of_isFlatGauge hG ν
  refine ⟨c, hc, C, hC, fun T x₀ δ u hu hδ X R e x hx κ l hR ↦ ?_⟩
  have h := H T x₀ hu hδ X x (by linarith [T.thirteen_mul_a0_le_spacing])
    (fun κ κ' z _ ↦ T.sample_le_normB X κ κ' z z) κ l
  have ht := T.spacing_pos
  have hQ : T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U l (T.shift.fieldMap T.quadB.U X κ) x‖ ≤
      C * T.normB X := by
    refine le_of_mul_le_mul_right ?_ (div_pos (a0_pos T.A) ht)
    refine le_trans (le_of_eq ?_) h
    field_simp
  refine (mul_le_mul_of_nonneg_left (norm_Dfw_add_le _ _ l _ _ x) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add hQ hR

variable (hG) in
/-- **The fields of the two runs near `Z^B(σ)`** (Supplement `prop:two-run-gradients`, proof, the
display after `eq:neighbouring-fields`): let the operators of the two runs be within `D ε_n`, let
the parameters be real, and let `A'` have values in `𝔤` and `r = ‖A'‖^B_{1,β₀} ≤ c`.  In a flat
gauge about a site within `a_n` of `Z^B(σ)`, at the sites of run A within `2a_n` of it, the fields
`A^A = T^A(A'')` and `A^B = T^B(A')` are at most `C r/a_n` and within `C (r/a_n)(a₀/a_n)` of each
other, and the arguments `A''` and `A'` are at most `C r/a_n` and within
`C (r/a_n)(a₀/a_n + ε_n r)`.  The covariant differences of `A^A` and of `A''` there are at most
`C r/a_n²`. The source bounds `‖A^A‖_{∞,*} + ‖A''‖_{∞,*} ≤ C r` at the bonds `c` with
`S_c ⊂ Y(σ)`, where `S_c` consists of the sites within `ℓ^∞`-distance `13a₀` of `c`. Here the size
bounds hold near `Z^B(σ)`. Nothing is assumed on the support of `A'`. The theorem assumes
`ν.IsLinearising hG` and the closeness of the operators (see `exists_hasCloseOperators`). -/
theorem exists_hasNearFields (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) {D : ℝ}
    (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ q ∈ σ, (s q).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∀ {δ : ℝ} {u : Site (SequenceAverages.N0 T.shift.fine) → GLN},
        T.IsFlatGauge x₀ (3 * T.spacing) δ u → δ ≤ c →
      ∀ x, dist (T.A.ef x) (T.A.ef x₀) ≤ 2 * T.spacing →
        T.HasNearFields u
          (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))
          (T.famB.unshift Yc σ s T.quadB A') x (C * T.normB A')
          (C * T.normB A' * (a0 T.A / T.spacing)) ∧
        T.HasNearFields u (T.shiftedArgument Yc σ s A') A' x (C * T.normB A')
          (C * T.normB A' * (a0 T.A / T.spacing + T.ε * T.normB A')) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_firstRemainder_le_of_dist hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_normA_shiftError_sub_firstRemainder_le hG hGc hν hD
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_firstMovedField_mem_lie_of_dist hG ν hGc
  obtain ⟨c₄, hc₄, K, -, H₄⟩ := exists_layerNorm_lineariseB_le_and_normB_unshift_le hG hν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_unshiftB_mem_lie_and_shiftedLinearise_mem_lie hG hGc hν
  obtain ⟨c₆, hc₆, C₆, hC₆, H₆⟩ := exists_fieldMap_add_sub_le_of_isFlatGauge hG ν
  obtain ⟨c₇, hc₇, C₇, hC₇, H₇⟩ := exists_hasShiftedBounds hG hGc hν
  obtain ⟨c₈, hc₈, C₈, hC₈, H₈⟩ := exists_norm_Dfw_fieldMap_add_le_of_isFlatGauge hG ν
  have hθ := averageThreshold_pos G hGc ν.L
  obtain ⟨M, hM₀, hM₁, hM₂, hM₃, hM₄, hM₅⟩ : ∃ M : ℝ, 0 ≤ M ∧ 2 ≤ M ∧
      2 * C₃ + |ν.Bs| * C₇ ≤ M ∧ 2 * C₆ + 4 * C₁ ≤ M ∧ C₂ ≤ M ∧ 2 * C₈ + 4 * C₁ + C₂ ≤ M := by
    have := mul_nonneg (abs_nonneg ν.Bs) hC₇
    exact ⟨2 + 2 * C₃ + |ν.Bs| * C₇ + 2 * C₆ + 4 * C₁ + C₂ + 2 * C₈, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hBC := mul_nonneg (abs_nonneg ν.Bs) hC₇
  refine ⟨min (min (min (c₁ / 2) c₂) (min (c₃ / 2) c₄)) (min (min c₅ c₆)
    (min (min c₇ 1) (min (averageThreshold G hGc ν.L) c₈))), by positivity, M, hM₀, ?_⟩
  intro T hT Yc σ s hs him hclose A' hA' hle x₀ ⟨p, hp, hd⟩ δ u hu hδ x hx
  obtain ⟨⟨⟨hT₁, hT₂⟩, hT₃, -⟩, ⟨hT₅, -⟩, -, hTθ, -⟩ :
    ((_ ∧ _) ∧ _ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩, ⟨hle₅, -⟩, ⟨hle₇, hle₈⟩, -⟩ :
    ((_ ∧ _) ∧ _ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  obtain ⟨-, ⟨-, hδ₆⟩, -, -, hδ₈⟩ :
    ((_ ∧ _) ∧ _ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hδ
  have ht := T.spacing_pos
  have hq₀ : 0 ≤ a0 T.A / T.spacing := (div_pos (a0_pos T.A) ht).le
  have hε := T.ε_pos.le
  have hA'c (μ x) : A' μ x ∈ G.lieC := G.lie_subset_lieC (hA' μ x)
  have hpx : dist (T.A.ef x) p ≤ 4 * T.spacing := by
    linarith [dist_triangle (T.A.ef x) (T.A.ef x₀) p]
  obtain ⟨hdiff, -, hun⟩ := H₂ T hT₂ Yc σ s hs hclose A' hA'c hle₂
  have hB := (H₄ T Yc σ s hs A' hA'c hle₄).2
  obtain ⟨hBl, hνl⟩ := H₅ T hT₅ Yc σ s hs him A' hA' hle₅
  set r := T.normB A' with hr_def
  set AB := T.famB.unshift Yc σ s T.quadB A' with hAB
  have hr : 0 ≤ r := T.normB_nonneg A'
  have hAB₀ : 0 ≤ T.normB AB := T.normB_nonneg AB
  have huB := T.landauValueNorm_le_normB AB
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hMr {a : ℝ} (ha : a ≤ M) : a * r ≤ M * r := mul_le_mul_of_nonneg_right ha hr
  -- the moved field and the remainder at `x`
  have hY (κ) := H₃ T (by linarith) Yc σ s hs AB (by linarith) x ⟨p, hp, hpx⟩ κ
  have hYn (κ) := (hY κ).1.trans (mul_le_mul_of_nonneg_left (huB.trans hB) hC₃)
  have hr₁ (κ) : T.spacing * ‖T.firstRemainderB Yc σ s A' κ x‖ ≤
      4 * C₁ * r * (a0 T.A / T.spacing) := by
    refine (H₁ T (by linarith) Yc σ s hs AB (by linarith) x ⟨p, hp, hpx⟩ κ 0).1.trans ?_
    calc _ ≤ C₁ * (a0 T.A / T.spacing) * (2 * r) ^ 2 := by gcongr
      _ = 4 * C₁ * r ^ 2 * (a0 T.A / T.spacing) := by ring
      _ ≤ _ := by gcongr
  have hgr₁ (κ l) : T.spacing ^ 2 *
      ‖Dfw (aC T.A) T.quadA.U l (T.firstRemainderB Yc σ s A' κ) x‖ ≤ 4 * C₁ * r := by
    have hq₁ : a0 T.A / T.spacing ≤ 1 := (div_le_one ht).2 T.a0_le_spacing
    refine (H₁ T (by linarith) Yc σ s hs AB (by linarith) x ⟨p, hp, hpx⟩ κ l).2.trans ?_
    calc _ ≤ C₁ * 1 * (2 * r) ^ 2 := by gcongr
      _ = 4 * C₁ * r ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hvalB (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (κ z) :
      T.spacing * ‖X κ z‖ ≤ T.normB X :=
    (le_add_of_nonneg_right (by positivity)).trans (T.sample_le_normB X κ 0 z z)
  have hvalA (X : Form1 N (SequenceAverages.N0 T.A)) (κ) : T.spacing * ‖X κ x‖ ≤ T.normA X :=
    (le_add_of_nonneg_right (by positivity)).trans (T.sample_le_normA X κ 0 x x)
  have hgradA (X : Form1 N (SequenceAverages.N0 T.A)) (κ l) :
      T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U l (X κ) x‖ ≤ T.normA X :=
    (le_add_of_nonneg_left (by positivity)).trans (T.sample_le_normA X κ l x x)
  -- the shift error is the remainder and a small form
  have herr : T.shiftError Yc σ s A' = T.firstRemainderB Yc σ s A' +
      (T.shiftError Yc σ s A' - T.firstRemainderB Yc σ s A') := (add_sub_cancel _ _).symm
  constructor
  · rw [hun]
    refine ⟨fun κ ↦ ((hY κ).2 hBl).1, fun κ z _ ↦ hBl κ z, fun κ ↦ (hYn κ).trans ?_,
      fun κ l ↦ ?_, fun κ z _ ↦ (hvalB AB κ z).trans (hB.trans ?_), fun κ z hz ↦ ?_⟩
    · linarith [hMr (by linarith : 2 * C₃ ≤ M)]
    · rw [T.firstMovedField_unshift_eq]
      refine (H₈ T x₀ hu hδ₈ AB _ x hx κ l (hgr₁ κ l)).trans ?_
      calc _ ≤ C₈ * (2 * r) + 4 * C₁ * r := by gcongr
        _ = (2 * C₈ + 4 * C₁) * r := by ring
        _ ≤ _ := hMr (by linarith)
    · exact hMr hM₁
    · rw [T.firstMovedField_unshift_eq]
      refine (H₆ T x₀ hu hδ₆ AB _ x hx hr₁ κ z hz).trans ?_
      calc _ ≤ C₆ * (2 * r) * (a0 T.A / T.spacing) + 4 * C₁ * r * (a0 T.A / T.spacing) := by gcongr
        _ = (2 * C₆ + 4 * C₁) * r * (a0 T.A / T.spacing) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hMr hM₃) hq₀
  · have hb := H₇ T (T.hasSmallPlaquettes_of_α_le hTθ) Yc σ s hs A' hA'c
      ((T.landauValueNorm_le_normB A').trans hle₇)
    refine ⟨fun κ ↦ ?_, fun κ z _ ↦ hA' κ z, fun κ ↦ ?_, fun κ l ↦ ?_,
      fun κ z _ ↦ (hvalB A' κ z).trans ?_, fun κ z hz ↦ ?_⟩
    · rw [shiftedArgument_eq_add_H]
      exact hG.add_mem _ ((hY κ).2 hBl).1 _ ((T.opsRealA Yc σ s hs him).lift _ hνl κ x)
    · have hT1 := ((T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.lift _
        (retainedLinearisingWeight_one _ ν.θ_pos.le) _ hb.linearise_mem).1
      have hH : T.spacing * ‖((T.opsA Yc σ s).H (T.shiftedLinearise Yc σ s A')).val κ x‖ ≤
          |ν.Bs| * (C₇ * r) := by
        refine (hvalA _ κ).trans (hT1.trans (mul_le_mul (le_abs_self _)
          (hb.norm_linearise_le.trans (mul_le_mul_of_nonneg_left ?_ hC₇))
          (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _) (abs_nonneg _)))
        exact (pow_le_pow_left₀ (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _)
          (T.landauValueNorm_le_normB A') 2).trans hr2
      rw [shiftedArgument_eq_add_H]
      calc _ ≤ C₃ * (2 * r) + |ν.Bs| * (C₇ * r) := by
            refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans ?_
            rw [mul_add]
            exact add_le_add (hYn κ) hH
        _ = (2 * C₃ + |ν.Bs| * C₇) * r := by ring
        _ ≤ _ := hMr hM₂
    · have hR : T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U l (T.shiftError Yc σ s A' κ) x‖ ≤
          4 * C₁ * r + C₂ * r := by
        rw [herr]
        refine (mul_le_mul_of_nonneg_left (norm_Dfw_add_le _ _ l _ _ x) (by positivity)).trans ?_
        rw [mul_add]
        refine add_le_add (hgr₁ κ l) (((hgradA _ κ l).trans hdiff).trans ?_)
        calc _ ≤ C₂ * 1 * r := by gcongr; exact T.ε_le_one
          _ = _ := by ring
      refine (H₈ T x₀ hu hδ₈ A' _ x hx κ l hR).trans ?_
      calc _ = (C₈ + 4 * C₁ + C₂) * r := by ring
        _ ≤ _ := hMr (by linarith)
    · linarith [hMr hM₁]
    · have hR (κ) : T.spacing * ‖T.shiftError Yc σ s A' κ x‖ ≤
          4 * C₁ * r * (a0 T.A / T.spacing) + C₂ * T.ε * r ^ 2 := by
        rw [herr, Pi.add_apply, Pi.add_apply]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans ?_
        rw [mul_add]
        exact add_le_add (hr₁ κ) ((hvalA _ κ).trans hdiff)
      refine (H₆ T x₀ hu hδ₆ A' _ x hx hR κ z hz).trans ?_
      calc _ = (C₆ + 4 * C₁) * r * (a0 T.A / T.spacing) + C₂ * r * (T.ε * r) := by ring
        _ ≤ M * r * (a0 T.A / T.spacing) + M * r * (T.ε * r) :=
          add_le_add (mul_le_mul_of_nonneg_right (hMr (by linarith)) hq₀)
            (mul_le_mul_of_nonneg_right (hMr hM₄) (mul_nonneg hε hr))
        _ = _ := by ring

end TwoRunStep

end CoreLean.WilsonLoop
