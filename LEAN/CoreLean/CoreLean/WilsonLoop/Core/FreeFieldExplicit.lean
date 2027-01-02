module

public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds
public import CoreLean.WilsonLoop.Core.ExplicitOpen
public import CoreLean.WilsonLoop.Core.FreeFieldPairs

/-!
# The explicit conditions of a pair with a free field over a pair of the kind (i)

Supplement `lem:free-field-pairs`: a pair `(e^{ia𝐀}𝐔₀, 𝐉'')` with a free field (Core
`def:evaluation-pairs`(iv)) over a pair `(𝐔₀, 𝐉₀)` with the explicit conditions with the radii `θρ̄`
on an interior domain satisfies the explicit conditions with the radii `ρ̄⁺`. On an interior domain
only the unit `a_j` of the scale of the pair occurs, and the field increases the numbers of the
plaquettes by at most `10ρ̄₂` and those of the form by at most `2ρ̄₂`, `ρ̄₂ = c r̄₀`, which the
margin `ϰ` of `ρ̄⁺` over `θρ̄` holds.

`freeField_explicitConditions` takes the bounds from a representative of `𝔘^c_j(X; α₀, α₁)`, which
the lemma gives at the pair itself; here they come from the pair `(𝐔₀, 𝐉₀)`, so that they hold at
all pairs of a join.

## Main statements

* `ExplicitConditions.congr_form`, `IsBaseForm.congr_form`: the conditions read the forms on the
  bonds of the domain.
* `ExplicitConditions.move_of_small`: the explicit conditions of a pair moved by a small field.
* `StepRadii.IsValid.thirteen_mul_le_layerMargin`: the margin of valid radii.
* `IsFreeField.exists_explicitConditions`: the explicit conditions with the radii `ρ̄⁺`.

## Implementation notes

`moveExcess_of_small` bounds the same changes, with the Hölder number of the field as a hypothesis,
which a free field does not have, and on sets which contain no box of cubes.

## References

* Supplement `lem:free-field-pairs`.
* Core `def:evaluation-pairs`, `eq:step-condition`, `eq:layer-factor-plus`,
  `prop:space-stability`(i), `lem:product`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete RetainedGauge LatticePaths MovedPlaquette SpaceStability WalkFamilies

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The explicit conditions read the forms on the bonds of the domain -/

section Congr

variable {βd CJ : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
  {d ρ₀ ρ₁ t : ℕ → ℝ} {Ub W U : Config N (SequenceAverages.N0 S)}
  {J A B B' p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ : Form0 N (SequenceAverages.N0 S)}

/-- The explicit conditions read the form `A'` on the bonds of the domain only. -/
theorem ExplicitConditions.congr_form [NeZero N]
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U B K ψ p)
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, B' μ x = B μ x) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U B' K ψ p :=
  { h with
    rep := fun μ x hx ↦ by rw [hB μ x hx]; exact h.rep μ x hx
    form_mem := fun μ x hx ↦ by rw [hB μ x hx]; exact h.form_mem μ x hx
    form_sup := fun i x hi μ hx ↦ by rw [hB μ x hx]; exact h.form_sup i x hi μ hx
    form_grad := fun i x hi μ ν hx ↦ by
      rw [gradU_congr_of_bondsOf hB U hx]; exact h.form_grad i x hi μ ν hx }

/-- The conditions of the form of a base read it on the bonds of the domain only. -/
theorem IsBaseForm.congr_form [NeZero N] {β : ℝ} (h : IsBaseForm G β Ω j X t W U B)
    (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, B' μ x = B μ x) :
    IsBaseForm G β Ω j X t W U B' where
  rep μ x hx := (h.rep μ x hx).trans (by simp only [expMul, hB μ x hx])
  form_mem μ x hx := by rw [hB μ x hx]; exact h.form_mem μ x hx
  form_sup i x hi μ hx := by rw [hB μ x hx]; exact h.form_sup i x hi μ hx
  form_grad i x hi μ ν hx := by
    rw [gradU_congr_of_bondsOf hB U hx]; exact h.form_grad i x hi μ ν hx
  form_holder i x hi μ ν x' γ hP hne hd hγ := by
    rw [gradU_congr_of_bondsOf hB U (hP x' le_rfl μ ν),
      gradU_congr_of_bondsOf hB U (hP x (by rw [Transports.d1_self]; exact Nat.zero_le _) μ ν)]
    exact h.form_holder i x hi μ ν x' γ hP hne hd hγ

end Congr

/-! ### A free field over a pair of an interior domain -/

/-- **On an interior domain all sites of the domain lie in the layer of the scale of the pair**
(`PairData.IsInterior.inLayer_eq`). -/
theorem PairData.IsInterior.inLayer_iff {P : PairData S N} (hint : P.IsInterior)
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ fineSet S P.X) {m : ℕ} : InLayer S P.Ω P.j m x ↔ m = P.j := by
  refine ⟨fun h ↦ hint.inLayer_eq hanti h hx, ?_⟩
  rintro rfl
  have := Lattices.sp_pos (k := S.k) S.Lpos P.j
  exact ⟨le_rfl, hint _ hx _ (by rw [dist_self]; positivity), fun h ↦ (lt_irrefl _ h).elim⟩

section Move

variable {βd CJ γ t : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ}
  {X : Set (Tor (ellT S.L S.mT))} {d d' ρ₀ ρ₁ : ℕ → ℝ} {Ub U : Config N (SequenceAverages.N0 S)}
  {J J' A B p p' : Form1 N (SequenceAverages.N0 S)} {K K' : Form2 N (SequenceAverages.N0 S)}
  {ψ ψ' : Form0 N (SequenceAverages.N0 S)}

/-- **The covariant differences of a field along the complex configuration** (Core
`eq:difference-of-differences`): for `𝐔 = e^{iaB}U` at the bond `(κ, y)`, with `s‖B‖ ≤ α ≤ 1/512` in
a unit `s ≥ a`, a field with the numbers `t` with respect to `U` has `s²‖D_𝐔𝐀‖ ≤ 2t`. -/
theorem sq_mul_norm_Dcov_le_of_rep [NeZero N] {s α : ℝ} {κ l : Fin 4}
    {y : Site (SequenceAverages.N0 S)} (has : a0 S ≤ s) (hU : U κ y ∈ G.carrier)
    (hrep : Ub κ y = expU ((Complex.I * aC S) • B κ y) * U κ y) (hα : 512 * α ≤ 1)
    (hB : s * ‖B κ y‖ ≤ α) (hA : s * ‖A l (y + unit _ κ)‖ ≤ t)
    (hg : s ^ 2 * ‖Transports.gradU (aC S) U A (κ, l) y‖ ≤ t) :
    s ^ 2 * ‖Dcov Ub A (a0 S) κ l y‖ ≤ 2 * t := by
  have ha := a0_pos S
  have hs : 0 < s := ha.trans_le has
  have hα₀ : 0 ≤ α := (by positivity : 0 ≤ s * ‖B κ y‖).trans hB
  have ht : 0 ≤ t := (by positivity : 0 ≤ s * ‖A l (y + unit _ κ)‖).trans hA
  have hB' : a0 S * ‖B κ y‖ ≤ 1 / 32 := by
    linarith only [mul_le_mul_of_nonneg_right has (norm_nonneg (B κ y)), hB, hα, hα₀]
  have e : Dcov Ub A (a0 S) κ l y = (a0 S : ℂ)⁻¹ •
      (Ad (expU ((Complex.I * (a0 S : ℂ)) • B κ y) * U κ y) (A l (y + unit _ κ)) - A l y) := by
    rw [Dcov, hrep]
  have k₁ := dcov_moved_le ha hB' hU (A l (y + unit _ κ)) (A l y)
  rw [← e] at k₁
  have k₂ := (norm_le_insert' (Dcov Ub A (a0 S) κ l y)
    (Transports.gradU (aC S) U A (κ, l) y)).trans (add_le_add_right k₁ _)
  have k₃ := mul_le_mul_of_nonneg_left k₂ (sq_nonneg s)
  have k₄ := mul_le_mul hB hA (by positivity) hα₀
  have k₅ := mul_le_mul_of_nonneg_right hα ht
  linarith only [k₃, k₄, k₅, hg, ht]

/-- **The form of a moved pair at a bond** (Core `lem:product`): a field with `s‖𝐀‖ ≤ t` changes the
number `α` of the form `B` by at most `2t`. The general bound `mul_norm_movedForm_le` has
`2(α + t)`, which no margin over `α` holds. `IsPairSpaceConfigRep.spacing_mul_norm_movedForm_le` is
the same bound for a representative of `def:pair-space` on a `CubeSystem`, which is not at hand
here; the two share the estimate `SpaceStability.moved_field` of the numbers. -/
theorem mul_norm_movedForm_le_add_two_mul [NeZero N] (hG : G.LieInput) {s α : ℝ} {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (has : a0 S ≤ s) (hA : A μ x ∈ G.lieC)
    (hB : B μ x ∈ G.lieC) (hα : 512 * α ≤ 1) (ht : 512 * t ≤ 1) (hBs : s * ‖B μ x‖ ≤ α)
    (hAs : s * ‖A μ x‖ ≤ t) :
    s * ‖RetainedSmallField.movedForm S A B μ x‖ ≤ α + 2 * t := by
  have ha := a0_pos S
  have hs : 0 < s := ha.trans_le has
  have hα₀ : 0 ≤ α := (by positivity : 0 ≤ s * ‖B μ x‖).trans hBs
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ s * ‖A μ x‖).trans hAs
  have sB := (mul_le_mul_of_nonneg_right has (norm_nonneg (B μ x))).trans hBs
  have sA := (mul_le_mul_of_nonneg_right has (norm_nonneg (A μ x))).trans hAs
  have k₁ : ‖RetainedSmallField.movedForm S A B μ x - B μ x - A μ x‖ ≤
      256 * a0 S * ‖B μ x‖ * ‖A μ x‖ :=
    (psi_bond hG ha (by linarith only [sA, ht, ht₀]) (by linarith only [sB, hα, hα₀]) hA hB).2.2
  refine SpaceStability.moved_field ha has (norm_nonneg _) (norm_nonneg _) hBs hAs ht₀
    (by linarith only [hα]) ?_
  have k₂ := norm_le_insert' (RetainedSmallField.movedForm S A B μ x - B μ x) (A μ x)
  have k₃ := norm_le_insert' (RetainedSmallField.movedForm S A B μ x) (B μ x)
  linarith only [k₁, k₂, k₃]

/-- **The covariant differences of the form of a moved pair at a plaquette** (Core `lem:product`): a
field with `s‖𝐀‖, s²‖D_U𝐀‖ ≤ t` changes the number of `D_U B` by at most `2t`.
`IsPairSpaceConfigRep.sq_mul_norm_Dfw_movedForm_le` is the same bound for a representative of
`def:pair-space` on a `CubeSystem`; the two share `SpaceStability.moved_difference`. -/
theorem sq_mul_norm_gradU_movedForm_le [NeZero N] {s α : ℝ} {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (has : a0 S ≤ s) (hU : U μ x ∈ G.carrier)
    (hα : 512 * α ≤ 1) (ht : 512 * t ≤ 1) (hB₁ : s * ‖B ν x‖ ≤ α)
    (hB₂ : s * ‖B ν (x + unit _ μ)‖ ≤ α) (hA₁ : s * ‖A ν x‖ ≤ t)
    (hA₂ : s * ‖A ν (x + unit _ μ)‖ ≤ t)
    (hgB : s ^ 2 * ‖Transports.gradU (aC S) U B (μ, ν) x‖ ≤ α)
    (hgA : s ^ 2 * ‖Transports.gradU (aC S) U A (μ, ν) x‖ ≤ t) :
    s ^ 2 * ‖Transports.gradU (aC S) U (RetainedSmallField.movedForm S A B) (μ, ν) x‖ ≤
      α + 2 * t := by
  have ha := a0_pos S
  have hs : 0 < s := ha.trans_le has
  have hα₀ : 0 ≤ α := (by positivity : 0 ≤ s * ‖B ν x‖).trans hB₁
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ s * ‖A ν x‖).trans hA₁
  have small {M : Mat} {b : ℝ} (hM : s * ‖M‖ ≤ b) : a0 S * ‖M‖ ≤ b :=
    (mul_le_mul_of_nonneg_right has (norm_nonneg M)).trans hM
  have hW (f : Form1 N (SequenceAverages.N0 S)) : ‖Ad (U μ x) (f ν (x + unit _ μ)) - f ν x‖ =
      a0 S * ‖Transports.gradU (aC S) U f (μ, ν) x‖ := by
    change _ = a0 S * ‖(aC S)⁻¹ • (Ad (U μ x) (f ν (x + unit _ μ)) - f ν x)‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      mul_inv_cancel_left₀ ha.ne']
  have ht' : t ≤ 1 / 32 := by linarith only [ht, ht₀]
  have hα' : α ≤ 1 / 32 := by linarith only [hα, hα₀]
  have k := psi_difference ha hU ((small hA₁).trans ht') ((small hA₂).trans ht')
    ((small hB₁).trans hα') ((small hB₂).trans hα')
  rw [hW B, hW A] at k
  have k₁ : ‖Transports.gradU (aC S) U (RetainedSmallField.movedForm S A B) (μ, ν) x -
      Transports.gradU (aC S) U B (μ, ν) x - Transports.gradU (aC S) U A (μ, ν) x‖ ≤
      256 * (‖B ν (x + unit _ μ)‖ * (a0 S * ‖Transports.gradU (aC S) U A (μ, ν) x‖) +
        ‖A ν x‖ * (a0 S * ‖Transports.gradU (aC S) U B (μ, ν) x‖)) := k
  refine SpaceStability.moved_difference ha has (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hB₂ hA₁ hgB hgA ht₀ (by linarith only [hα]) ?_
  have k₂ := norm_le_insert'
    (Transports.gradU (aC S) U (RetainedSmallField.movedForm S A B) (μ, ν) x -
      Transports.gradU (aC S) U B (μ, ν) x) (Transports.gradU (aC S) U A (μ, ν) x)
  have k₃ := norm_le_insert'
    (Transports.gradU (aC S) U (RetainedSmallField.movedForm S A B) (μ, ν) x)
    (Transports.gradU (aC S) U B (μ, ν) x)
  linarith only [k₁, k₂, k₃]

/-- **The explicit conditions of a pair moved by a small field** (Supplement
`lem:free-field-pairs`, Core `prop:space-stability`(i) at one bond and one plaquette), when all
sites of the domain lie in the layer `j`: over a pair `(𝐔₀, 𝐉₀)` with the gauge field `U`, the form
`B` and the numbers `d_j ρ₀`, `d_j ρ₁`, a field `𝐀` with `a_j‖𝐀‖, a_j²‖∇_U𝐀‖ ≤ t` changes the
numbers of the plaquettes by at most `10t` and those of the form by at most `2t`. The second entry
is given with its forms. No Hölder number of the field is asked, unlike in `moveExcess_of_small`. -/
theorem ExplicitConditions.move_of_small [NeZero N]
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U B K ψ p) (hG : G.LieInput)
    (hlay : ∀ x ∈ fineSet S X, ∀ m, InLayer S Ω j m x ↔ m = j)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hsup : sp S.L S.k j * sup1On S X A ≤ t)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X U A ≤ t)
    (hD : DivergenceFormsOn S hG βd X U j γ J' K' ψ' p')
    (h₀ : 0 ≤ d j * ρ₀ j) (h₀' : √N * (d j * ρ₀ j) ≤ 1 / 512) (h₁ : 0 ≤ d j * ρ₁ j)
    (h₁' : 512 * (d j * ρ₁ j) ≤ 1) (ht : 512 * t ≤ 1)
    (n₀ : d j * ρ₀ j + 10 * t ≤ d' j * ρ₀ j) (n₁ : d j * ρ₁ j + 2 * t ≤ d' j * ρ₁ j)
    (nγ : γ ≤ d' j * (ρ₀ j / CJ)) :
    ExplicitConditions S G βd Ω j X d' ρ₀ ρ₁ CJ (move Ub A (a0 S)) J' U
      (RetainedSmallField.movedForm S A B) K' ψ' p' := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha := a0_pos S
  have has : a0 S ≤ sp S.L S.k j := a0_le_sp j
  have ht0 : 0 ≤ t := (mul_nonneg hs.le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hsup
  have hin {x} (hx : x ∈ fineSet S X) : InLayer S Ω j j x := (hlay x hx j).2 rfl
  have heq {x m} (hx : x ∈ fineSet S X) (hm : InLayer S Ω j m x) : m = j := (hlay x hx m).1 hm
  -- the bonds of the domain
  have pB {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) : sp S.L S.k j * ‖B κ y‖ ≤ d j * ρ₁ j :=
    h.form_sup j y (hin hy.1) κ hy
  have pA {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) : sp S.L S.k j * ‖A κ y‖ ≤ t :=
    (mul_le_mul_of_nonneg_left (norm_le_sup1On S A hy) hs.le).trans hsup
  have sB {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) : a0 S * ‖B κ y‖ ≤ d j * ρ₁ j :=
    (mul_le_mul_of_nonneg_right has (norm_nonneg _)).trans (pB hy)
  have sA {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) : a0 S * ‖A κ y‖ ≤ t :=
    (mul_le_mul_of_nonneg_right has (norm_nonneg _)).trans (pA hy)
  have sB' {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) : a0 S * ‖B κ y‖ ≤ 1 / 32 := by
    linarith only [sB hy, h₁, h₁']
  have sA' {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) : a0 S * ‖A κ y‖ ≤ 1 / 32 := by
    linarith only [sA hy, ht0, ht]
  have hbond {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) :=
    psi_bond hG ha (sA' hy) (sB' hy) (hA κ y) (h.form_mem κ y hy)
  have gA {κ l y} (hy : PlaqIn (fineSet S X) κ l y) :
      sp S.L S.k j ^ 2 * ‖Transports.gradU (aC S) U A (κ, l) y‖ ≤ t :=
    (mul_le_mul_of_nonneg_left (le_supOn
      (P := fun q : Fin 4 × Fin 4 × Site _ ↦ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q ↦ ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖) (a := (κ, l, y)) hy)
      (sq_nonneg _)).trans hgrad
  -- the covariant differences of the field along the complex configuration
  have hDc {κ l y} (hy : PlaqIn (fineSet S X) κ l y) :
      sp S.L S.k j ^ 2 * ‖Dcov Ub A (a0 S) κ l y‖ ≤ 2 * t :=
    sq_mul_norm_Dcov_le_of_rep has (h.real_mem κ y) (h.rep κ y ⟨hy.1, hy.2.1⟩) h₁'
      (pB ⟨hy.1, hy.2.1⟩) (pA ⟨hy.2.1, hy.2.2.2⟩) (gA hy)
  have hAd {κ y} (hy : y ∈ bondsOf (fineSet S X) κ) (Z : Mat) : ‖Ad (Ub κ y) Z‖ ≤ 2 * ‖Z‖ := by
    rw [h.rep κ y hy]; exact Ad_moved_le ha (sB' hy) (h.real_mem κ y) Z
  refine
    { rep := fun μ x hx ↦ ?_
      real_mem := h.real_mem
      pair_mem := ?_
      form_mem := fun μ x hx ↦ (hbond hx).2.1
      plaq_real := fun m x hx μ ν hne hP ↦ ?_
      plaq_pair := fun m x hx μ ν hne hP ↦ ?_
      form_sup := fun m x hx μ hb ↦ ?_
      form_grad := fun m x hx μ ν hP ↦ ?_
      K_mem := hD.K_mem
      ψ_mem := hD.ψ_mem
      p_mem := hD.p_mem
      K_skew := hD.K_skew
      second := hD.eq
      K_sup := fun m x hx μ ν hne hP ↦ ?_
      K_holder := fun m x hx μ ν x' γ' hne hbox hxx hd hγ' ↦ ?_
      ψ_sup := fun m x hx hxX ↦ ?_
      ψ_holder := fun m x hx x' γ' hbox hxx hd hγ' ↦ ?_
      p_sup := fun m x hx μ hI ↦ ?_ }
  · change expU (Complex.I • ((a0 S : ℂ) • A μ x)) * Ub μ x = _
    rw [h.rep μ x hx, ← mul_assoc, ← mul_smul]
    exact congrArg (· * U μ x) (hbond hx).1.symm
  · rw [DirectAction.move_eq_expMul]
    exact expMul_mem_complexified hG h.pair_mem hA
  · obtain rfl := heq hP.1 hx
    exact (h.plaq_real m x hx μ ν hne hP).trans
      (mul_le_mul_of_nonneg_right (by linarith only [n₀, ht0]) (sq_nonneg _))
  · -- the plaquettes of the moved configuration
    obtain rfl := heq hP.1 hx
    have hp := h.plaq_pair m x hx μ ν hne hP
    obtain ⟨x0, xμ, xν, xμν⟩ := hP
    have xνμ : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have k := moved_plaquette_cfg NeZero.one_le Ub A μ ν x ha has h₀ ht0 (hAd ⟨x0, xμ⟩)
      (hAd ⟨x0, xν⟩) hp (pA ⟨x0, xμ⟩) (pA ⟨xμ, xμν⟩) (pA ⟨xν, xνμ⟩) (pA ⟨x0, xν⟩)
      (hDc ⟨x0, xμ, xν, xμν⟩) (hDc ⟨x0, xν, xμ, xνμ⟩) h₀' (by linarith only [ht])
    have k' := (hs_add_le _ _).trans (add_le_add (k.1.trans k.2) hp)
    rw [sub_add_sub_cancel, ← add_mul, add_comm] at k'
    exact k'.trans (mul_le_mul_of_nonneg_right n₀ (sq_nonneg _))
  · obtain rfl := heq hb.1 hx
    exact (mul_norm_movedForm_le_add_two_mul hG has (hA μ x) (h.form_mem μ x hb) h₁' ht (pB hb)
      (pA hb)).trans n₁
  · obtain rfl := heq hP.1 hx
    have b₁ : x ∈ bondsOf (fineSet S X) ν := ⟨hP.1, hP.2.2.1⟩
    have b₂ : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hP.2.1, hP.2.2.2⟩
    exact (sq_mul_norm_gradU_movedForm_le has (h.real_mem μ x) h₁' ht (pB b₁) (pB b₂) (pA b₁)
      (pA b₂) (h.form_grad m x hx μ ν hP) (gA hP)).trans n₁
  · obtain rfl := heq hP.1 hx
    exact (div_K_le hD hne hP).trans nγ
  · obtain rfl := heq (hbox (left_mem_pairBox S _ (by simp [squareOffsets]) x x')) hx
    exact (div_K_holder_le hD hne hbox hxx hd hγ').trans nγ
  · obtain rfl := heq hxX hx
    exact (div_ψ_le hD hxX).trans nγ
  · obtain rfl := heq (hbox (left_mem_pairBox S _ (by simp [siteOffsets]) x x')) hx
    exact (div_ψ_holder_le hD hbox hxx hd hγ').trans nγ
  · obtain rfl := heq hI.1.1 hx
    exact (div_p_le hD hI).trans nγ

end Move

/-! ### The radii -/

section Radii

variable [NeZero N] {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡₀ : Set (Root S N)}
  {r : Root S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
  {A J p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ : Form0 N (SequenceAverages.N0 S)}

/-- The size of valid constant radii: `√N (r̄₀ + r̄₁) ≤ 1/4608` (`L ≥ 3`). -/
theorem StepRadii.IsValid.sqrt_mul_add_le (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) :
    √N * (r₀ + r₁) ≤ 1 / 4608 := by
  have h₀ : 0 ≤ r₀ := hρ.ρ₀_nonneg 0
  have h₁ : 0 ≤ r₁ := hρ.ρ₁_nonneg 0
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hs : (S.L : ℝ) ^ 2 * (r₀ + r₁) ≤ 1 / (512 * √N) := hρ.small 0
  have hL : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [this]
  rw [le_div_iff₀ (by positivity)] at hs
  have := mul_le_mul_of_nonneg_right hL (mul_nonneg hN.le (add_nonneg h₀ h₁))
  linarith only [this, hs]

omit [NeZero N] in
/-- The increments of a free field against `θβ` (Core `eq:step-condition`): valid constant radii
give `13 C_α c ≤ θβ/4`. -/
theorem StepRadii.IsValid.thirteen_mul_le (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) :
    13 * (max 1 (r₀ / r₁) * c) ≤ ρ.θ * ρ.β / 4 := by
  have hstep : (13 + 3 * (1024 * N)) * ρ.CJ * max 1 (r₀ / r₁) * c ≤ ρ.θ * ρ.β / 4 := hρ.step
  have hC : 0 ≤ max 1 (r₀ / r₁) * c :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) hρ.c_nonneg
  have hCJ : 1 ≤ ρ.CJ := hρ.one_le_CJ
  have hN : (13 : ℝ) * 1 ≤ (13 + 3 * (1024 * N)) * ρ.CJ := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hN hC, hstep]

omit [NeZero N] in
/-- **The margin of the radii `ρ̄⁺` over `θρ̄` at the scale of the pair holds the increments of a
free field** (Core `eq:step-condition`, `eq:layer-factor-plus`): the margin `ϰ` is the minimum of
`βθ/2`, which is large enough for valid radii, and of `(1 - θ)(1 - β)`, for which this is the
hypothesis. -/
theorem StepRadii.IsValid.thirteen_mul_le_layerMargin (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : 13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β)) :
    13 * (max 1 (r₀ / r₁) * c) ≤ layerMargin ρ.β ρ.θ := by
  have hθβ : 0 ≤ ρ.θ * ρ.β := mul_nonneg (by linarith only [show 1 / 2 ≤ ρ.θ from hρ.half_le])
    hρ.β_nonneg
  exact le_min (by linarith only [hρ.thirteen_mul_le, hθβ]) hθ

omit [NeZero N] in
/-- The second number of the margin is large enough for `θ ≤ 12/13`, in particular for the `θ = 8/9`
of Core `prop:chain-membership`. -/
theorem StepRadii.IsValid.thirteen_mul_le_of_theta_le (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : ρ.θ ≤ 12 / 13) :
    13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β) := by
  have hβ : ρ.β ≤ 1 / 4 := hρ.β_le
  have hβ₀ : 0 ≤ ρ.β := hρ.β_nonneg
  have h₁ : 1 / 2 ≤ ρ.θ := hρ.half_le
  nlinarith only [hρ.thirteen_mul_le, hβ, hβ₀, h₁, hθ]

/-- A form with the bound of the conditions with the valid radii `ρ̄⁺` at the scale of the pair has
small exponents. -/
theorem StepRadii.IsValid.a0_mul_norm_le (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) {M : Mat}
    (hM : sp S.L S.k j * ‖M‖ ≤ (ρ.const r₀ r₁ c).factor .large j j * r₁) :
    a0 S * ‖M‖ ≤ 1 / 1024 := by
  have h₀ : 0 ≤ r₀ := hρ.ρ₀_nonneg 0
  have h₁ : 0 ≤ r₁ := hρ.ρ₁_nonneg 0
  have hN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have k₁ := mul_le_mul_of_nonneg_right (a0_le_sp (S := S) j) (norm_nonneg M)
  have k₂ := mul_le_mul_of_nonneg_right (hρ.factor_mem .large (le_refl j)).2 h₁
  have k₃ := (le_mul_of_one_le_left (add_nonneg h₀ h₁) hN).trans hρ.sqrt_mul_add_le
  linarith only [hM, k₁, k₂, k₃, h₀]

/-- **The explicit conditions of a pair with a free field over a pair of the kind (i)** (Supplement
`lem:free-field-pairs`, for the join): over a root whose restriction to `X` at the scale `j`
satisfies the explicit conditions with the radii `θρ̄` on an interior domain, a free field and a
second entry of the size `r̄₀/(2C_J)` give a pair with the explicit conditions with the radii `ρ̄⁺`,
with some form `B` and the given forms of the second entry. Here no representative of
`𝔘^c_j(X; α₀, α₁)` is asked, unlike in `freeField_explicitConditions`. -/
theorem IsFreeField.exists_explicitConditions (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hθ : 13 * (max 1 (r₀ / r₁) * c) ≤ (1 - ρ.θ) * (1 - ρ.β)) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior)
    (hfree : IsFreeField Q (ρ.const r₀ r₁ c) j X r.P.U A J)
    (hK : DivergenceFormsOn S hG Q.βd X r.P.U j (r₀ / ρ.CJ / 2) J K ψ p) :
    ∃ B, ExplicitConditions S G Q.βd Ω j X ((ρ.const r₀ r₁ c).factor .large j)
      (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ
      (move r.P.Ub A (a0 S)) J r.P.U B K ψ p := by
  obtain ⟨-, B, K₀, ψ₀, p₀, hB⟩ := hE
  replace hB : ExplicitConditions S G Q.βd Ω j X ((ρ.const r₀ r₁ c).factor .strict j)
    (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ r.P.Ub r.P.J r.P.U B K₀ ψ₀ p₀ :=
    hB
  have hr : ρ.IsFreeFieldRadii r₀ r₁ :=
    StepRadii.IsValid.isFreeFieldRadii (Cα := max 1 (r₀ / r₁)) hρ
  have hs : (ρ.const r₀ r₁ c).factor .strict j j = ρ.θ := by
    change ρ.θ * layerFactor ρ.β j j = ρ.θ
    rw [layerFactor_self, mul_one]
  have hl : (ρ.const r₀ r₁ c).factor .large j j = ρ.θ + layerMargin ρ.β ρ.θ :=
    layerFactorPlus_self ρ.θ ρ.β j
  have h₀ := hr.r₀_nonneg
  have h₁ := hr.r₁_nonneg
  have hc : 0 ≤ c := hρ.c_nonneg
  have hθ₀ : 0 ≤ ρ.θ := by linarith only [hr.half_le]
  have hm := hρ.thirteen_mul_le_layerMargin hθ
  have hCα : 1 ≤ max 1 (r₀ / r₁) := le_max_left _ _
  have hcC : c ≤ max 1 (r₀ / r₁) * c := le_mul_of_one_le_left hc hCα
  have hr₀₁ : r₀ ≤ max 1 (r₀ / r₁) * r₁ := hρ.ρ₀_le 0
  -- the size of the field against the two radii
  have t₀ : 13 * (c * r₀) ≤ layerMargin ρ.β ρ.θ * r₀ := by
    have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hcC (by norm_num)).trans hm) h₀
    linarith only [this]
  have t₁ : 13 * (c * r₀) ≤ layerMargin ρ.β ρ.θ * r₁ := by
    have k₁ := mul_le_mul_of_nonneg_left hr₀₁ hc
    have k₂ := mul_le_mul_of_nonneg_right hm h₁
    linarith only [k₁, k₂]
  have hκ : layerMargin ρ.β ρ.θ ≤ 1 := (min_le_right _ _).trans
    (by nlinarith only [hθ₀, hr.β_nonneg, hr.β_le, hr.lt_one])
  have hsize := hρ.sqrt_mul_add_le
  have hN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hsum : r₀ + r₁ ≤ 1 / 4608 := (le_mul_of_one_le_left (add_nonneg h₀ h₁) hN).trans hsize
  have hκ₀ := mul_le_mul_of_nonneg_right hκ h₀
  have hθr₀ := mul_le_mul_of_nonneg_right hr.lt_one.le h₀
  have hθr₁ := mul_le_mul_of_nonneg_right hr.lt_one.le h₁
  have ht₀ : 0 ≤ c * r₀ := mul_nonneg hc h₀
  refine ⟨_, hB.move_of_small hG (t := c * r₀) (fun x hx m ↦ hint.inLayer_iff hb.anti hx)
    hfree.form_mem hfree.form_sup hfree.form_grad hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hs]
    exact mul_nonneg hθ₀ h₀
  · rw [hs]
    have := mul_le_mul_of_nonneg_left (show ρ.θ * r₀ ≤ r₀ + r₁ by linarith only [hθr₀, h₁])
      (zero_le_one.trans hN)
    exact this.trans (hsize.trans (by norm_num))
  · rw [hs]
    exact mul_nonneg hθ₀ h₁
  · rw [hs]
    change 512 * (ρ.θ * r₁) ≤ 1
    linarith only [hθr₁, hsum, h₀]
  · linarith only [t₀, hκ₀, hsum, h₁]
  · rw [hs, hl]
    change ρ.θ * r₀ + 10 * (c * r₀) ≤ (ρ.θ + layerMargin ρ.β ρ.θ) * r₀
    linarith only [t₀, ht₀]
  · rw [hs, hl]
    change ρ.θ * r₁ + 2 * (c * r₀) ≤ (ρ.θ + layerMargin ρ.β ρ.θ) * r₁
    linarith only [t₁, ht₀]
  · exact hr.half_le_factor_mul .large j (div_nonneg h₀ (zero_le_one.trans hr.one_le_CJ))

end Radii

end CoreLean.WilsonLoop
