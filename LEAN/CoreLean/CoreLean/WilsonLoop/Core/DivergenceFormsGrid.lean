module

public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.RTermsLink

/-!
# The five local bounds of a second entry on a finite set of sites

A regular family bounds the forms `(K, ψ, p)` of its second entry on a set `X` of the continuum
torus (`RetainedSmallField.DivergenceFormsOn`). The change of base reads such forms on a finite set
`Y` of fine sites, on the grid of the run (`SecondEntryForms.IsFormOf`,
`SecondEntryForms.IsOfSizeOn`). This file passes from the first to the second.

## Main statements

* `CoreLean.WilsonLoop.ChangeOfBase.grid_spacing_seq`: the spacings of the grid of a sequence of
  domains are those of the sequence; `grid_spacing_zero_seq` is the case of `a₀`, as a complex
  number. `neZero_hS` and `neZero_mT` are the instances which the grid asks.
* `CoreLean.RetainedSmallField.holderBoundOn_offDiag_K_of_holder2On_le`,
  `CoreLean.RetainedSmallField.holderBoundOn_of_holder0On_le`: the Hölder numbers of a `2`-form and
  of a `0`-form on `X` bound them on `Y`.
* `CoreLean.RetainedSmallField.DivergenceFormsOn.offDiag_on_finset`: the representation of the
  second entry and its five bounds on `Y`, for the forms with the diagonal of `K` set to `0`.

## Implementation notes

* The conditions on `X` read `K_{μν}` for `μ ≠ ν` only, those on `Y` read all components. Hence the
  passage to `SecondEntryForms.offDiag`, which has the same second entry.
* The Hölder numbers on `X` count the pairs whose real box lies in `X`, those on `Y` the pairs
  whose box of sites lies in `Y`. The sites of `X` do not determine `X`, so that the inclusion of
  the real boxes is a hypothesis.

## References

* Core `def:local-divergence-form`, `eq:local-divergence-size`.
* Supplement `def:regular-families`, `lem:change-of-base`, `lem:regular-real-points`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator Pointwise

namespace CoreLean

open Lattices SequenceAverages PairConcrete LatticePaths RetainedSmallField WilsonLoop

namespace WilsonLoop.ChangeOfBase

/-- The number `h` of the blocking factor `L = 2h + 1` of a sequence of domains is not `0`. -/
theorem neZero_hS (S : SeqDom) : NeZero (hS S) :=
  ⟨fun h ↦ by have := S.three_le_L; have := L_eq S; omega⟩

/-- The exponent `m_𝕋` of the torus of a sequence of domains is not `0`. -/
theorem neZero_mT (S : SeqDom) : NeZero S.mT :=
  ⟨Nat.one_le_iff_ne_zero.1 S.one_le_mT⟩

/-- The spacings `a_j` of the grid of a sequence of domains are those of the sequence (Core
`eq:spacings`), the grid being the one of Supplement `lem:change-of-base`. -/
theorem grid_spacing_seq (S : SeqDom) [NeZero (hS S)] [NeZero S.mT] (j : ℕ) :
    (grid (hS S) S.mT S.k).spacing j = sp S.L S.k j := by
  rw [← Scales.sp_eq_spacing, L_eq S]
  rfl

/-- The fine spacing of the grid of a sequence of domains is `a₀` of the sequence. -/
theorem grid_spacing_zero_seq (S : SeqDom) [NeZero (hS S)] [NeZero S.mT] :
    (((grid (hS S) S.mT S.k).spacing 0 : ℝ) : ℂ) = aC S := by
  rw [grid_spacing_seq, sp, pow_zero, one_mul]

end WilsonLoop.ChangeOfBase

namespace RetainedSmallField

variable {N : ℕ} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
  {Y : Finset (Site (SequenceAverages.N0 S))} {j : ℕ} {β c : ℝ}
  {U : Config N (SequenceAverages.N0 S)}

/-- **The Hölder number of a `2`-form on `X` bounds it on a finite set** (Core `eq:holder`,
`def:local-divergence-form`), the diagonal of `K` being set to `0`: the pairs of sites whose box of
plaquettes lies in `Y` have their real box in `X`. -/
theorem holderBoundOn_offDiag_K_of_holder2On_le {F : SecondEntryForms N (SequenceAverages.N0 S)}
    (hc : 0 ≤ c) (h : holder2On S X j U β F.K ≤ c)
    (hbox : ∀ μ ν x x', (∀ z ∈ boxHull ((squareOffsets μ ν : Set (Fin 4 → ℤ)) ∪
      (displacement x x' +ᵥ (squareOffsets μ ν : Set (Fin 4 → ℤ)))), ofs x z ∈ Y) →
      pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) :
    HolderBoundOn U Y Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ F.offDiag.K i.1 i.2) c β := by
  have hK : holder2On S X j U β F.offDiag.K ≤ c := by
    refine le_of_eq_of_le ?_ h
    unfold holder2On holderNormOn
    rw [holderTermsOn_congr fun i x x' _ hP _ _ ↦
      ⟨rfl, F.offDiag_K_of_ne hP.1 x, F.offDiag_K_of_ne hP.1 x'⟩]
  rw [plaqCell_eq_squareOffsets]
  refine HolderBoundOn.of_holderNormOn_le S.Lpos hc hK
    fun i x x' hi _ hz ↦ ⟨fun e ↦ hi (funext fun y ↦ ?_), hbox i.1 i.2 x x' hz⟩
  rw [e, F.offDiag_K_self, Pi.zero_apply]

/-- **The Hölder number of a `0`-form on `X` bounds it on a finite set** (Core `eq:holder`,
`def:local-divergence-form`): the pairs of sites whose box lies in `Y` have their real box in
`X`. -/
theorem holderBoundOn_of_holder0On_le {ψ : Form0 N (SequenceAverages.N0 S)} (hc : 0 ≤ c)
    (h : holder0On S X j U β ψ ≤ c)
    (hbox : ∀ x x', (∀ z ∈ boxHull ((siteOffsets : Set (Fin 4 → ℤ)) ∪
      (displacement x x' +ᵥ (siteOffsets : Set (Fin 4 → ℤ)))), ofs x z ∈ Y) →
      pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) :
    HolderBoundOn U Y Y (S.L ^ j) (fun _ : Unit ↦ siteCell) (fun _ ↦ ψ) c β := by
  rw [siteCell_eq_siteOffsets]
  exact HolderBoundOn.of_holderNormOn_le S.Lpos hc h fun _ x x' _ _ hz ↦ hbox x x' hz

end RetainedSmallField

namespace RetainedSmallField.DivergenceFormsOn

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {X : Set (Tor (ellT S.L S.mT))} {Y : Finset (Site (SequenceAverages.N0 S))} {j : ℕ} {β γ : ℝ}
  {U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
  {F : SecondEntryForms N (SequenceAverages.N0 S)}

/-- **The representation on a finite set** (Core `eq:divergence-form`): forms of a second entry on
`X` are forms of it on every finite set of fine sites of `X`, with the diagonal of `K` set to
`0`. -/
theorem isFormOf_offDiag (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p)
    (hY : (Y : Set (Site (SequenceAverages.N0 S))) ⊆ fineSet S X) :
    F.offDiag.IsFormOf G (aC S) U Y (fun b ↦ J b.1.1 b.1.2) where
  K_mem x μ ν hp := by
    obtain rfl | hμν := eq_or_ne μ ν
    · rw [F.offDiag_K_self]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
    · rw [F.offDiag_K_of_ne hμν]
      exact h.K_mem μ ν x hμν (plaqIn_mono S hY (plaqIn_coe_iff.2 hp))
  K_antisymm x μ ν hp := by
    obtain rfl | hμν := eq_or_ne μ ν
    · rw [F.offDiag_K_self, neg_zero]
    · rw [F.offDiag_K_of_ne hμν, F.offDiag_K_of_ne hμν.symm]
      exact h.K_skew μ ν x hμν (plaqIn_mono S hY (plaqIn_coe_iff.2 hp))
  ψ_mem x hx := h.ψ_mem x (hY hx)
  p_mem b hb := h.p_mem b.1 b.2 (isInteriorBond_of_mem_innerBondsIn hY hb)
  eq b hb := by
    rw [F.Ds2_offDiag]
    exact h.eq b.1 b.2 (isInteriorBond_of_mem_innerBondsIn hY hb)

/-- `a_j² ‖K‖_∞ ≤ γ` at the plaquettes of `Y`, the diagonal of `K` being set to `0`. -/
theorem norm_offDiag_K_le (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p) (hγ : 0 ≤ γ)
    (hY : (Y : Set (Site (SequenceAverages.N0 S))) ⊆ fineSet S X)
    {x : Site (SequenceAverages.N0 S)} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ Y) :
    sp S.L S.k j ^ 2 * ‖F.offDiag.K μ ν x‖ ≤ γ := by
  obtain rfl | hμν := eq_or_ne μ ν
  · rwa [F.offDiag_K_self, norm_zero, mul_zero]
  · rw [F.offDiag_K_of_ne hμν]
    exact (mul_le_mul_of_nonneg_left (le_supOn (a := (μ, ν, x))
      (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) ↦ ‖F.K q.1 q.2.1 q.2.2‖)
      ⟨hμν, plaqIn_mono S hY (plaqIn_coe_iff.2 hp)⟩) (sq_nonneg _)).trans h.K_sup

/-- `a_j² ‖ψ‖_∞ ≤ γ` at the sites of `X`. -/
theorem norm_ψ_le (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S X) :
    sp S.L S.k j ^ 2 * ‖F.ψ x‖ ≤ γ :=
  (mul_le_mul_of_nonneg_left (le_supOn (f := fun x ↦ ‖F.ψ x‖) hx) (sq_nonneg _)).trans h.ψ_sup

/-- `a_j³ ‖p‖_∞ ≤ γ` at the interior bonds of `X`. -/
theorem norm_p_le (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) :
    sp S.L S.k j ^ 3 * ‖F.p μ x‖ ≤ γ :=
  (mul_le_mul_of_nonneg_left (le_supOn (a := (μ, x))
    (f := fun q : Fin 4 × Site (SequenceAverages.N0 S) ↦ ‖F.p q.1 q.2‖) hx)
    (pow_nonneg (sp_pos S.Lpos j).le 3)).trans h.p_sup

/-- **The Hölder bound of `K` on a finite set** (Core `eq:holder`), the diagonal of `K` being set to
`0`: the pairs of sites whose box of plaquettes lies in `Y` have their real box in `X`. -/
theorem holderBoundOn_offDiag_K (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p) (hγ : 0 ≤ γ)
    (hbox : ∀ μ ν x x', (∀ z ∈ boxHull ((squareOffsets μ ν : Set (Fin 4 → ℤ)) ∪
      (displacement x x' +ᵥ (squareOffsets μ ν : Set (Fin 4 → ℤ)))), ofs x z ∈ Y) →
      pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) :
    HolderBoundOn U Y Y (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ F.offDiag.K i.1 i.2) (γ / sp S.L S.k j ^ 2) β :=
  holderBoundOn_offDiag_K_of_holder2On_le (div_nonneg hγ (sq_nonneg _))
    ((le_div_iff₀' (pow_pos (sp_pos S.Lpos j) 2)).2 h.K_holder) hbox

/-- **The Hölder bound of `ψ` on a finite set** (Core `eq:holder`): the pairs of sites whose box
lies in `Y` have their real box in `X`. -/
theorem holderBoundOn_ψ (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p) (hγ : 0 ≤ γ)
    (hbox : ∀ x x', (∀ z ∈ boxHull ((siteOffsets : Set (Fin 4 → ℤ)) ∪
      (displacement x x' +ᵥ (siteOffsets : Set (Fin 4 → ℤ)))), ofs x z ∈ Y) →
      pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) :
    HolderBoundOn U Y Y (S.L ^ j) (fun _ : Unit ↦ siteCell) (fun _ ↦ F.ψ)
      (γ / sp S.L S.k j ^ 2) β :=
  holderBoundOn_of_holder0On_le (div_nonneg hγ (sq_nonneg _))
    ((le_div_iff₀' (pow_pos (sp_pos S.Lpos j) 2)).2 h.ψ_holder) hbox

/-- **The forms of a second entry on `X` on a finite set of fine sites of `X`** (Core
`def:local-divergence-form`; the first application of Supplement `lem:change-of-base` in the proof
of `lem:regular-real-points`): with the diagonal of `K` set to `0` they represent the second entry
at the interior bonds of `Y`, and the five numbers of `eq:local-divergence-size` on `Y`, on the grid
of the sequence, are at most `γ`. The real box of every pair of sites whose box of sites lies in `Y`
is assumed to lie in `X`. -/
theorem offDiag_on_finset [NeZero (hS S)] [NeZero S.mT] (hγ : 0 ≤ γ)
    (hY : (Y : Set (Site (SequenceAverages.N0 S))) ⊆ fineSet S X)
    (hbox : ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty) (x x' : Site (SequenceAverages.N0 S)),
      (∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
        ofs x z ∈ Y) → pairBox S O hO x x' ⊆ X)
    (h : DivergenceFormsOn S hG β X U j γ J F.K F.ψ F.p) :
    F.offDiag.IsFormOf G (aC S) U Y (fun b ↦ J b.1.1 b.1.2) ∧
      F.offDiag.IsOfSizeOn (S := ChangeOfBase.grid (hS S) S.mT S.k) U Y Y j β γ := by
  have hs := ChangeOfBase.grid_spacing_seq S j
  have hL : (ChangeOfBase.grid (hS S) S.mT S.k).L = S.L := (L_eq S).symm
  refine ⟨h.isFormOf_offDiag hY,
    { K_le := fun x _ μ ν hp ↦ ?_
      K_holder := ?_
      ψ_le := fun x _ hx ↦ ?_
      ψ_holder := ?_
      p_le := fun b hb _ ↦ ?_ }⟩
  · rw [hs]
    exact h.norm_offDiag_K_le hγ hY hp
  · rw [hs, hL]
    exact h.holderBoundOn_offDiag_K hγ fun μ ν ↦ hbox _ (squareOffsets_nonempty μ ν)
  · rw [hs]
    exact h.norm_ψ_le (hY hx)
  · rw [hs, hL]
    exact h.holderBoundOn_ψ hγ (hbox _ siteOffsets_nonempty)
  · rw [hs]
    exact h.norm_p_le (isInteriorBond_of_mem_innerBondsIn hY hb)

end RetainedSmallField.DivergenceFormsOn

end CoreLean
