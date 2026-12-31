module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

@[expose] public section

/-!
# The regularity of a gauge field in the layers

The bounds of the plaquettes and of the currents of a gauge field in the units of the layers of a sequence of domains (Core, `def:evaluation-pairs`(i), `lem:third-gauge-regular`).

## Main statements

* `IsRegularIn`: the plaquettes and the currents of a gauge field on a set are bounded in the units of the layers.
* `IsLayerRegular`: the same for the gauge field of a pair on its set, and on the whole domains `Ω_l`, `l ≥ 1`.
* `IsLayerRegular.below`: the passage to a label below, with larger numbers.
* `isLayerRegular_one`: the gauge field `1`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational RetainedSmallField LatticePaths BlockHolonomies

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **The gauge field is regular on the set `Z`** in the units of the layers of the sequence `Ω`, with the constants `τ_l`: the plaquettes of `Z` and the currents at the interior
bonds of `Z` are bounded in the unit of every domain `Ω_l`, `l ≤ j`, which contains their first site. -/
structure IsRegularIn (hG : G.LieInput) (S : SeqDom) (τ : ℕ → ℝ) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (Z : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) : Prop where
  plaq : ∀ l ≤ j, ∀ μ ν x, μ ≠ ν → S.ef x ∈ Ω l → PlaqIn (RetainedSmallField.fineSet S Z) μ ν x →
    hs ((CoreLean.plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ τ l * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2
  current : ∀ l ≤ j, ∀ μ x, S.ef x ∈ Ω l → IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x → sp S.L S.k l ^ 3 * ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ ≤ τ l

/-- The bounds hold on smaller sets, at lower scales, and for smaller domains. -/
theorem IsRegularIn.mono {τ : ℕ → ℝ} {j j' : ℕ} {Ω Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {Z Z' : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (h : IsRegularIn hG S τ j Ω Z U) (hj : j' ≤ j) (hΩ : ∀ l ≤ j', Ω' l ⊆ Ω l) (hZ : Z' ⊆ Z) : IsRegularIn hG S τ j' Ω' Z' U :=
  ⟨fun l hl μ ν x hμ hx hP => h.plaq l (hl.trans hj) μ ν x hμ (hΩ l hl hx) (RetainedSmallField.plaqIn_mono S (preimage_mono hZ) hP),
    fun l hl μ x hx hI => h.current l (hl.trans hj) μ x (hΩ l hl hx) (WalkFamilies.isInteriorBond_mono (preimage_mono hZ) hI)⟩

/-- **The gauge field of a pair is regular in the layers**, with the constants `α_l`: the plaquettes in `Ω_l` and the currents at the bonds of
`Ω_l`, `l ≥ 1`, and the plaquettes of the domain and the currents at its interior bonds in the units of the layers in which they start. -/
structure IsLayerRegular (hG : G.LieInput) (S : SeqDom) (α : ℕ → ℝ) (P : PairData S N) : Prop where
  real : ∀ μ x, P.U μ x ∈ G.carrier
  plaq : ∀ l ≤ P.j, 1 ≤ l → PlaqBoundHS P.U (RetainedSmallField.fineSet S (P.Ω l)) (α l * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2)
  current : ∀ l ≤ P.j, 1 ≤ l → ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S (P.Ω l)) μ → ‖CoreLean.current (aC S) hG P.U μ x‖ ≤ α l / sp S.L S.k l ^ 3
  regular : IsRegularIn hG S α P.j P.Ω P.X P.U

/-- **The regularity in the layers for a label below**, with larger numbers at the scales of this label. -/
theorem IsLayerRegular.below {α β : ℕ → ℝ} {P P' : PairData S N} (h : IsLayerRegular hG S α P) (hj : P'.j ≤ P.j) (hΩ : ∀ l ≤ P'.j, P'.Ω l ⊆ P.Ω l) (hX : P'.X ⊆ P.X) (hU : P'.U = P.U)
    (hαβ : ∀ l ≤ P'.j, α l ≤ β l) : IsLayerRegular hG S β P' := by
  obtain ⟨j, Ω, X, Ub, J, U⟩ := P
  obtain ⟨j', Ω', X', Ub', J', U'⟩ := P'
  obtain rfl : U' = U := hU
  have hs (l : ℕ) : 0 ≤ sp S.L S.k l ^ 3 := (pow_pos (Lattices.sp_pos S.Lpos l) 3).le
  have hq (l : ℕ) (hl : l ≤ j') : α l * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2 ≤ β l * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2 := mul_le_mul_of_nonneg_right (hαβ l hl) (sq_nonneg _)
  have hr := h.regular.mono hj hΩ hX
  exact ⟨h.real, fun l hl h1 μ ν x hx => (h.plaq l (hl.trans hj) h1 μ ν x ⟨hΩ l hl hx.1, hΩ l hl hx.2.1, hΩ l hl hx.2.2.1, hΩ l hl hx.2.2.2⟩).trans (hq l hl),
    fun l hl h1 μ x hx => (h.current l (hl.trans hj) h1 μ x ⟨hΩ l hl hx.1, hΩ l hl hx.2⟩).trans (div_le_div_of_nonneg_right (hαβ l hl) (hs l)),
    fun l hl μ ν x hμ hx hP => (hr.plaq l hl μ ν x hμ hx hP).trans (hq l hl), fun l hl μ x hx hI => (hr.current l hl μ x hx hI).trans (hαβ l hl)⟩

/-- The regularity in the layers with larger numbers. -/
theorem IsLayerRegular.mono {α β : ℕ → ℝ} {P : PairData S N} (h : IsLayerRegular hG S α P) (hαβ : ∀ l ≤ P.j, α l ≤ β l) : IsLayerRegular hG S β P :=
  h.below le_rfl (fun _ _ => subset_rfl) subset_rfl rfl hαβ

/-- The regularity in the layers for the restriction of a pair. -/
theorem IsLayerRegular.restrict {α : ℕ → ℝ} {P : PairData S N} (h : IsLayerRegular hG S α P) {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} (hb : IsBelow P j Ω X) :
    IsLayerRegular hG S α (P.restrict j Ω X) :=
  h.below hb.scale hb.seq hb.set rfl fun _ _ => le_rfl

/-- **The gauge field `1` is regular in the layers** with any nonnegative numbers. -/
theorem isLayerRegular_one {α : ℕ → ℝ} (hα : ∀ l, 0 ≤ α l) {P : PairData S N} (hU : P.U = 1) : IsLayerRegular hG S α P := by
  have hp (R : Set (Site (SequenceAverages.N0 S))) (l : ℕ) : PlaqBoundHS (1 : Config N (SequenceAverages.N0 S)) R (α l * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2) := fun μ ν x _ => by
    have e : plaq (1 : Config N (SequenceAverages.N0 S)) μ ν x = 1 := SmallPlaquettes.plaq_triv μ ν x
    rw [e, Units.val_one, sub_self, SupportCont.hs_zero]
    exact mul_nonneg (hα l) (sq_nonneg _)
  have hJ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : ‖CoreLean.current (aC S) hG (1 : Config N (SequenceAverages.N0 S)) μ x‖ = 0 := norm_eq_zero.2 (congrFun (congrFun (current_one (aC S) hG) μ) x)
  refine ⟨fun _ _ => by rw [hU]; exact G.carrier.one_mem, fun l _ _ => by rw [hU]; exact hp _ l, fun l _ _ μ x _ => ?_, ⟨fun l _ μ ν x _ _ hP => ?_, fun l _ μ x _ _ => ?_⟩⟩
  · rw [hU, hJ]
    exact div_nonneg (hα l) (pow_pos (Lattices.sp_pos S.Lpos l) 3).le
  · rw [hU]
    exact hp _ l μ ν x hP
  · rw [hU, hJ, mul_zero]
    exact hα l

end CoreLean.WilsonLoop

end
