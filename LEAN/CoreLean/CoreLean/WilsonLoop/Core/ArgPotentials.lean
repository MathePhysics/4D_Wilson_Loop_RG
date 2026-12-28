module

public import CoreLean.WilsonLoop.Core.StepPartSystems

@[expose] public section

/-!
# The potentials of a step as functions of the arguments of a boundary term

Core, `prop:step-r-family`, `prop:boundary-potentials-pairs`, and the proof of `thm:step-density` ("The domains and part (iii)"): the potentials `𝐕°(Y; A^{in})` of a step
at a pair are functions of a representative of the pair, of its rotation and boundary field, and of the inner field `A^{in}`.

* `IsArgPotential`: such a function is holomorphic in the parameters of the arguments, continuous in the inner field, bounded, and takes the same value at two
  representatives of related pairs; a gauge transformation which is not `1` is admitted at real arguments only.
* `IsArgPotential.add`, `.sum`, `.const_mul`, `.mono`: sums of such functions.
* `isPot_add_argPotential`: added to potentials in the form of `def:fluctuation-data`(ii), they give potentials of this form.
* `potInvariant_of_argPotential`: the invariance of the potentials of an inner integral.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

variable {N j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ}

variable (hG) in
/-- **A potential which is a function of the arguments** `x` of a boundary term and of the inner field `B` on the bonds of `R` (see the module documentation). The sets
`Y`, `D`, `Rb`, `An` are those of `PotInvariant`, and `f` are the fluctuation fields. -/
structure IsArgPotential (Y D : Finset (Site (SequenceAverages.N0 S))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))) (An : Finset (Site (SequenceAverages.N0 S)))
    (f : ScaleForms N (SequenceAverages.N0 S)) (𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)) (R : Set (Bd S n)) (t : ℝ)
    (V : RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ) (b : ℝ) : Prop where
  holo : ∀ (x₀ : RepArgs N (SequenceAverages.N0 S) j) (O : Set (RepCoords hG (SequenceAverages.N0 S) j)), IsOpen O → x₀.IsBase G → (∀ z ∈ O, x₀.ofCoords z ∈ 𝒟) →
    ∀ B ∈ SmallFd G R t, AnalyticOnNhd ℂ (fun z => V (x₀.ofCoords z) B) O
  cont : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ContinuousOn (V x) (SmallFd G R t)
  norm_le : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ‖V x B‖ ≤ b
  rel : ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
    ∀ u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
      (u = 1 ∨ x.RealPair G (PairConcrete.aC S) Y D Rb ∧ ∀ i μ y, f i μ y ∈ G.lie) →
        (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (f i μ y) = f i μ y) → (∀ y ∈ An, s y = 1) →
          x.Rel (PairConcrete.aC S) Y D Rb u s x' → ∀ B ∈ SmallFd G R t, V x' (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = V x B

namespace IsArgPotential

variable {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {f : ScaleForms N (SequenceAverages.N0 S)} {𝒟 𝒟' : Set (RepArgs N (SequenceAverages.N0 S) j)} {R : Set (Bd S n)} {t : ℝ}
  {V V' : RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ} {b b' : ℝ}

theorem mono (h : IsArgPotential hG Y D Rb An f 𝒟 R t V b) (h𝒟 : 𝒟' ⊆ 𝒟) (hb : b ≤ b') : IsArgPotential hG Y D Rb An f 𝒟' R t V b' where
  holo x₀ O hO h₀ hz := h.holo x₀ O hO h₀ fun z hz' => h𝒟 (hz z hz')
  cont x hx := h.cont x (h𝒟 hx)
  norm_le x hx h1 h2 B hB := (h.norm_le x (h𝒟 hx) h1 h2 B hB).trans hb
  rel x hx x' hx' := h.rel x (h𝒟 hx) x' (h𝒟 hx')

theorem add (h : IsArgPotential hG Y D Rb An f 𝒟 R t V b) (h' : IsArgPotential hG Y D Rb An f 𝒟 R t V' b') :
    IsArgPotential hG Y D Rb An f 𝒟 R t (fun x B => V x B + V' x B) (b + b') where
  holo x₀ O hO h₀ hz B hB z hz' := (h.holo x₀ O hO h₀ hz B hB z hz').fun_add (h'.holo x₀ O hO h₀ hz B hB z hz')
  cont x hx h1 h2 := (h.cont x hx h1 h2).add (h'.cont x hx h1 h2)
  norm_le x hx h1 h2 B hB := (norm_add_le _ _).trans (add_le_add (h.norm_le x hx h1 h2 B hB) (h'.norm_le x hx h1 h2 B hB))
  rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB :=
    congrArg₂ (· + ·) (h.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB) (h'.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB)

theorem const_mul (h : IsArgPotential hG Y D Rb An f 𝒟 R t V b) (c : ℂ) : IsArgPotential hG Y D Rb An f 𝒟 R t (fun x B => c * V x B) (‖c‖ * b) where
  holo x₀ O hO h₀ hz B hB z hz' := analyticAt_const.fun_mul (h.holo x₀ O hO h₀ hz B hB z hz')
  cont x hx h1 h2 := continuousOn_const.mul (h.cont x hx h1 h2)
  norm_le x hx h1 h2 B hB := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.norm_le x hx h1 h2 B hB) (norm_nonneg _))
  rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB := congrArg (c * ·) (h.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB)

variable (hG Y D Rb An f 𝒟 R t) in
theorem zero : IsArgPotential (n := n) hG Y D Rb An f 𝒟 R t (fun _ _ => 0) 0 where
  holo _ _ _ _ _ _ _ := analyticOnNhd_const
  cont _ _ _ _ := continuousOn_const
  norm_le _ _ _ _ _ _ := norm_zero.le
  rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl

theorem sum {ι : Type*} (I : Finset ι) {V : ι → RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ I, IsArgPotential hG Y D Rb An f 𝒟 R t (V i) (b i)) : IsArgPotential hG Y D Rb An f 𝒟 R t (fun x B => ∑ i ∈ I, V i x B) (∑ i ∈ I, b i) := by
  induction I using Finset.induction_on with
  | empty => exact zero hG Y D Rb An f 𝒟 R t
  | insert i I hi ih =>
    have h1 := (h i (Finset.mem_insert_self i I)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi]
    exact h1

end IsArgPotential

variable [NeZero N]

/-- **Potentials which are functions of the arguments, added to potentials in the form of `def:fluctuation-data`(ii)**: the constant `ε₀` becomes `ε₀ + ε₁/E₀`. -/
theorem isPot_add_argPotential {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
    {f : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
    {x₀ : RepArgs N (SequenceAverages.N0 S) j} {O : Set (RepCoords hG (SequenceAverages.N0 S) j)} (hO : IsOpen O) (h₀ : x₀.IsBase G) (hz : ∀ z ∈ O, x₀.ofCoords z ∈ 𝒟)
    {κ E₀ ε₀ ε₁ t : ℝ} (hE : 1 ≤ E₀) (hε₁ : 0 ≤ ε₁) {V₀ : Finset (scaleGrid S n).Idx → RepCoords hG (SequenceAverages.N0 S) j → Fd N S n → ℂ}
    (h : IsPot G Λ Sb O κ E₀ ε₀ t V₀) {V : Finset (scaleGrid S n).Idx → RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ}
    (hV : ∀ Y', Meets Λ Y' → IsArgPotential hG Y D Rb An f 𝒟 (S₀ S n Sb Y') t (V Y') (ε₁ * Real.exp (-(4 / 5) * κ * dn Y'))) :
    IsPot G Λ Sb O κ E₀ (ε₀ + ε₁ / E₀) t fun Y' z B => V₀ Y' z B + V Y' (x₀.ofCoords z) B := by
  have hE0 : 0 < E₀ := one_pos.trans_le hE
  have hmem : ∀ z ∈ O, x₀.ofCoords z ∈ 𝒟 ∧ (x₀.ofCoords z).IsBase G ∧ (x₀.ofCoords z).LieForms G := fun z hz' => ⟨hz z hz', h₀.ofCoords z, RepArgs.lieForms_ofCoords z⟩
  refine ⟨fun Y' hY z hz' => ?_, fun Y' hY B hB => (h.holo Y' hY B hB).fun_add ((hV Y' hY).holo x₀ O hO h₀ hz B hB), fun Y' hY z hz' B hB => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := hmem z hz'
    have : OpensMeasurableSpace (Fd N S n) := opensMeasurable_fd
    have h2 : Measurable ((SmallFd G (S₀ S n Sb Y') t).indicator (V Y' (x₀.ofCoords z))) := by
      rw [← piecewise_eq_indicator]
      exact ((hV Y' hY).cont _ k1 k2 k3).measurable_piecewise continuousOn_const (measurableSet_smallFd hG _ _)
    exact (Set.indicator_add (SmallFd G (S₀ S n Sb Y') t) (V₀ Y' z) (V Y' (x₀.ofCoords z))) ▸ (h.meas Y' hY z hz').add h2
  · obtain ⟨k1, k2, k3⟩ := hmem z hz'
    obtain ⟨Qf, V'', e, hQ, hV''⟩ := h.bd Y' hY z hz' B hB
    refine ⟨Qf, V'' + V Y' (x₀.ofCoords z) B, ?_, fun b b' => (hQ b b').trans ?_, ?_⟩
    · show V₀ Y' z B + _ = _
      rw [e, add_assoc]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hε₁ hE0.le)) (Real.exp_nonneg _)
    · refine ((norm_add_le _ _).trans (add_le_add hV'' ((hV Y' hY).norm_le _ k1 k2 k3 B hB))).trans_eq ?_
      field_simp

variable {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

omit [NeZero N] in
/-- **The invariance of the potentials of an inner integral** which are functions of the arguments. -/
theorem potInvariant_of_argPotential {P : Type*} {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {An : Finset (Site (SequenceAverages.N0 S))} {Sb : Set (Bd S n)} {X : Finset (scaleGrid S (n + 1)).Idx} {t : ℝ}
    {V₀ : ScaleForms N (SequenceAverages.N0 S) → P → RepArgs N (SequenceAverages.N0 S) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}
    (h : ∀ f p Y', (scaleGrid S n).Conn Y' → coarseSet S hj Y' ⊆ X → ∃ b, IsArgPotential hG Y D Rb An f (𝒟 f p) (S₀ S n Sb Y') (5 / 3 * t) (fun x B => V₀ f p x Y' B) b) :
    PotInvariant G hj hmw hC Y D Rb An Sb X t V₀ 𝒟 := fun f p x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 Y' hY hYX B hB => by
  obtain ⟨b, hb⟩ := h f p Y' hY hYX
  exact hb.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB

end CoreLean.WilsonLoop

end
