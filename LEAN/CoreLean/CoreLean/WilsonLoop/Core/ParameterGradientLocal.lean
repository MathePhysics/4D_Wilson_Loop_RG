module

public import CoreLean.RetainedPairGeometry
public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient
public import CoreLean.WilsonLoop.Core.ParameterFamilyTerms
import CoreLean.LAFieldCongrLocal
import CoreLean.LAJLocal
import CoreLean.LAZGeom
import CoreLean.PairQuadraticProbe
import CoreLean.ParamLocJ
import CoreLean.Potentials
import CoreLean.RetainedPotentialFormula
import CoreLean.RetainedTripleSetCubicLocality
import CoreLean.WilsonLoop.Core.FinerGauge
import CoreLean.WilsonLoop.Core.ParameterGradientDivergence
import CoreLean.WilsonLoop.Core.ParameterGradientFormula
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal

/-!
# The gradient of a triple at the interior bonds of `Y(σ)`

The gradient `𝖭` of the potential of a triple and its representation in divergence form are formed
with a configuration and a one-form on the whole lattice.  At an interior bond of `Y(σ)` they read
both in `Y(σ)` only. Thus the link and form hypotheses of the ambient representation suffice on
the bonds of `Y(σ)` alone. The links may lie in the full stabilizer of `𝔤ᶜ`, which contains `Gᶜ`.

## Main statements

* `hessOp_congr_interior`: the Hessian `Δ(𝐔)A` at an interior bond of a set reads `𝐔` and `A` on the
  bonds of the set.
* `ParameterFamilies.gradientForm_congr_interior`: the same for the gradient `𝖭` and the set `Y(σ)`.
* `ParameterFamilies.fderiv_linearise_congr`: the same for the derivatives of the linearising map
  and of its cubic part.
* `ParameterFamilies.isGradientSourceAt_congr_interior`: the same for the representation.
* `ParameterFamilies.isGradientSourceAt_of_mem_lieCStabilizer_of_interior` gives the
  representation for stabilizing links, with `isGradientSourceAt_of_analyticAt_of_interior`
  as the special case of links in `Gᶜ`.

## Implementation notes

The potentials of two quadruples which agree in `Y(σ)` are not equal: the actions are sums over the
whole lattice.  But their difference does not change when the form moves at interior bonds of
`Y(σ)`.  The plaquettes of these bonds lie in `Y(σ)`, and the bonds of `Z(σ)`, which carry the
linearising correction, are among them.  Hence the derivatives at an interior bond agree.

The quadratic part of the averages is defined by a second derivative.  It is local in the form where
that derivative exists, which the statements assume.

## References

* Core `def:hessian`, `lem:hessian`(ii), `def:potential`, `def:operator-triple`,
  `def:local-divergence-form`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkFamilies SequenceOperators
  PairConcrete ConcretePairing RetainedSmallField LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom}
  {W : Set (Site (SequenceAverages.N0 T))} {U U' : Config N (SequenceAverages.N0 T)}
  {A A' B : Form1 N (SequenceAverages.N0 T)}

/-- A plaquette through an interior bond of `W` lies in `W`. -/
private theorem plaqIn_of_contains {μ' ν' : Fin 4} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T)} (hlt : μ' < ν') (hc : Contains μ' ν' y μ x)
    (hI : IsInteriorBond T W μ x) : PlaqIn W μ' ν' y := by
  have swap {y} (h : PlaqIn W ν' μ' y) : PlaqIn W μ' ν' y :=
    ⟨h.1, h.2.2.1, h.2.1, by rw [add_right_comm]; exact h.2.2.2⟩
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact (hI.2 ν' hlt.ne').1
  · simpa only [add_sub_cancel_right] using (hI.2 ν' hlt.ne').2
  · exact swap (by simpa only [add_sub_cancel_right] using (hI.2 μ' hlt.ne).2)
  · exact swap (hI.2 μ' hlt.ne).1

omit [NeZero N] in
/-- The four bonds of a plaquette in `W` are bonds of `W`. -/
private theorem links_eq_of_plaqIn {α : Type*} {f f' : Fin 4 → Site (SequenceAverages.N0 T) → α}
    (hf : ∀ μ, ∀ x ∈ bondsOf W μ, f μ x = f' μ x) {μ ν : Fin 4}
    {y : Site (SequenceAverages.N0 T)} (h : PlaqIn W μ ν y) :
    f μ y = f' μ y ∧ f ν (y + unit _ μ) = f' ν (y + unit _ μ) ∧
      f μ (y + unit _ ν) = f' μ (y + unit _ ν) ∧ f ν y = f' ν y :=
  ⟨hf _ _ ⟨h.1, h.2.1⟩, hf _ _ ⟨h.2.1, h.2.2.2⟩,
    hf _ _ ⟨h.2.2.1, by rw [add_right_comm]; exact h.2.2.2⟩, hf _ _ ⟨h.1, h.2.2.1⟩⟩

/-- **The Hessian at an interior bond of `W` reads the configuration and the form on the bonds of
`W`** (Core `def:hessian`, `lem:hessian`(ii)). -/
theorem hessOp_congr_interior (hG : G.LieInput) (hU : ∀ μ, ∀ x ∈ bondsOf W μ, U μ x = U' μ x)
    (hA : ∀ μ, ∀ x ∈ bondsOf W μ, A μ x = A' μ x) {μ : Fin 4} {x : Site (SequenceAverages.N0 T)}
    (hI : IsInteriorBond T W μ x) :
    hessOp (aC T) hG U A μ x = hessOp (aC T) hG U' A' μ x := by
  have hP : hessOp' (aC T) hG U A μ x = hessOp' (aC T) hG U' A' μ x :=
    hessOp'_local (aC T) hG (aC_ne T) U U' A A' μ x
      (fun _ _ _ hlt hc ↦ links_eq_of_plaqIn hU (plaqIn_of_contains hlt hc hI))
      fun _ _ _ hlt hc ↦ links_eq_of_plaqIn hA (plaqIn_of_contains hlt hc hI)
  have hD {ν : Fin 4} {y} (h : PlaqIn W μ ν y) :
      D1 (aC T) U A ν μ y = D1 (aC T) U' A' ν μ y := by
    obtain ⟨h₁, -, -, h₄⟩ := links_eq_of_plaqIn hU h
    obtain ⟨k₁, k₂, k₃, k₄⟩ := links_eq_of_plaqIn hA h
    simp only [D1, Dfw, h₁, h₄, k₁, k₂, k₃, k₄]
  have hDs : Ds2 (aC T) U (D1 (aC T) U A) μ x = Ds2 (aC T) U' (D1 (aC T) U' A') μ x := by
    refine Ds2_congr_stencil (fun ν hν ↦ ?_) fun ν hν ↦ ⟨hD (hI.2 ν hν).1, hD (hI.2 ν hν).2⟩
    exact (links_eq_of_plaqIn hU (hI.2 ν hν).2).2.2.2
  rw [hessOp, hessOp, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hDs, hP]

/-- The gradient `𝖭₀` at an interior bond reads the configuration and the form in `W`. -/
private theorem N0_congr_interior (hG : G.LieInput)
    (hU : ∀ μ, ∀ x ∈ bondsOf W μ, U μ x = U' μ x) (hA : ∀ μ, ∀ x ∈ bondsOf W μ, A μ x = A' μ x)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hI : IsInteriorBond T W μ x) :
    CoreLean.N0 (aC T) hG U A μ x = CoreLean.N0 (aC T) hG U' A' μ x := by
  have hgrad : gradAction (aC T) hG U A μ x = gradAction (aC T) hG U' A' μ x := by
    rw [gradAction, gradAction, hA μ x hI.1,
      current_congr_interior (S := T) hG (W := W) (fun ν y hy ↦ ?_) hI]
    rw [expMul, expMul, hU ν y hy, hA ν y hy]
  simp only [CoreLean.N0, Pi.sub_apply, hgrad, current_congr_interior hG hU hI,
    hessOp_congr_interior hG hU hA hI]

/-- The pairing with a form supported on the interior bonds of `W` reads the other form there. -/
private theorem pair1_congr_interior {F F' : Form1 N (SequenceAverages.N0 T)}
    (hB : ∀ μ x, ¬ IsInteriorBond T W μ x → B μ x = 0)
    (hF : ∀ μ x, IsInteriorBond T W μ x → F μ x = F' μ x) :
    pair1 (aC T) B F = pair1 (aC T) B F' :=
  pair1_congr_right (aC T) fun μ x hx ↦ hF μ x (not_imp_comm.1 (hB μ x) hx)

omit [NeZero N] in
/-- The difference of the actions of two configurations, moved by two one-forms, does not change
when both forms change by `B` at interior bonds of `W`, if all of them agree in `W`. -/
private theorem action_expMul_sub_eq (hU : ∀ μ, ∀ x ∈ bondsOf W μ, U μ x = U' μ x)
    (hA : ∀ μ, ∀ x ∈ bondsOf W μ, A μ x = A' μ x)
    (hB : ∀ μ x, ¬ IsInteriorBond T W μ x → B μ x = 0) :
    action (expMul (aC T) (A + B) U) - action (expMul (aC T) (A' + B) U') =
      action (expMul (aC T) A U) - action (expMul (aC T) A' U') := by
  simp only [action, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hlt
  swap
  · rfl
  by_cases hP : PlaqIn W μ ν y
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := links_eq_of_plaqIn hU hP
    obtain ⟨k₁, k₂, k₃, k₄⟩ := links_eq_of_plaqIn hA hP
    have h (C : Form1 N (SequenceAverages.N0 T)) :
        actionTerm (expMul (aC T) (A + C) U) μ ν y = actionTerm (expMul (aC T) (A' + C) U') μ ν y :=
      actionTerm_congr _ _ _ _ _ (by simp only [expMul, Pi.add_apply, h₁, k₁])
        (by simp only [expMul, Pi.add_apply, h₂, k₂]) (by simp only [expMul, Pi.add_apply, h₃, k₃])
        (by simp only [expMul, Pi.add_apply, h₄, k₄])
    have h0 := h 0
    rw [add_zero, add_zero] at h0
    rw [h, h0, sub_self, sub_self]
  · have hz {κ z} (hc : Contains μ ν y κ z) : B κ z = 0 :=
      hB κ z fun hI ↦ hP (plaqIn_of_contains hlt hc hI)
    have h (C : Form1 N (SequenceAverages.N0 T)) (V : Config N (SequenceAverages.N0 T)) :
        actionTerm (expMul (aC T) (C + B) V) μ ν y = actionTerm (expMul (aC T) C V) μ ν y :=
      actionTerm_congr _ _ _ _ _ (expMul_add_left C B V (hz (.inl ⟨rfl, .inl rfl⟩)))
        (expMul_add_left C B V (hz (.inr ⟨rfl, .inl rfl⟩)))
        (expMul_add_left C B V (hz (.inl ⟨rfl, .inr rfl⟩)))
        (expMul_add_left C B V (hz (.inr ⟨rfl, .inr rfl⟩)))
    rw [h, h]

/-- The same for the function `𝖵₀` of Core `def:potential`(i). -/
private theorem V0_sub_eq (hG : G.LieInput) (hU : ∀ μ, ∀ x ∈ bondsOf W μ, U μ x = U' μ x)
    (hA : ∀ μ, ∀ x ∈ bondsOf W μ, A μ x = A' μ x) (hAm : ∀ μ x, A μ x ∈ G.lieC)
    (hAm' : ∀ μ x, A' μ x ∈ G.lieC) (hBm : ∀ μ x, B μ x ∈ G.lieC)
    (hB : ∀ μ x, ¬ IsInteriorBond T W μ x → B μ x = 0) :
    CoreLean.V0 (aC T) hG U (A + B) - CoreLean.V0 (aC T) hG U' (A' + B) =
      CoreLean.V0 (aC T) hG U A - CoreLean.V0 (aC T) hG U' A' := by
  have hact := action_expMul_sub_eq hU hA hB
  have hJ := pair1_congr_interior hB fun μ x hI ↦ current_congr_interior hG hU hI
  have hΔ := pair1_congr_interior hB fun μ x hI ↦ hessOp_congr_interior hG hU hA hI
  have hΔB := pair1_congr_interior hB fun μ x hI ↦
    hessOp_congr_interior hG hU (A := B) (fun _ _ _ ↦ rfl) hI
  have hadd (V : Config N (SequenceAverages.N0 T)) {C : Form1 N (SequenceAverages.N0 T)}
      (hC : ∀ μ x, C μ x ∈ G.lieC) :
      pair1 (aC T) (C + B) (hessOp (aC T) hG V (C + B)) =
        pair1 (aC T) C (hessOp (aC T) hG V C) + 2 * pair1 (aC T) B (hessOp (aC T) hG V C) +
          pair1 (aC T) B (hessOp (aC T) hG V B) := by
    have hl : hessOp (aC T) hG V (C + B) = hessOp (aC T) hG V C + hessOp (aC T) hG V B :=
      map_add (hessLin (aC T) hG (aC_ne T) V) C B
    rw [hl, pair1_add_left, pair1_add_right, pair1_add_right,
      pair1_hessOp_symm (aC T) hG (aC_ne T) V hC hBm]
    ring
  simp only [CoreLean.V0, hadd _ hAm, hadd _ hAm', pair1_add_left, hJ, hΔ, hΔB]
  linear_combination hact

namespace ParameterFamilies

variable {hG : G.LieInput} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {X X' : Form1 N (SequenceAverages.N0 T)}

local notation "logU" =>
  (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (V : Matrix (Fin N) (Fin N) ℂ))
local notation "Y" => YSigma (S := T) m n Yc σ
local notation "Zσ" => ZSigma E.hD m n Yc σ

/-- The lift `H(s)` is supported on the bonds of `Z(σ)`, which are interior bonds of `Y(σ)`. -/
private theorem lift_eq_zero (h₃ : 3 ≤ T.mM) (b : retainedTripleSetRows (S := T) Zσ →
      Matrix (Fin N) (Fin N) ℂ) {μ : Fin 4} {x : Site (SequenceAverages.N0 T)}
    (hx : ¬ IsInteriorBond T Y μ x) :
    retainedTripleSetLift hG Zσ (E.operators Yc σ s Φ) b μ x = 0 :=
  space_val_eq_zero hG _ fun h ↦ hx (Z_bond_interior h₃ subset_rfl h)

private theorem lift_mem (b : retainedTripleSetRows (S := T) Zσ → Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    retainedTripleSetLift hG Zσ (E.operators Yc σ s Φ) b μ x ∈ G.lieC :=
  retainedTripleFineSpace_mem_lie hG Zσ
    ((E.operators Yc σ s Φ).H (piFun hG (retainedTripleSetRows Zσ) b)) μ x

/-- The quadratic part of the averages at the rows of `Z(σ)` reads the configuration and the form in
`Y(σ)`, if the averages are twice differentiable at `0` for one of the two configurations. -/
private theorem quadratic_congr (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU U b) 0)
    (hU : ∀ μ, ∀ x ∈ bondsOf Y μ, U μ x = U' μ x) (hA : ∀ μ, ∀ x ∈ bondsOf Y μ, A μ x = A' μ x) :
    retainedTripleSetQuadratic Zσ U A A = retainedTripleSetQuadratic Zσ U' A' A' := by
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := by exact_mod_cast E.two_mul_L_le
  have hn := level_size_all T (by have := T.mM_le; omega)
  have hform : retainedTripleSetQuadratic Zσ U A A = retainedTripleSetQuadratic Zσ U A' A' := by
    funext b
    have h : ∀ e ∈ layerAverageSupport T b.val, A e.2 e.1 = A' e.2 e.1 :=
      fun e he ↦ hA e.2 e.1 (layerAverageSupport_subset_bondsOf (E := E) h₃ hL b he)
    exact C2_congr_support T U b.val hn (h₂ b) A A A' A' h h
  rw [hform]
  refine (retainedTripleSet_averages_congr_on_cubes hn hRM U U'
    (fun y hy i x hx ↦ hU i x ?_) A').2 A'
  exact ⟨tripleSetCube_subset_region h₃ hL hy hx.1, tripleSetCube_subset_region h₃ hL hy hx.2⟩

/-- The potentials of two quadruples at two forms, all of which agree in `Y(σ)`, differ by a number
which does not change when both forms change by `B` at interior bonds of `Y(σ)`. -/
private theorem potential_sub_eq (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU Φ.U b) 0) (hΦ : Φ.EqOn Φ' Y)
    (hJ : ∀ μ x, IsInteriorBond T Y μ x → Φ.J μ x = Φ'.J μ x)
    (hA : ∀ μ, ∀ x ∈ bondsOf Y μ, A μ x = A' μ x) (hAm : ∀ μ x, A μ x ∈ G.lieC)
    (hAm' : ∀ μ x, A' μ x ∈ G.lieC) (hBm : ∀ μ x, B μ x ∈ G.lieC)
    (hB : ∀ μ x, ¬ IsInteriorBond T Y μ x → B μ x = 0) :
    retainedTripleSetPotential hG Zσ Φ.U Φ.J (E.operators Yc σ s Φ) (E.linearise Yc σ s Φ) (A + B) -
        retainedTripleSetPotential hG Zσ Φ'.U Φ'.J (E.operators Yc σ s Φ')
          (E.linearise Yc σ s Φ') (A' + B) =
      CoreLean.V0 (aC T) hG Φ.U A - CoreLean.V0 (aC T) hG Φ'.U A' := by
  have hU : ∀ μ, ∀ x ∈ bondsOf Y μ, Φ.U μ x = Φ'.U μ x := fun μ x hx ↦ (hΦ.2.1 μ x hx.1 hx.2).1
  have hAB : ∀ μ, ∀ x ∈ bondsOf Y μ, (A + B) μ x = (A' + B) μ x := fun μ x hx ↦ by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hA μ x hx]
  have hABm {C : Form1 N (SequenceAverages.N0 T)} (hC : ∀ μ x, C μ x ∈ G.lieC) :
      ∀ μ x, (C + B) μ x ∈ G.lieC := fun μ x ↦ (G.lieCSubmodule hG).add_mem (hC μ x) (hBm μ x)
  unfold retainedTripleSetPotential Vpot
  dsimp only
  rw [← operators_congr hE hΦ, ← linearise_congr hE hL hΦ hAB,
    quadratic_congr (E := E) hE.three_le hL h₂ hU hAB]
  set H := retainedTripleSetLift hG Zσ (E.operators Yc σ s Φ)
  set h := H (E.linearise Yc σ s Φ (A + B))
  have h0 (b) : ∀ μ x, ¬ IsInteriorBond T Y μ x → H b μ x = 0 :=
    fun _ _ hx ↦ lift_eq_zero hE.three_le b hx
  have hm : ∀ μ x, h μ x ∈ G.lieC := lift_mem _
  have h₁ := pair1_congr_interior (h0 (E.linearise Yc σ s Φ (A + B) -
    retainedTripleSetQuadratic Zσ Φ'.U (A' + B) (A' + B))) hJ
  have hΔ := pair1_congr_interior (h0 (E.linearise Yc σ s Φ (A + B))) fun μ x hI ↦
    hessOp_congr_interior hG hU hAB hI
  have hΔh := pair1_congr_interior (h0 (E.linearise Yc σ s Φ (A + B))) fun μ x hI ↦
    hessOp_congr_interior hG hU (A := h) (fun _ _ _ ↦ rfl) hI
  have hV := V0_sub_eq hG hU hA hAm hAm' (B := B - h)
    (fun μ x ↦ (G.lieCSubmodule hG).sub_mem (hBm μ x) (hm μ x))
    (fun μ x hx ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, hB μ x hx, show h μ x = 0 from h0 _ μ x hx, sub_zero])
  rw [← add_sub_assoc, ← add_sub_assoc] at hV
  rw [h₁, pair1_hessOp_symm (aC T) hG (aC_ne T) Φ.U (hABm hAm) hm,
    pair1_hessOp_symm (aC T) hG (aC_ne T) Φ'.U (hABm hAm') hm, hΔ, hΔh]
  linear_combination hV

/-- The derivative of the potential along a line of forms with values in `𝔤ᶜ`. -/
private theorem hasDerivAt_potential_ray {Θ : Quad T N}
    {a : lieForms (n := SequenceAverages.N0 T) hG}
    (h : AnalyticAt ℂ (E.linearise Yc σ s Θ) a.val)
    (b : lieForms (n := SequenceAverages.N0 T) hG) :
    HasDerivAt (fun t : ℂ ↦ retainedTripleSetPotential hG Zσ Θ.U Θ.J (E.operators Yc σ s Θ)
        (E.linearise Yc σ s Θ) (a + t • b).val)
      (fderiv ℂ (fun V : lieForms (n := SequenceAverages.N0 T) hG ↦ retainedTripleSetPotential hG Zσ
        Θ.U Θ.J (E.operators Yc σ s Θ) (E.linearise Yc σ s Θ) V.val) a b) 0 := by
  have hΨ := retainedTripleSet_potential_analytic hG Zσ Θ.U Θ.J
    (E.operators Yc σ s Θ) (E.linearise Yc σ s Θ) a h
  have hr : HasDerivAt (fun t : ℂ ↦ a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const b).const_add a
  exact hΨ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)

omit [NeZero N] in
/-- On the bonds of `Y(σ)` the projections to `𝔤ᶜ` of two forms which agree there agree. -/
private theorem projection_congr (hXX : ∀ μ, ∀ x ∈ bondsOf Y μ, X μ x = X' μ x) :
    ∀ μ, ∀ x ∈ bondsOf Y μ,
      (retainedLieProjection hG X).val μ x = (retainedLieProjection hG X').val μ x := by
  intro μ x hx
  rw [retainedLieProjection_apply, retainedLieProjection_apply, hXX μ x hx]

/-- **The gradient `𝖭` at an interior bond of `Y(σ)` reads the quadruple and the form in `Y(σ)`**
(Core `def:operator-triple`, `def:potential`(iii)), where the linearising map is analytic.  The
second entries `𝐉` are asked to agree at the interior bonds only, and the averages at the rows of
`Z(σ)` to be twice differentiable at `0` for the first configuration. -/
theorem gradientForm_congr_interior (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU Φ.U b) 0) (hΦ : Φ.EqOn Φ' Y)
    (hJ : ∀ μ x, IsInteriorBond T Y μ x → Φ.J μ x = Φ'.J μ x)
    (hXX : ∀ μ, ∀ x ∈ bondsOf Y μ, X μ x = X' μ x)
    (hD : AnalyticAt ℂ (E.linearise Yc σ s Φ) (retainedLieProjection hG X).val)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hI : IsInteriorBond T Y μ x) :
    E.gradientForm Yc σ s Φ X μ x = E.gradientForm Yc σ s Φ' X' μ x := by
  have hP := projection_congr (hG := hG) hXX
  have hD' : AnalyticAt ℂ (E.linearise Yc σ s Φ') (retainedLieProjection hG X').val :=
    analyticAt_linearise_congr hE hL ⟨fun y hy ↦ (hΦ.1 y hy).symm,
      fun ν y h h' ↦ ⟨(hΦ.2.1 ν y h h').1.symm, (hΦ.2.1 ν y h h').2.symm⟩,
      fun ν κ y h₁ h₂ h₃ h₄ ↦ (hΦ.2.2 ν κ y h₁ h₂ h₃ h₄).symm⟩ (fun ν y hy ↦ (hP ν y hy).symm) hD
  unfold gradientForm retainedPotentialGradient gradRep
  refine congrArg (fun ℓ ↦ (aC T ^ 4)⁻¹ • ((trEquiv hG).symm ℓ : Matrix (Fin N) (Fin N) ℂ)) ?_
  refine LinearMap.ext fun z ↦ ?_
  let b : lieForms (n := SequenceAverages.N0 T) hG :=
    ⟨_, single1_mem hG μ x ((GaugeGroup.mem_lieCSubmodule hG).1 z.2)⟩
  change fderiv ℂ _ _ (retainedLieProjection hG b.val) =
    fderiv ℂ _ _ (retainedLieProjection hG b.val)
  rw [retainedLieProjection_self hG b]
  refine sub_eq_zero.1
    (((hasDerivAt_potential_ray hD b).sub (hasDerivAt_potential_ray hD' b)).unique ?_)
  refine (hasDerivAt_const (0 : ℂ)
    (CoreLean.V0 (aC T) hG Φ.U (retainedLieProjection hG X).val -
      CoreLean.V0 (aC T) hG Φ'.U (retainedLieProjection hG X').val)).congr_of_eventuallyEq
        (.of_forall fun t ↦ ?_)
  refine potential_sub_eq hE hL h₂ hΦ hJ hP (retainedLieProjection hG X).2
    (retainedLieProjection hG X').2 (t • b).2 fun ν y hy ↦ ?_
  change t • single1 μ x (z : Matrix (Fin N) (Fin N) ℂ) ν y = 0
  rw [single1_apply, ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hy hI), smul_zero]

/-- The transpose `(H d)ᵀ` reads a form at the interior bonds of `Y(σ)`. -/
private theorem liftTranspose_congr (h₃ : 3 ≤ T.mM) (d : Form1 N (SequenceAverages.N0 T) →L[ℂ]
      (retainedTripleSetRows (S := T) Zσ → Matrix (Fin N) (Fin N) ℂ))
    {F F' : Form1 N (SequenceAverages.N0 T)}
    (hF : ∀ μ x, IsInteriorBond T Y μ x → F μ x = F' μ x) :
    E.liftTranspose Yc σ s Φ d F = E.liftTranspose Yc σ s Φ d F' := by
  refine sub_eq_zero.mp ((pairForm1_nondegenerate (a0_pos T)).2 _ fun B ↦ ?_)
  rw [map_sub, liftTranspose_pair, liftTranspose_pair, pairForm1_apply, pairForm1_apply,
    sub_eq_zero]
  exact pair1_congr_interior (fun μ x hx ↦ lift_eq_zero h₃ _ hx) hF

/-- Two maps which differ by a translation have the same derivatives at corresponding points. -/
private theorem fderiv_eq_of_translate {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : V → F} {v w : V}
    (h : ∀ u, f u = g (u + (w - v))) : fderiv ℂ f v = fderiv ℂ g w := by
  rw [funext h, fderiv_comp_add_right, add_sub_cancel]

/-- **The derivatives of the linearising map and of its cubic part read the quadruple and the form
in `Y(σ)`** (Core `def:operator-triple`; Supplement `prop:two-run-gradients`), if the averages at
the rows of `Z(σ)` are twice differentiable at `0` for the first configuration. -/
theorem fderiv_linearise_congr (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU Φ.U b) 0) (hΦ : Φ.EqOn Φ' Y)
    (hXX : ∀ μ, ∀ x ∈ bondsOf Y μ, X μ x = X' μ x) :
    fderiv ℂ (E.linearise Yc σ s Φ) X = fderiv ℂ (E.linearise Yc σ s Φ') X' ∧
      fderiv ℂ (fun V ↦ E.linearise Yc σ s Φ V - retainedTripleSetQuadratic Zσ Φ.U
          (retainedLieProjection hG V).val (retainedLieProjection hG V).val) X =
        fderiv ℂ (fun V ↦ E.linearise Yc σ s Φ' V - retainedTripleSetQuadratic Zσ Φ'.U
          (retainedLieProjection hG V).val (retainedLieProjection hG V).val) X' := by
  have hshift (V : Form1 N (SequenceAverages.N0 T)) :
      ∀ μ, ∀ x ∈ bondsOf Y μ, V μ x = (V + (X' - X)) μ x := fun μ x hx ↦ by
    rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, hXX μ x hx, sub_self, add_zero]
  exact ⟨fderiv_eq_of_translate fun V ↦ linearise_congr hE hL hΦ (hshift V),
    fderiv_eq_of_translate fun V ↦ congrArg₂ (· - ·) (linearise_congr hE hL hΦ (hshift V))
      (quadratic_congr hE.three_le hL h₂ (fun μ x hx ↦ (hΦ.2.1 μ x hx.1 hx.2).1)
        (projection_congr (hshift V)))⟩

/-- **The representation of the gradient in divergence form at an interior bond of `Y(σ)` reads the
quadruple and the form in `Y(σ)`** (Supplement `prop:two-run-gradients`,
`eq:gradient-representation`), where the linearising map is analytic. -/
theorem isGradientSourceAt_congr_interior (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU Φ.U b) 0) (hΦ : Φ.EqOn Φ' Y)
    (hJ : ∀ μ x, IsInteriorBond T Y μ x → Φ.J μ x = Φ'.J μ x)
    (hXX : ∀ μ, ∀ x ∈ bondsOf Y μ, X μ x = X' μ x)
    (hD : AnalyticAt ℂ (E.linearise Yc σ s Φ) (retainedLieProjection hG X).val)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hI : IsInteriorBond T Y μ x) :
    E.IsGradientSourceAt Yc σ s Φ X μ x ↔ E.IsGradientSourceAt Yc σ s Φ' X' μ x := by
  have hU : ∀ μ, ∀ x ∈ bondsOf Y μ, Φ.U μ x = Φ'.U μ x := fun μ x hx ↦ (hΦ.2.1 μ x hx.1 hx.2).1
  obtain ⟨hlin, hlin₃⟩ := fderiv_linearise_congr (s := s) hE hL h₂ hΦ hXX
  have hop (d F) : E.liftTranspose Yc σ s Φ d F = E.liftTranspose Yc σ s Φ' d F := by
    rw [liftTranspose, liftTranspose, operators_congr hE hΦ]
  have hA : ∀ μ, ∀ x ∈ bondsOf Y μ, E.unshift Yc σ s Φ X μ x = E.unshift Yc σ s Φ' X' μ x :=
    fun μ x hx ↦ by
      rw [unshift, unshift, operators_congr hE hΦ, linearise_congr hE hL hΦ hXX, Pi.sub_apply,
        Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hXX μ x hx]
  have hN {ν y} (h : IsInteriorBond T Y ν y) := N0_congr_interior hG hU hA h
  have hsum : ∀ ν y, IsInteriorBond T Y ν y →
      (CoreLean.N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ X) +
          hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ X)) ν y =
        (CoreLean.N0 (aC T) hG Φ'.U (E.unshift Yc σ s Φ' X') +
          hessOp (aC T) hG Φ'.U (E.unshift Yc σ s Φ' X')) ν y :=
    fun ν y h ↦ congrArg₂ (· + ·) (hN h) (hessOp_congr_interior hG hU hA h)
  have hΔH : hessOp (aC T) hG Φ.U ((E.operators Yc σ s Φ).H (E.linearise Yc σ s Φ X)).val μ x =
      hessOp (aC T) hG Φ'.U ((E.operators Yc σ s Φ').H (E.linearise Yc σ s Φ' X')).val μ x := by
    rw [operators_congr hE hΦ, linearise_congr hE hL hΦ hXX]
    exact hessOp_congr_interior hG hU (fun _ _ _ ↦ rfl) hI
  rw [isGradientSourceAt_iff, isGradientSourceAt_iff,
    gradientForm_congr_interior hE hL h₂ hΦ hJ hXX hD hI, hop, hop, hlin, hlin₃,
    liftTranspose_congr hE.three_le _ hJ, liftTranspose_congr hE.three_le _ hsum]
  simp only [Pi.sub_apply, hN hI, hΔH]

/-- Supplement `prop:two-run-gradients`, `eq:gradient-representation` at interior bonds.
Only on bonds of `Y(σ)` must the links stabilize `𝔤ᶜ` and the form take values in `𝔤ᶜ`.
Analyticity at the projected form is assumed here (expected from `lem:two-run-linearising`),
as is twice differentiability at zero of the averages at rows of `Z(σ)` (expected from
Core `prop:parameter-field`). -/
theorem isGradientSourceAt_of_mem_lieCStabilizer_of_interior (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU Φ.U b) 0)
    (hU : ∀ μ, ∀ x ∈ bondsOf Y μ, Φ.U μ x ∈ G.lieCStabilizer)
    (hX : ∀ μ, ∀ x ∈ bondsOf Y μ, X μ x ∈ G.lieC)
    (hD : AnalyticAt ℂ (E.linearise Yc σ s Φ) (retainedLieProjection hG X).val)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hI : IsInteriorBond T Y μ x) :
    E.IsGradientSourceAt Yc σ s Φ X μ x := by
  classical
  let Φ' : Quad T N := ⟨fun ν y ↦ if y ∈ bondsOf Y ν then Φ.U ν y else 1, Φ.K, Φ.ψ, Φ.p⟩
  have hV : ∀ ν, ∀ y ∈ bondsOf Y ν, Φ'.U ν y = Φ.U ν y := fun ν y hy ↦ ite_eq_left hy
  have hP : ∀ ν, ∀ y ∈ bondsOf Y ν, (retainedLieProjection hG X).val ν y = X ν y := fun ν y hy ↦ by
    rw [retainedLieProjection_apply]
    exact RelativeAverage.piProj_self hG (hX ν y hy)
  have hΦ : Φ.EqOn Φ' Y := ⟨fun _ _ ↦ rfl, fun ν y hy hy' ↦ ⟨(hV ν y ⟨hy, hy'⟩).symm, rfl⟩,
    fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hΦ' : Φ'.EqOn Φ Y := ⟨fun _ _ ↦ rfl, fun ν y hy hy' ↦ ⟨hV ν y ⟨hy, hy'⟩, rfl⟩,
    fun _ _ _ _ _ _ _ ↦ rfl⟩
  refine (isGradientSourceAt_congr_interior hE hL h₂ hΦ (fun ν y hy ↦ ?_)
    (fun ν y hy ↦ (hP ν y hy).symm) hD hI).2 ?_
  · exact quadJ_congr_interior (Φ := Φ') (Φ' := Φ) hy
      (fun κ z hz hz' ↦ (hV κ z ⟨hz, hz'⟩).symm) rfl rfl rfl
  · refine E.isGradientSourceAt_of_mem_lieCStabilizer Yc σ s Φ' _ (fun ν y ↦ ?_)
      (retainedLieProjection hG X).2
      (analyticAt_linearise_congr hE hL hΦ' (fun _ _ _ ↦ rfl) hD) μ x
    change (if y ∈ bondsOf Y ν then Φ.U ν y else 1) ∈ G.lieCStabilizer
    split_ifs with hy
    exacts [hU ν y hy, one_mem _]

/-- Supplement `eq:gradient-representation` at interior bonds for links in `Gᶜ` on
`Y(σ)`, under the same analyticity and row differentiability assumptions as
`isGradientSourceAt_of_mem_lieCStabilizer_of_interior`. -/
theorem isGradientSourceAt_of_analyticAt_of_interior (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (h₂ : ∀ b : retainedTripleSetRows (S := T) Zσ,
      ContDiffAt ℂ 2 (remMap T (fun _ ↦ True) logU Φ.U b) 0)
    (hU : ∀ μ, ∀ x ∈ bondsOf Y μ, Φ.U μ x ∈ G.complexified)
    (hX : ∀ μ, ∀ x ∈ bondsOf Y μ, X μ x ∈ G.lieC)
    (hD : AnalyticAt ℂ (E.linearise Yc σ s Φ) (retainedLieProjection hG X).val)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hI : IsInteriorBond T Y μ x) :
    E.IsGradientSourceAt Yc σ s Φ X μ x :=
  isGradientSourceAt_of_mem_lieCStabilizer_of_interior hE hL h₂
    (fun μ x hx ↦ GaugeGroup.complexified_le_lieCStabilizer hG (hU μ x hx)) hX hD hI

end ParameterFamilies

end CoreLean.WilsonLoop
