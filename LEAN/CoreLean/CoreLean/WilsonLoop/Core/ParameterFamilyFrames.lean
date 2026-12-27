module

public import CoreLean.LACritQuad
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields

/-!
# The functions with parameters at a pair which is given by a frame

Core `def:chain-fields` forms the second and the third field of the chain in the frames of their
pairs: `𝓗°(s; 𝔟)` at a pair which is the transform by `k` of a pair `Φ` stands for
`Ad_k 𝓗°(s; Ad_k⁻¹ 𝔟)` formed at `Φ`, since the local domains of `prop:parameter-field` are formed
in the gauge of the frame.  This file defines these functions and proves that they do not depend on
the frame, but on the transformed pair only, and on it only on the set `Y(σ)` of the cubes with a
parameter and of the centre.

## Main definitions

* `ParameterFamilies.framedField`: `Ad_k 𝓗°(s; Ad_k⁻¹ 𝔟)` at the quadruple `Φ`.
* `ParameterFamilies.framedSourceSolution`: `Ad_k 𝓗_𝔧'(s; Ad_k⁻¹ 𝔟)` with `𝔧' = Ad_k⁻¹ 𝔧`.
* `ParameterFamilies.AreFramesOn`: two frames `(Φ, k)`, `(Φ', k')` of one pair on a set of sites,
  with a bounded transition.

## Main statements

* `ParameterFamilies.framedField_eq`, `ParameterFamilies.framedSourceSolution_eq`: the functions
  formed in two frames of one pair on `Y(σ)` are equal, if both quadruples are admissible.
* `ParameterFamilies.framedField_one`: with the trivial frame the function is `𝓗°(s; 𝔟)`.

## Implementation notes

* The equality of the transformed pairs is that of quadruples (`Quad.EqOn`): the pairs of
  `prop:parameter-field` are given in divergence form `𝐉 = D^*K + Dψ + p`.
* The two frames may differ off `Y(σ)`, where no pair is given in the Core; so the transition is
  extended by one.

## References

* Core `def:chain-fields`, `eq:chain-fields`, `prop:parameter-field`(iv), (vi), (vii),
  `def:chain-entries`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Defs

variable (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
  (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
  (k : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The function `𝓗°(s; 𝔟)` at the transform of `Φ` by `k`** (Core `def:chain-fields`):
`Ad_k 𝓗°(s; Ad_k⁻¹ 𝔟)`, formed at the quadruple `Φ` of the frame. -/
def framedField (𝔟 : LBond T → Mat) : Form1 N (SequenceAverages.N0 T) :=
  AdF1 k (E.field Yc σ s Φ (gaugeRow k⁻¹ 𝔟))

/-- **The function `𝓗_𝔧(s; 𝔟)` at the transform of `Φ` by `k`** (Core `def:chain-fields`): the
transform by `k` of the function formed at the quadruple `Φ` of the frame, "with the transformed
constraint field and source". -/
def framedSourceSolution (𝔧 : Form1 N (SequenceAverages.N0 T)) (𝔟 : LBond T → Mat) :
    Form1 N (SequenceAverages.N0 T) :=
  AdF1 k (E.sourceSolution Yc σ s Φ (AdF1 k⁻¹ 𝔧) (gaugeRow k⁻¹ 𝔟)).val

end Defs

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔧 𝔧' : Form1 N (SequenceAverages.N0 T)} {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ}

/-- With the trivial frame the function is `𝓗°(s; 𝔟)`. -/
theorem framedField_one : E.framedField Yc σ s Φ 1 𝔟 = E.field Yc σ s Φ 𝔟 := by
  have h : gaugeRow (1 : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ 𝔟 = 𝔟 :=
    funext fun c ↦ by rw [gaugeRow, inv_one, Pi.one_apply, Ad_one]
  funext μ x
  rw [framedField, h]
  exact Ad_one _

/-- The function in a frame vanishes off `Y(σ)` (Core `prop:parameter-field`(iii)). -/
theorem framedField_apply_eq_zero {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∉ region T m n Yc σ) (μ : Fin 4) : E.framedField Yc σ s Φ k 𝔟 μ x = 0 := by
  change Ad (k x) (E.field Yc σ s Φ _ μ x) = 0
  rw [field_apply_eq_zero hx, Ad, mul_zero, zero_mul]

/-- The function with a source in a frame vanishes off `Y(σ)` (Core `prop:parameter-field`(iii)). -/
theorem framedSourceSolution_apply_eq_zero {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∉ region T m n Yc σ) (μ : Fin 4) :
    E.framedSourceSolution Yc σ s Φ k 𝔧 𝔟 μ x = 0 := by
  change Ad (k x) ((E.sourceSolution Yc σ s Φ _ _).val μ x) = 0
  rw [sourceSolution_apply_eq_zero hx, Ad, mul_zero, zero_mul]

variable (G) in
/-- **Two frames of one pair on a set `Y` of sites** (Core `def:chain-entries`(i), at a pair in
divergence form): the transforms of `Φ` by `k` and of `Φ'` by `k'` agree on `Y`, and the transition
`k'⁻¹k` has values in `Gᶜ` there, with the bound `‖Ad‖ ≤ 16` of `prop:parameter-field`(vi). -/
structure AreFramesOn (Y : Set (Site (SequenceAverages.N0 T))) (Φ : Quad T N)
    (k : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Φ' : Quad T N)
    (k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- The transformed quadruples agree. -/
  eqOn : (Φ.gauge k).EqOn (Φ'.gauge k') Y
  /-- The transition has values in `Gᶜ`. -/
  mem_complexified : ∀ x ∈ Y, (k' x)⁻¹ * k x ∈ G.complexified
  /-- The transition is bounded. -/
  norm_Ad_le : ∀ x ∈ Y, ∀ X : Mat, ‖Ad ((k' x)⁻¹ * k x) X‖ ≤ 16 * ‖X‖

namespace AreFramesOn

variable {Y : Set (Site (SequenceAverages.N0 T))}

open Classical in
/-- The transition `k'⁻¹k` on `Y`, extended by one. -/
private def transition (Y : Set (Site (SequenceAverages.N0 T)))
    (k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  fun x ↦ if x ∈ Y then (k' x)⁻¹ * k x else 1

omit [NeZero N] in
private theorem transition_apply {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Y) :
    transition Y k k' x = (k' x)⁻¹ * k x :=
  ite_eq_left hx

omit [NeZero N] in
private theorem transition_mem (h : AreFramesOn G Y Φ k Φ' k') (x : Site (SequenceAverages.N0 T)) :
    transition Y k k' x ∈ G.complexified := by
  unfold transition
  split_ifs with hx
  exacts [h.mem_complexified x hx, G.complexified.one_mem]

omit [NeZero N] in
private theorem norm_Ad_transition_le (h : AreFramesOn G Y Φ k Φ' k')
    (x : Site (SequenceAverages.N0 T)) (X : Mat) : ‖Ad (transition Y k k' x) X‖ ≤ 16 * ‖X‖ := by
  unfold transition
  split_ifs with hx
  · exact h.norm_Ad_le x hx X
  · rw [Ad_one]
    linarith [norm_nonneg X]

omit [NeZero N] in
private theorem Ad_transition {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Y) {X X' : Mat}
    (h : Ad (k x) X = Ad (k' x) X') : Ad (transition Y k k' x) X = X' := by
  rw [transition_apply hx, Ad_mul, h, Ad_inv_Ad]

omit [NeZero N] in
/-- The transition carries the first quadruple to the second one on `Y`. -/
private theorem gauge_transition (h : AreFramesOn G Y Φ k Φ' k') :
    (Φ.gauge (transition Y k k')).EqOn Φ' Y := by
  obtain ⟨h₁, h₂, h₃⟩ := h.eqOn
  refine ⟨fun x hx ↦ Ad_transition hx (h₁ x hx), fun μ x hx hx' ↦
    ⟨?_, Ad_transition hx (h₂ μ x hx hx').2⟩,
    fun μ ν x hx hμ hν hμν ↦ Ad_transition hx (h₃ μ ν x hx hμ hν hμν)⟩
  have hU : k x * Φ.U μ x * (k (x + unit _ μ))⁻¹ = k' x * Φ'.U μ x * (k' (x + unit _ μ))⁻¹ :=
    (h₂ μ x hx hx').1
  change transition Y k k' x * Φ.U μ x * (transition Y k k' (x + unit _ μ))⁻¹ = Φ'.U μ x
  rw [transition_apply hx, transition_apply hx']
  calc (k' x)⁻¹ * k x * Φ.U μ x * ((k' (x + unit _ μ))⁻¹ * k (x + unit _ μ))⁻¹
      = (k' x)⁻¹ * (k x * Φ.U μ x * (k (x + unit _ μ))⁻¹) * k' (x + unit _ μ) := by group
    _ = Φ'.U μ x := by rw [hU]; group

omit [NeZero N] in
/-- The data in the two frames are transforms by the transition, at the bonds which begin in `Y`. -/
private theorem gaugeRow_transition {c : LBond T}
    (hc : BlockFormDirichlet.LayerBump.initialFine T c ∈ Y) (hb : 𝔟 c = 𝔟' c) :
    gaugeRow (transition Y k k') (gaugeRow k⁻¹ 𝔟) c = gaugeRow k'⁻¹ 𝔟' c := by
  refine Ad_transition (k := k) (k' := k') hc ?_
  change Ad (k _) (Ad (k _)⁻¹ (𝔟 c)) = Ad (k' _) (Ad (k' _)⁻¹ (𝔟' c))
  rw [← Ad_mul, ← Ad_mul, mul_inv_cancel, mul_inv_cancel, hb]

omit [NeZero N] in
/-- The transform to the frame `k'` and by `k'` of a form which vanishes off `Y`. -/
private theorem AdF1_transition {A : Form1 N (SequenceAverages.N0 T)}
    (hA : ∀ x ∉ Y, ∀ μ, A μ x = 0) : AdF1 k' (AdF1 (transition Y k k') A) = AdF1 k A := by
  funext μ x
  change Ad (k' x) (Ad (transition Y k k' x) (A μ x)) = Ad (k x) (A μ x)
  by_cases hx : x ∈ Y
  · rw [transition_apply hx, ← Ad_mul, mul_inv_cancel_left]
  · rw [hA x hx μ]
    simp only [Ad, mul_zero, zero_mul]

end AreFramesOn

open AreFramesOn

private theorem initialFine_mem {c : LBond T} (hc : c.val.2.1 ∈ region T m n Yc σ) :
    BlockFormDirichlet.LayerBump.initialFine T c ∈ YSigma (S := T) m n Yc σ := by
  change T.ef _ ∈ region T m n Yc σ
  rwa [BlockFormDirichlet.LayerBump.ef_initialFine]

private theorem isDefinedAt_transition (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : AreFramesOn G (YSigma (S := T) m n Yc σ) Φ k Φ' k') :
    E.IsDefinedAt Yc σ s (Φ.gauge (transition (YSigma (S := T) m n Yc σ) k k')) :=
  h.gauge hF.transition_mem (admissible_QXT_eqOn _ _ _ _ _ _ h'.adm hF.gauge_transition)

/-- **The field `𝓗°` in a frame depends on the pair on `Y(σ)` only, and not on the frame** (Core
`def:chain-fields` with `prop:parameter-field`(iv), (vi)): it is the same for two frames of one
pair on `Y(σ)`, for the same parameters on `σ` and the same data at the bonds which begin there. -/
theorem framedField_eq (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : AreFramesOn G (YSigma (S := T) m n Yc σ) Φ k Φ' k') (hs : ∀ c ∈ σ, s c = s' c)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallData Yc σ 16 (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallData Yc σ 1 (gaugeRow k'⁻¹ 𝔟')) :
    E.framedField Yc σ s Φ k 𝔟 = E.framedField Yc σ s' Φ' k' 𝔟' := by
  have hg := isDefinedAt_transition h h' hF
  rw [framedField, framedField, ← field_congr hg h' hF.gauge_transition hs
    (h𝔟.gauge hF.transition_mem hF.norm_Ad_transition_le) h𝔟'
    fun c hc ↦ gaugeRow_transition (initialFine_mem hc) (hbb c hc),
    field_gauge h hg hF.transition_mem hF.norm_Ad_transition_le h𝔟]
  exact (AdF1_transition fun x hx μ ↦ field_apply_eq_zero hx μ).symm

/-- **The field `𝓗_𝔧` in a frame depends on the pair on `Y(σ)` only, and not on the frame** (Core
`def:chain-fields` with `prop:parameter-field`(iv), (vii)): it is the same for two frames of one
pair on `Y(σ)`, for the same parameters on `σ` and the same data and source there. -/
theorem framedSourceSolution_eq (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : AreFramesOn G (YSigma (S := T) m n Yc σ) Φ k Φ' k') (hs : ∀ c ∈ σ, s c = s' c)
    (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 (AdF1 k⁻¹ 𝔧) (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')) :
    E.framedSourceSolution Yc σ s Φ k 𝔧 𝔟 = E.framedSourceSolution Yc σ s' Φ' k' 𝔧' 𝔟' := by
  have hg := isDefinedAt_transition h h' hF
  rw [framedSourceSolution, framedSourceSolution,
    ← sourceSolution_congr hg h' hF.gauge_transition hs ?_
      (h𝔟.gauge h hg hF.transition_mem hF.norm_Ad_transition_le) h𝔟'
      fun c hc ↦ gaugeRow_transition (initialFine_mem hc) (hbb c hc),
    sourceSolution_gauge h hg hF.transition_mem hF.norm_Ad_transition_le h𝔟]
  · exact (AdF1_transition fun x hx μ ↦ sourceSolution_apply_eq_zero hx μ).symm
  · intro μ x hx
    refine Ad_transition (k := k) (k' := k') hx ?_
    change Ad (k x) (Ad (k x)⁻¹ (𝔧 μ x)) = Ad (k' x) (Ad (k' x)⁻¹ (𝔧' μ x))
    rw [← Ad_mul, ← Ad_mul, mul_inv_cancel, mul_inv_cancel, hj μ x hx]

end CoreLean.WilsonLoop.ParameterFamilies
