module

public import CoreLean.DT4b
public import CoreLean.ParamFieldP
public import CoreLean.ParamFieldQ

@[expose] public section

/-!
# `prop:parameter-field`(vi): the covariance of the maps of a triple

For a triple `op'` at `V^u` conjugated to the triple `op` at `V` (`H'(Ad_uν) = Ad_uHν`), and the averages of `V` and of
`V^u` in their charts at the rows: the lift (`tripleSetLift_gauge`), the quadratic average on the rows
(`tripleSetQuadratic_gauge`), the operator `Δ^{(2)}` (`tripleSetQuadOp_gauge`), the potential at linearising steps
related by `D'(Ad_uA) = Ad_uD(A)` (`tripleSetPotential_gauge`, with `V₀`, `Δ(𝐔)` and the pairing), and its supported
trace gradient (`tripleSetGradient_gauge`) are covariant.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The pairing `pair1` is invariant under `Ad_u`. -/
theorem pair1_AdF1_site (u : Site (SequenceAverages.N0 S) → GLN) (A B : Forms) :
    pair1 (aC S) (AdF1 u A) (AdF1 u B) = pair1 (aC S) A B := by
  rw [← pairForm1_apply, ← pairForm1_apply, pairForm1_AdF1_site]

omit [NeZero N] in
theorem rowAd_sub (Z : Set Torus) (u : Site (SequenceAverages.N0 S) → GLN)
    (ν ν' : retainedTripleSetRows (S := S) Z → Mat) : rowAd Z u (ν - ν') = rowAd Z u ν - rowAd Z u ν' := by
  funext c; simp only [rowAd, Pi.sub_apply, Ad_sub]

/-- **The lift is covariant.** -/
theorem tripleSetLift_gauge (hG : G.LieInput) (Z : Set Torus) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) {op op' : RetainedTripleSetOperators (S := S) hG Z}
    (hH : ∀ ν, (op'.H (rowAd Z u ν)).val = AdF1 u (op.H ν).val) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleSetLift hG Z op' (rowAd Z u ν) = AdF1 u (retainedTripleSetLift hG Z op ν) := by
  have hp : piFun hG (retainedTripleSetRows (S := S) Z) (rowAd Z u ν) =
      rowAd Z u (piFun hG (retainedTripleSetRows (S := S) Z) ν) := by
    funext c
    exact proj_Ad hG (hu _) _
  show (op'.H (piFun hG (retainedTripleSetRows (S := S) Z) (rowAd Z u ν))).val =
    AdF1 u (op.H (piFun hG (retainedTripleSetRows (S := S) Z) ν)).val
  rw [hp, hH]

/-- **The quadratic average on the rows is covariant** in the charts of `V` and of `V^u`. -/
theorem tripleSetQuadratic_gauge (Z : Set Torus) (V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k V c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    (A B : Forms) :
    retainedTripleSetQuadratic Z (V.gauge u) (AdF1 u A) (AdF1 u B) =
      rowAd Z u (retainedTripleSetQuadratic Z V A B) := by
  funext c
  show C2 S (fun _ => True) logM (V.gauge u) (AdF1 u A) (AdF1 u B) c.val =
    Ad (u (BlockFormDirichlet.LayerBump.initialFine S c.val)) (C2 S (fun _ => True) logM V A B c.val)
  rw [C2_gauge_chart V u hn c.val (hQ c).1 (hQ c).2 A B, CoreLean.WalkFamilies.uC_initialFine]

/-- The bilinear form of `Δ^{(2)}` of a triple: `(A, A') ↦ 2⟨H R 𝖢^{(2)}(A, A'), 𝐉⟩`. -/
def tripleSetQuadBilin (hG : G.LieInput) (Z : Set Torus) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (op : RetainedTripleSetOperators (S := S) hG Z) : LinearMap.BilinForm ℂ Forms :=
  (2 : ℂ) • ((C2 S (fun _ => True) logM V).compr₂
    ((pairForm1 (aC S)).flip J ∘ₗ retainedTripleSetLift hG Z op ∘ₗ
      (LinearMap.pi fun c : retainedTripleSetRows (S := S) Z => LinearMap.proj c.val)))

theorem tripleSetQuadOp_eq (hG : G.LieInput) (Z : Set Torus) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (op : RetainedTripleSetOperators (S := S) hG Z) :
    retainedTripleSetQuadraticOperator hG Z V J op =
      symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) (tripleSetQuadBilin hG Z V J op) := rfl

theorem tripleSetQuadBilin_apply (hG : G.LieInput) (Z : Set Torus) (V : Config N (SequenceAverages.N0 S))
    (J : Forms) (op : RetainedTripleSetOperators (S := S) hG Z) (x y : Forms) :
    tripleSetQuadBilin hG Z V J op x y =
      (2 : ℂ) * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V x y)) J := rfl

/-- **`Δ^{(2)}` of a triple is covariant.** -/
theorem tripleSetQuadOp_gauge (hG : G.LieInput) (Z : Set Torus) (V : Config N (SequenceAverages.N0 S))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k V c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    {op op' : RetainedTripleSetOperators (S := S) hG Z}
    (hH : ∀ ν, (op'.H (rowAd Z u ν)).val = AdF1 u (op.H ν).val) (J A : Forms) :
    retainedTripleSetQuadraticOperator hG Z (V.gauge u) (AdF1 u J) op' (AdF1 u A) =
      AdF1 u (retainedTripleSetQuadraticOperator hG Z V J op A) := by
  let T : Forms ≃ₗ[ℂ] Forms := (RelativeAverage.adFEquiv u).toLinearEquiv
  have hT : ∀ x y, pairForm1 (aC S) (T x) (T y) = pairForm1 (aC S) x y := fun x y => pairForm1_AdF1_site _ u x y
  have hβ : ∀ x y, tripleSetQuadBilin hG Z (V.gauge u) (AdF1 u J) op' (T x) (T y) =
      tripleSetQuadBilin hG Z V J op x y := by
    intro x y
    rw [tripleSetQuadBilin_apply, tripleSetQuadBilin_apply]
    change (2 : ℂ) * pairForm1 (aC S) (retainedTripleSetLift hG Z op'
      (retainedTripleSetQuadratic Z (V.gauge u) (AdF1 u x) (AdF1 u y))) (AdF1 u J) = _
    rw [tripleSetQuadratic_gauge Z V u hn hQ, tripleSetLift_gauge hG Z hu hH, pairForm1_AdF1_site]
  rw [tripleSetQuadOp_eq, tripleSetQuadOp_eq]
  exact symOp_equivariant (pairForm1_nondegenerate (a0_pos S)) T hT hβ A

/-- **`𝖵₀` is invariant.** -/
theorem V0_gauge (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (A : Forms) :
    V0 (aC S) hG (V.gauge u) (AdF1 u A) = V0 (aC S) hG V A := by
  unfold V0
  rw [RetainedSmallField.expMul_gauge S, action_gauge, action_gauge, CoreLean.current_gauge (aC S) hG V hu,
    SFCov.hessOp_gauge (aC S) hG (aC_ne S) A V u hu, pair1_AdF1_site, pair1_AdF1_site]

/-- **The potential of a triple is invariant** at linearising steps with `D'(Ad_uA) = Ad_uD(A)`. -/
theorem tripleSetPotential_gauge (hG : G.LieInput) (Z : Set Torus) (V : Config N (SequenceAverages.N0 S))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k V c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    {op op' : RetainedTripleSetOperators (S := S) hG Z}
    (hH : ∀ ν, (op'.H (rowAd Z u ν)).val = AdF1 u (op.H ν).val) (J : Forms)
    {D D' : Forms → retainedTripleSetRows (S := S) Z → Mat} {A : Forms}
    (hD : D' (AdF1 u A) = rowAd Z u (D A)) :
    retainedTripleSetPotential hG Z (V.gauge u) (AdF1 u J) op' D' (AdF1 u A) =
      retainedTripleSetPotential hG Z V J op D A := by
  have hL := tripleSetLift_gauge hG Z hu hH
  have hD₃ : rowAd Z u (D A) - retainedTripleSetQuadratic Z (V.gauge u) (AdF1 u A) (AdF1 u A) =
      rowAd Z u (D A - retainedTripleSetQuadratic Z V A A) := by
    rw [tripleSetQuadratic_gauge Z V u hn hQ, rowAd_sub]
  have hsub : AdF1 u A - AdF1 u (retainedTripleSetLift hG Z op (D A)) =
      AdF1 u (A - retainedTripleSetLift hG Z op (D A)) := by
    funext μ x; simp only [AdF1, Pi.sub_apply, Ad_sub]
  unfold retainedTripleSetPotential Vpot
  simp only [hD, hD₃, hL, SFCov.hessOp_gauge (aC S) hG (aC_ne S) _ V u hu, pair1_AdF1_site, hsub, V0_gauge hG V hu]

/-- **The supported trace gradient of a triple is covariant** at linearising steps with `D'(Ad_uX) = Ad_uD(X)` near
the point. -/
theorem tripleSetGradient_gauge (hG : G.LieInput) (Z : Set Torus) (V : Config N (SequenceAverages.N0 S))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k V c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    {op op' : RetainedTripleSetOperators (S := S) hG Z}
    (hH : ∀ ν, (op'.H (rowAd Z u ν)).val = AdF1 u (op.H ν).val) (J : Forms)
    {D D' : Forms → retainedTripleSetRows (S := S) Z → Mat} (A A' : retainedTripleFineSpace hG Z)
    (hA' : A'.val = AdF1 u A.val) (hD : ∀ᶠ X in 𝓝 A.val, D' (AdF1 u X) = rowAd Z u (D X)) :
    (retainedTripleSetGradient hG Z (V.gauge u) (AdF1 u J) op' D' A').val =
      AdF1 u (retainedTripleSetGradient hG Z V J op D A).val := by
  let T := lieAdEquiv hG hu
  let f := fun W : lieForms (n := SequenceAverages.N0 S) hG => retainedTripleSetPotential hG Z V J op D W.val
  let f' := fun W : lieForms (n := SequenceAverages.N0 S) hG =>
    retainedTripleSetPotential hG Z (V.gauge u) (AdF1 u J) op' D' W.val
  have hπ : ∀ X : Forms, retainedLieProjection hG (AdF1 u X) = T (retainedLieProjection hG X) := by
    intro X
    apply Subtype.ext
    exact piF1_AdF1_site hG Set.univ hu X
  have hAl : (retainedLieProjection hG A.val).val = A.val := by
    funext μ z
    show (bondsOf Set.univ μ).indicator (fun y => piProj hG (A.val μ y)) z = A.val μ z
    rw [Set.indicator_of_mem (show z ∈ bondsOf Set.univ μ from ⟨trivial, trivial⟩)]
    exact RelativeAverage.piProj_self hG (retainedTripleFineSpace_mem_lie hG Z A μ z)
  have hff : ∀ᶠ W in 𝓝 (retainedLieProjection hG A.val), f' (T W) = f W := by
    have ht : Tendsto (fun W : lieForms (n := SequenceAverages.N0 S) hG => W.val)
        (𝓝 (retainedLieProjection hG A.val)) (𝓝 A.val) := by
      have := (continuous_subtype_val (p := fun X : Forms => X ∈ lieForms (n := SequenceAverages.N0 S) hG)).tendsto
        (retainedLieProjection hG A.val)
      rwa [hAl] at this
    filter_upwards [ht.eventually hD] with W hW
    exact tripleSetPotential_gauge hG Z V hu hn hQ hH J hW
  have hg := potentialGradient_gauge hG hu f f' (retainedLieProjection hG A.val) hff
  show piF1 hG (S.ef ⁻¹' Z) (retainedPotentialGradient hG f' (retainedLieProjection hG A'.val)) =
    AdF1 u (piF1 hG (S.ef ⁻¹' Z) (retainedPotentialGradient hG f (retainedLieProjection hG A.val)))
  rw [hA', hπ, hg, piF1_AdF1_site hG _ hu]

end WalkFamilies
end CoreLean
