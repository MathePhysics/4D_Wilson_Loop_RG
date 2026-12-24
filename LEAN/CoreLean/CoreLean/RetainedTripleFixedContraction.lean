module

public import CoreLean.RetainedTripleGradientSources
public import CoreLean.RetainedDivergenceFixedContraction

@[expose] public section

/-! The forced contraction on the supported fine space. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "Grad" => (Fin 4 × Fin 4 → Fine → Mat)

def retainedTripleFieldGraph (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) :
    Space[hG,ΩD] →ₗ[ℂ] Forms × Grad :=
  retainedDivergenceFixedFieldGraph hG V ∘ₗ (Space[hG,ΩD]).inclusion
    (fun A hA => retainedTripleFineSpace_mem_lie hG ΩD ⟨A, hA⟩)

/-- The exact physical order-star norm as the ambient norm in graph coordinates. -/
def retainedTripleFieldEquiv (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) :
    Space[hG,ΩD] ≃L[ℂ] (retainedTripleFieldGraph hG ΩD V).range :=
  (LinearEquiv.ofInjective (retainedTripleFieldGraph hG ΩD V) fun A B h =>
    Subtype.ext ((retainedLinearisingFineScale S).injective (congrArg Prod.fst h))).toContinuousLinearEquiv

theorem retainedTripleFieldEquiv_norm (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (A : Space[hG,ΩD]) :
    ‖retainedTripleFieldEquiv hG ΩD V A‖ = landauFieldNorm V (fun _ => 1) A.val :=
  retainedDivergenceFixedFieldEquiv_norm hG V ⟨A.val, retainedTripleFineSpace_mem_lie hG ΩD A⟩

/-- A forced contraction with the physical norm on the supported fine space. -/
theorem retained_triple_forced_fixed_point_for (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (g : Space[hG,Z] → Space[hG,Z]) (Abar W : Space[hG,Z])
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16*C*a ≤ 1) :
    let n := landauFieldNorm V (fun _ => 1)
    AnalyticOnNhd ℂ g {A | n A.val ≤ 4*a} →
    (∀ A : Space[hG,Z], n A.val ≤ 4*a → n (g A).val ≤ C*n A.val^2) →
    n W.val ≤ a/2 → n Abar.val ≤ a →
    let Φ := fun A => W-g (A+Abar)
    (∀ A : Space[hG,Z], n A.val ≤ a → n (Φ A).val ≤ 3*a/4) ∧
    (∀ A A' : Space[hG,Z], n A.val ≤ a → n A'.val ≤ a → n (Φ A-Φ A').val ≤ 1/2*n (A-A').val) ∧
    ∃ A : Space[hG,Z], n A.val ≤ a ∧ Φ A = A ∧
      (∀ U : Space[hG,Z], n U.val ≤ a → Φ U = U → U = A) ∧ n A.val ≤ 2*(n W.val+C*n Abar.val^2) := by
  intro n hAnalytic hQuad hW hA Φ
  let T := retainedTripleFieldEquiv hG Z V
  let E := ↥(retainedTripleFieldGraph hG Z V).range
  let k (x : E) := T (g (T.symm x))
  have hT (A : Space[hG,Z]) : ‖T A‖ = n A.val := retainedTripleFieldEquiv_norm hG Z V A
  have hs (x : E) : n (T.symm x).val = ‖x‖ := by rw [← hT, T.apply_symm_apply]
  have hkA : AnalyticOnNhd ℂ k (closedBall 0 (4 * a)) := by
    intro x hx
    have hh : n (T.symm x).val ≤ 4 * a := (hs x).trans_le (mem_closedBall_zero_iff.1 hx)
    have h := (hAnalytic (T.symm x) hh).comp (f := fun y : E => T.symm y) (T.symm.toContinuousLinearMap.analyticAt x)
    exact (T.toContinuousLinearMap.analyticAt _).comp (f := fun y : E => g (T.symm y)) h
  have hk (x : E) (hx : ‖x‖ ≤ 4 * a) : ‖k x‖ ≤ C * ‖x‖^2 := by
    change ‖T (g (T.symm x))‖ ≤ C * ‖x‖^2
    rw [hT, ← hs x]
    exact hQuad _ ((hs x).trans_le hx)
  obtain ⟨hmap, hLip, x, hx, hfix, huni, hsize⟩ := retainedDivergence_fixed_in_coordinates
    (E := E) k (F := T W) (B := T Abar) ha hC hCap hkA hk ((hT W).trans_le hW) ((hT Abar).trans_le hA)
  have hΦ (A : Space[hG,Z]) : T W - k (T A + T Abar) = T (Φ A) := by
    rw [← map_add T A Abar]
    change T W - T (g (T.symm (T (A + Abar)))) = T (W - g (A + Abar))
    rw [T.symm_apply_apply, map_sub]
  let A := T.symm x
  have hAx : T A = x := T.apply_symm_apply x
  have hFixed : Φ A = A := by
    apply T.injective
    rw [← hΦ, hAx]
    exact hfix
  refine ⟨?_, ?_, A, (hs x).trans_le hx, hFixed, ?_, ?_⟩
  · intro B hB
    rw [← hT, ← hΦ]
    exact hmap (T B) ((hT B).trans_le hB)
  · intro B B' hB hB'
    have h := hLip (T B) (T B') ((hT B).trans_le hB) ((hT B').trans_le hB')
    change ‖(T W - k (T B + T Abar)) - (T W - k (T B' + T Abar))‖ ≤ 1 / 2 * ‖T B - T B'‖ at h
    rw [hΦ, hΦ, ← map_sub T, ← map_sub T, hT, hT] at h
    exact h
  · intro B hB hEq
    have hFix : T W - k (T B + T Abar) = T B := (hΦ B).trans (congrArg T hEq)
    exact T.injective ((huni (T B) ((hT B).trans_le hB) hFix).trans hAx.symm)
  · change n (T.symm x).val ≤ _
    rw [hs]
    simpa only [hT] using hsize

/-- Apply the coordinate contraction to the actual fixed-point map of the
triple. The independent forcing and the quadratic correction share the ball margin. -/
theorem retained_triple_forced_fixed_point (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD]) (Abar f : Space[hG,ΩD])
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16 * C * a ≤ 1) :
    let n := landauFieldNorm V (fun _ => 1)
    let g := fun A => op.green (retainedTripleGradient hG ΩD V J op D A)
    let W := -f + op.green (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op Abar.val))
    AnalyticOnNhd ℂ g {A | n A.val ≤ 4 * a} →
    (∀ A : Space[hG,ΩD], n A.val ≤ 4 * a → n (g A).val ≤ C * n A.val^2) →
    n W.val ≤ a / 2 → n Abar.val ≤ a →
    let Φ := retainedTripleFixedMap hG ΩD V J op D Abar f
    (∀ A : Space[hG,ΩD], n A.val ≤ a → n (Φ A).val ≤ 3 * a / 4) ∧
    (∀ A A' : Space[hG,ΩD], n A.val ≤ a → n A'.val ≤ a → n (Φ A - Φ A').val ≤ 1 / 2 * n (A - A').val) ∧
    ∃ A : Space[hG,ΩD], n A.val ≤ a ∧ Φ A = A ∧
      (∀ Z : Space[hG,ΩD], n Z.val ≤ a → Φ Z = Z → Z = A) ∧ n A.val ≤ 2 * (n W.val + C * n Abar.val^2) :=
  retained_triple_forced_fixed_point_for hG ΩD V
    (fun A => op.green (retainedTripleGradient hG ΩD V J op D A)) Abar
    (-f + op.green (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op Abar.val)))
    ha hC hCap
end

end CoreLean.WalkLocal
