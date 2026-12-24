module

public import CoreLean.RetainedTripleFixedContraction
public import CoreLean.RetainedDivergenceFixedChart

@[expose] public section

/-! Analytic selection of the actual supported triple fixed point. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The fixed-point family in the supported order-star chart of the base
configuration. -/
def retainedTripleSelectedFixed (hG : G.LieInput) (ΩD : Set Torus) (V₀ : Cfg)
    (V : E → Cfg) (J : E → Forms) (op : E → RetainedTripleOperators hG ΩD)
    (D : E → Forms → Rows[ΩD]) (a : ℝ) : E × Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD] :=
  retainedFixedInChart (retainedTripleFieldEquiv hG ΩD V₀)
    (fun p => retainedTripleFixedMap hG ΩD (V p.1.1) (J p.1.1) (op p.1.1) (D p.1.1)
      p.1.2.1 p.1.2.2 p.2) a

/-- The order-star chart selects the unique fixed point of the given analytic family. -/
theorem retained_triple_selected_fixed_for (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (g : Space[hG,Z] → Space[hG,Z]) (W Abar : Space[hG,Z])
    (Φ : (E × Space[hG,Z] × Space[hG,Z]) × Space[hG,Z] → Space[hG,Z])
    (p : E × Space[hG,Z] × Space[hG,Z])
    (he : ∀ A, Φ (p,A) = W - g (A + Abar))
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16*C*a ≤ 1) :
    let n := landauFieldNorm V (fun _ => 1)
    (∀ A : Space[hG,Z], n A.val ≤ a → AnalyticAt ℂ Φ (p,A)) →
    AnalyticOnNhd ℂ g {A | n A.val ≤ 4*a} →
    (∀ A : Space[hG,Z], n A.val ≤ 4*a → n (g A).val ≤ C*n A.val^2) →
    n W.val ≤ a/2 → n Abar.val ≤ a →
    let X := retainedFixedInChart (retainedTripleFieldEquiv hG Z V) Φ a
    (∀ A : Space[hG,Z], n A.val ≤ a → n (Φ (p,A)).val ≤ 3*a/4) ∧
    (∀ A A' : Space[hG,Z], n A.val ≤ a → n A'.val ≤ a →
      n (Φ (p,A) - Φ (p,A')).val ≤ 1/2*n (A-A').val) ∧
    n (X p).val ≤ a ∧ Φ (p,X p) = X p ∧
    (∀ A : Space[hG,Z], n A.val ≤ a → Φ (p,A) = A → A = X p) ∧
    AnalyticAt ℂ X p ∧ (∀ᶠ q in 𝓝 p, Φ (q,X q) = X q) ∧
    n (X p).val ≤ 2*(n W.val+C*n Abar.val^2) := by
  intro n hΦ hg hQ hW hA X
  obtain ⟨hMap,hLip,L,hL,hFix,hUni,hLsize⟩ :=
    retained_triple_forced_fixed_point_for hG Z V g Abar W ha hC hCap hg hQ hW hA
  let T := retainedTripleFieldEquiv hG Z V
  have hT (A : Space[hG,Z]) : ‖T A‖ = n A.val := retainedTripleFieldEquiv_norm hG Z V A
  obtain ⟨hX,hNear⟩ := retained_fixed_in_chart_analytic T (fun A => n A.val) hT Φ p W Abar g
    ha hC hCap hW hA he hΦ hg hQ
  have hLfix : Φ (p,L) = L := (he L).trans hFix
  have hUnique (A : Space[hG,Z]) (hAn : n A.val ≤ a) (hFx : Φ (p,A) = A) : A = L :=
    hUni A hAn ((he A).symm.trans hFx)
  have hEq : X p = L := retained_fixed_in_chart_agrees T (fun A => n A.val) hT Φ p a L hL hLfix hUnique
  refine ⟨?_,?_,?_,?_,?_,hX,hNear,?_⟩
  · intro A hAn
    rw [he]
    exact hMap A hAn
  · intro A B hA' hB
    rw [he A,he B]
    exact hLip A B hA' hB
  · exact (congrArg (fun A : Space[hG,Z] => n A.val) hEq).trans_le hL
  · rw [hEq]
    exact hLfix
  · exact fun A hAn hFx => (hUnique A hAn hFx).trans hEq.symm
  · exact (congrArg (fun A : Space[hG,Z] => n A.val) hEq).trans_le hLsize
/-- The analytic family selects the same fixed point as the physical
contraction, with the forcing and the quadratic term on the common ball. -/
theorem retained_triple_selected_fixed (hG : G.LieInput) (ΩD : Set Torus)
    (V : E → Cfg) (J : E → Forms) (op : E → RetainedTripleOperators hG ΩD)
    (D : E → Forms → Rows[ΩD]) (q₀ : E) (Abar f : Space[hG,ΩD])
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16 * C * a ≤ 1) :
    let n := landauFieldNorm (V q₀) (fun _ => 1)
    let g := fun A => (op q₀).green (retainedTripleGradient hG ΩD (V q₀) (J q₀) (op q₀) (D q₀) A)
    let W := -f + (op q₀).green (retainedTripleCompress hG ΩD
      (retainedTripleQuadraticOperator hG ΩD (V q₀) (J q₀) (op q₀) Abar.val))
    let Φ := fun p : (E × Space[hG,ΩD] × Space[hG,ΩD]) × Space[hG,ΩD] =>
      retainedTripleFixedMap hG ΩD (V p.1.1) (J p.1.1) (op p.1.1) (D p.1.1) p.1.2.1 p.1.2.2 p.2
    let p := (q₀,Abar,f)
    (∀ A : Space[hG,ΩD], n A.val ≤ a → AnalyticAt ℂ Φ (p,A)) →
    AnalyticOnNhd ℂ g {A | n A.val ≤ 4*a} →
    (∀ A : Space[hG,ΩD], n A.val ≤ 4*a → n (g A).val ≤ C * n A.val^2) →
    n W.val ≤ a/2 → n Abar.val ≤ a →
    let X := retainedTripleSelectedFixed hG ΩD (V q₀) V J op D a
    (∀ A : Space[hG,ΩD], n A.val ≤ a → n (Φ (p,A)).val ≤ 3*a/4) ∧
    (∀ A A' : Space[hG,ΩD], n A.val ≤ a → n A'.val ≤ a →
      n (Φ (p,A) - Φ (p,A')).val ≤ 1/2 * n (A-A').val) ∧
    n (X p).val ≤ a ∧ Φ (p,X p) = X p ∧
    (∀ A : Space[hG,ΩD], n A.val ≤ a → Φ (p,A) = A → A = X p) ∧
    AnalyticAt ℂ X p ∧ (∀ᶠ q in 𝓝 p, Φ (q,X q) = X q) ∧
    n (X p).val ≤ 2 * (n W.val + C * n Abar.val^2) := by
  intro n g W Φ p
  exact retained_triple_selected_fixed_for hG ΩD (V q₀) g W Abar Φ p (fun _ => rfl) ha hC hCap
end

end CoreLean.WalkLocal
