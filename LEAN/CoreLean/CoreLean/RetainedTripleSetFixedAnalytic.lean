module

public import CoreLean.RetainedTripleSetGradientResponse

@[expose] public section

/-! Analytic selection for the physical forced triple on the selected rows. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z

/-- The forced physical map at each pair, on the actual supported fine space. -/
def retainedTripleSetFixedMap (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z])
    (B f A : Space[hG,Z]) : Space[hG,Z] :=
  -f + op.green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V J op B.val)) -
    op.green (retainedTripleSetGradient hG Z V J op D (A+B))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The chart selector for the actual forced map of a triple on a set. -/
def retainedTripleSetSelectedFixed (hG : G.LieInput) (Z : Set Torus) (q₀ : E)
    (V : E → Cfg) (J : E → Forms) (op : E → RetainedTripleSetOperators hG Z)
    (D : E → Forms → Rows[Z]) (a : ℝ) : E × Space[hG,Z] × Space[hG,Z] → Space[hG,Z] :=
  retainedFixedInChart (retainedTripleFieldEquiv hG Z (V q₀))
    (fun p => retainedTripleSetFixedMap hG Z (V p.1.1) (J p.1.1) (op p.1.1) (D p.1.1)
      p.1.2.1 p.1.2.2 p.2) a

/-- Apply the supported chart contraction with the actual regional
sources and the quadratic forcing of the triple. -/
theorem retainedTripleSet_selected_fixed (hG : G.LieInput) (Z : Set Torus) (q₀ : E)
    (V : E → Cfg) (J : E → Forms) (op : E → RetainedTripleSetOperators hG Z)
    (D : E → Forms → Rows[Z]) (src : Space[hG,Z] → Source)
    (Abar f : Space[hG,Z]) {β B θ a Cq K γ : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCq : 0 ≤ Cq)
    (hCap : 16*(B*Cq)*a ≤ 1) (hCapγ : K*γ ≤ 1/4)
    (hOps : RetainedTripleSetOperatorBounds hG Z (V q₀) (op q₀) β B θ) :
    let n := landauFieldNorm (V q₀) (fun _ => 1)
    let nr := retainedTripleResponseNorm (V q₀) (fun _ => 1) β
    let p := (q₀,Abar,f)
    let Φ := fun z : (E × Space[hG,Z] × Space[hG,Z]) × Space[hG,Z] =>
      retainedTripleSetFixedMap hG Z (V z.1.1) (J z.1.1) (op z.1.1) (D z.1.1) z.1.2.1 z.1.2.2 z.2
    let Q := (op q₀).green (retainedTripleCompress hG Z
      (retainedTripleSetQuadraticOperator hG Z (V q₀) (J q₀) (op q₀) Abar.val))
    n Abar.val ≤ a → n f.val ≤ a/4 → nr Q.val ≤ K*γ*n Abar.val →
    (∀ A : Space[hG,Z], n A.val ≤ a → AnalyticAt ℂ Φ (p,A)) →
    (∀ A : Space[hG,Z], n A.val ≤ 4*a → AnalyticAt ℂ src A ∧
      (∀ᶠ W in 𝓝 A, RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (src W)) ∧
      (∀ᶠ W in 𝓝 A, retainedTripleCompress hG Z (retainedTripleSource (V q₀) (src W)) =
        retainedTripleSetGradient hG Z (V q₀) (J q₀) (op q₀) (D q₀) W) ∧
      retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) (V q₀) (fun _ => 1) β (src A) ≤ Cq*n A.val^2) →
    let F := retainedTripleSetSelectedFixed hG Z q₀ V J op D a
    (∀ A : Space[hG,Z], n A.val ≤ a → n (Φ (p,A)).val ≤ 3*a/4) ∧
    (∀ A A' : Space[hG,Z], n A.val ≤ a → n A'.val ≤ a →
      n (Φ (p,A)-Φ (p,A')).val ≤ 1/2*n (A-A').val) ∧
    n (F p).val ≤ a ∧ Φ (p,F p) = F p ∧
    (∀ A : Space[hG,Z], n A.val ≤ a → Φ (p,A) = A → A = F p) ∧
    AnalyticAt ℂ F p ∧ (∀ᶠ q in 𝓝 p, Φ (q,F q) = F q) ∧
    n (F p).val ≤ 2*(n (-f+Q).val + (B*Cq)*n Abar.val^2) := by
  intro n nr p Φ Q hA hf hQ hΦ hSrc F
  let U := Space[hG,Z]
  let g (A : U) := (op q₀).green (retainedTripleSetGradient hG Z (V q₀) (J q₀) (op q₀) (D q₀) A)
  let W := -f+Q
  have hw := retainedLinearisingWeight_one (S := S) θ hθ
  have hW : n W.val ≤ a/2 := by
    have h := (retainedTripleResponseNorm_field_le (V q₀) (fun _ => 1) hw.1 β Q.val).trans hQ
    have hn : 0 ≤ n Abar.val := landauFieldNorm_nonneg (V q₀) (fun _ => 1) (fun _ => zero_le_one) Abar.val
    have hQ₀ : n Q.val ≤ a/4 := h.trans
      ((mul_le_mul hCapγ hA hn (by norm_num : (0 : ℝ) ≤ 1/4)).trans_eq (by ring))
    have he : W.val = Q.val-f.val := by change -f.val+Q.val = _; exact neg_add_eq_sub _ _
    exact (congrArg n he).trans_le
      ((landauFieldNorm_sub_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) Q.val f.val).trans
        ((add_le_add hQ₀ hf).trans_eq (by ring)))
  have hg (A : U) (hA : n A.val ≤ 4*a) : AnalyticAt ℂ g A := by
    obtain ⟨hs,hLie,hEq,_⟩ := hSrc A hA
    exact (retainedTripleSet_green_derivative hG Z (V q₀) (J q₀) (op q₀) (D q₀)
      src A (0 : U) hOps (fun _ => 1) hw hs hLie hEq).1
  have hGradBound (A : U) (hA : n A.val ≤ 4*a) : n (g A).val ≤ (B*Cq)*n A.val^2 := by
    obtain ⟨_,hLie,hEq,hb⟩ := hSrc A hA
    have he := congrArg (op q₀).green hEq.self_of_nhds
    have h := hOps.response (fun _ => 1) hw (src A) hLie.self_of_nhds
    rw [he] at h
    exact ((retainedTripleResponseNorm_field_le (V q₀) (fun _ => 1) hw.1 β (g A).val).trans
      (h.trans (mul_le_mul_of_nonneg_left hb hB))).trans_eq (by ring)
  exact retained_triple_selected_fixed_for hG Z (V q₀) g W Abar Φ p (fun _ => rfl)
    ha (mul_nonneg hB hCq) hCap hΦ hg hGradBound hW hA

end

end CoreLean.WalkLocal

