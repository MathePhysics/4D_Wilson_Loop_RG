module

public import CoreLean.RetainedConstraintRemainder
public import CoreLean.RetainedConstraintRemainderJoint
public import CoreLean.RetainedLinearisingLieRemainder
public import CoreLean.RetainedLinearisingPairJoint

@[expose] public section

/-! Common constraint remainder data on the retained pair chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- Choose one background cap and one perturbation radius that give the
checked quantitative, Lie-preserving, and joint remainder conclusions. -/
theorem retainedDivergence_fixed_remainder_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a r r₃ C₂ C₃ C_Q C_Q' : ℝ,
      0 < a ∧ 0 < r ∧ 0 < r₃ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_Q' ∧
      ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      4 * S.L^2 ≤ S.R * S.L^S.mM →
      ∀ (ΩD : Set Torus[S]), S.IsWide ΩD →
      ∀ (U : Cfg[S]) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Forms[S]) (α₁ δ : ℝ), 0 ≤ α₁ → 0 < δ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      let V (Y : Forms[S]) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) Y)
      RetainedConstraintRemainderAt ΩD (V X) δ r r₃ C₂ C₃ C_Q C_Q' ∧
      (∀ A : Forms[S], (∀ i x, A i x ∈ G.lieC) → (S.L : ℝ) * v[A] ≤ r →
        ∀ c, retainedConstraintRemainder ΩD (V X) A c ∈ G.lieC) ∧
      (∀ A : Forms[S], (S.L : ℝ) * v[A] ≤ r →
        AnalyticAt ℂ (fun p : Forms[S] × Forms[S] => retainedConstraintRemainder ΩD (V p.1) p.2) (X,A)) := by
  obtain ⟨aR,rR,r₃,C₂,C₃,C_Q,C_Q',haR,hrR,hr₃,_,hC₂,hC₃,hCQ,hCQ',hR⟩ :=
    retained_constraint_remainder_of_wide_chart G hGc hconn L hL
  obtain ⟨aL,rL,haL,hrL,hLie⟩ := retainedConstraintRemainder_lie_of_wide_regular G hGc hG hconn L hL
  obtain ⟨aA,rA,haA,hrA,hAnalytic⟩ := retained_constraint_remainder_joint_chart G hGc hconn L hL
  let a := min aR (min aL aA)
  let r := min rR (min rL rA)
  have hr : 0 < r := lt_min hrR (lt_min hrL hrA)
  refine ⟨a,r,r₃,C₂,C₃,C_Q,C_Q',lt_min haR (lt_min haL haA),hr,hr₃,hC₂,hC₃,hCQ,hCQ',?_⟩
  intro S hSL hm hRad hRM ΩD hWide U α₀ hα₀ hU hReg U' α₁ δ hα₁ hδ hX hCov hSmall V
  have hRM₀ : 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hL₀ : (1 : ℝ) ≤ S.L := by exact_mod_cast Nat.one_le_of_lt S.Lpos
  have hL₁ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL₀ (by norm_num)
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    linarith only [hRM₀,hL₀,hL₁]
  have hR' := hR S hSL hm hRad hRM ΩD hWide U α₀ hα₀ hU hReg U' α₁ δ hα₁ hδ hX hCov
    (hSmall.trans (min_le_left _ _))
  refine ⟨retainedConstraintRemainder_shrink hr (min_le_left _ _) hC₃ hR',?_,?_⟩
  · intro A hA hn
    exact hLie S hSL hm hRad hRM' ΩD hWide U α₀ hα₀ hU hReg U' α₁ hα₁ hX hCov
      (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))) A hA
      (hn.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · intro A hn
    exact hAnalytic S hSL hm hRad hRM' ΩD hWide U α₀ hα₀ hU hReg U' α₁ hα₁ hX hCov
      (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))) A
      (hn.trans ((min_le_right _ _).trans (min_le_right _ _)))

end

end CoreLean.WalkLocal
