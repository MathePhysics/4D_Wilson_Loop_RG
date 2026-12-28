module

public import CoreLean.CoverPolarisation
public import CoreLean.RemRowsLocal
public import CoreLean.LAFourthTermLoc
public import CoreLean.LACritQuad

@[expose] public section

/-! # The terms of the first two kinds at two configurations which agree on `Y`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii) and (vi), the background: "The quadruple `q` of this pair and
`q_b` have the same configuration on `Y` and the same second entry at its interior bonds, so that the first three terms
of `eq:potential-pair` are those of `eq:potential-background`." The quadruple `Φ* = (q.U, q_b.K, q_b.ψ, q_b.p)` of
`VpairQ_background` differs from `q_b` in its configuration only, and the two configurations agree on the bonds of `Y`.
For the first two terms this is the locality of `lem:remainder-local`(ii), at `q_b = Quad.move q_b.U (0, q_b.K, q_b.ψ, q_b.p)`
(`quad_eq_move`) and `Φ* = Quad.move q.U (0, q_b.K, q_b.ψ, q_b.p)`, which agree on `Y` (`quad_move_eqOn`). For the terms of
the constituents with `𝔠 ⊂ Y` it is `consTQ_gauge_loc` at the transformation `u = 1`, the rows of the two quadruples
agreeing on `Y(σ)` (`rowsQ_local`) (`consTQ_U_loc`).
* `quad_eq_move`, `quad_move_eqOn`, `consTQ_U_loc`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A quadruple is the moved quadruple of its configuration** with the form `0`. -/
theorem quad_eq_move {T : SeqDom} (Φ : Quad T N) :
    Quad.move Φ.U ((0 : Form1 N (SequenceAverages.N0 T)), Φ.K, Φ.ψ, Φ.p) = Φ := by
  simp only [Quad.move, smul_zero, AverageHolo.moveC_zero]

omit [NeZero N] in
/-- **Two moved quadruples with one entry `v` agree on a set** where their configurations agree. -/
theorem quad_move_eqOn {T : SeqDom} {U₁ U₂ : Config N (SequenceAverages.N0 T)}
    (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)) {X : Set (Site (SequenceAverages.N0 T))}
    (hU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → U₁ μ x = U₂ μ x) :
    (Quad.move U₁ v).EqOn (Quad.move U₂ v) X :=
  ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨by simp only [Quad.move, AverageHolo.moveC]; rw [hU μ x hx hx'], rfl⟩,
    fun _ _ _ _ _ _ _ => rfl⟩

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The term of a constituent at two configurations which agree on `Y₀`** (see the module documentation). -/
theorem consTQ_U_loc {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
    (C Y₀ σ : Finset (Tor (ellT (TT).L (TT).mT))) (hCY : C ⊆ Y₀) (hσY : σ ⊆ Y₀)
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hsk : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (W : Set (Tor (ellT (TT).L (TT).mT))) (hYW : centreYc S n mw hmw' hC Y₀ ⊆ W)
    (hUW : ∀ μ x, x ∈ (TT).ef ⁻¹' W → x + unit _ μ ∈ (TT).ef ⁻¹' W → U₁ μ x = U₂ μ x)
    (hadm₂ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' W)
      (Quad.move U₂ v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (hsm : σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v) A)) ≤ c₁₂)
    {CS : Set (Tor (ellT (TT).L (TT).mT))} (hCS : CS ⊆ W) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hK : ∀ X, K (formP CS X) = K X) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U₁ v) K σ A =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U₂ v) K σ A := by
  have hEq : (Quad.move U₂ v).EqOn (Quad.move U₁ v) ((TT).ef ⁻¹' W) :=
    quad_move_eqOn v fun μ x hx hx' => (hUW μ x hx hx').symm
  have hadm₁ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' W)
      (Quad.move U₁ v) :=
    admissible_QXT_eqOn G ccube cE RX γ β hadm₂ (quad_move_eqOn v hUW)
  -- the sets `Y(σ)` lie in `W`
  have hYc : centreYc S n mw hmw' hC C ⊆ centreYc S n mw hmw' hC Y₀ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, hCY hc, hxc⟩
  have hYσW : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) ⊆ (TT).ef ⁻¹' W := by
    intro hσ x hx
    refine hYW ?_
    rcases hx with hx | hx
    · exact hYc hx
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      have hc' : c ∈ σ := by
        have e : finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) = σ := by unfold finT; exact map_liftF hσ
        rw [e] at hc
        exact hc
      exact Set.mem_iUnion₂.2 ⟨c, hσY hc', hxc⟩
  -- the rows at the two quadruples agree on `Y(σ)`
  have hrU : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C, (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v) A)) = rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v) A) := fun hσ =>
    rowsQ_local S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g _ _ (fun κ x hx hx' =>
      ((quad_move_eqOn v hUW).2.1 κ x (hYσW hσ hx) (hYσW hσ hx')).1) A A (fun _ _ _ _ => rfl) _ _ rfl rfl
  have hsm1 : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C,
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v) A)) ≤ c₁₂ := fun hσ => by
    have h0 := retainedTripleSetLayerNorm_nonneg (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (fun _ => zero_le_one) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v) A))
    have he := Real.exp_pos (112 * κ₁)
    have h1 := mul_nonneg he.le h0
    have h2 := hsm hσ
    linarith only [h1, h2]
  exact consTQ_gauge_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hPF hc₁₂ hκ σ cset bset rM g
    U₂ U₂ U₁ v v v hv hsk hv hsk hv hsk (fun _ => 1) (fun _ => (G.complexified).one_mem)
    (fun x Y => by rw [Ad_one]; linarith only [norm_nonneg Y])
    (by
      simp only [Quad.gauge, Ad_one, gauge_one_cfg]
      congr 1
      funext μ x
      show Ad 1 ((Quad.move U₂ v).p μ x) = (Quad.move U₂ v).p μ x
      rw [Ad_one])
    W (hEq.mono Set.inter_subset_left) A A
    (fun hσ => hadm₂.mono (hYσW hσ)) (fun hσ => hadm₂.mono (hYσW hσ)) (fun hσ => hadm₁.mono (hYσW hσ))
    (fun hσ _ _ _ _ hq => Or.inl (hq.trans (hYσW hσ))) (fun hσ => by funext c; simp [rowAd]) (fun hσ => congrArg (rowP _ W) (hrU hσ))
    (fun _ c => rowsProj_mem hG _ _) (fun _ c => rowsProj_mem hG _ _) (fun _ c => rowsProj_mem hG _ _) hsm
    hsm1 (fun hσ => by rw [hrU hσ]; exact hsm1 hσ) hCS hK (P := fun _ => True)
    (fun H _ => by congr 1; funext μ x; simp [AdF1]) (fun _ _ _ => trivial)

end RetainedUnit
end CoreLean
