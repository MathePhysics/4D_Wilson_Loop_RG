module

public import CoreLean.LAConsGood
public import CoreLean.LAIII28
public import CoreLean.LAIII39

@[expose] public section

/-! # `prop:localised-action`(iii): the terms of a constituent from a bound of its function at the fields with pointwise bounds

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds", the action terms: "By
`eq:step-field-block` and `eq:scaled-norms`, `a_j‖𝓗‖_∞` and `a_j²‖∇_𝐔𝓗‖_∞` are at most
`h' ≔ L²η₀ω_M^{max{0, n − i_{X'} − 1}}` on `X'`"; and `eq:constituent-expansion`.

`consTQ_bound_sites`: for a constituent with `ConsGood`, a set `Xs` of sites whose scales lie between `i` and `i_X`, and a
bound `F₀` of its function `𝖪` at every field `𝓗` with `a_{i+1}‖𝓗(x)‖, a_{i+1}²‖∇_U𝓗(x)‖ ⩽ L²η` at the sites `x` of
`Xs`, `η ⩾ η₀ω^{n−i_X−1}`, every term `consTQ(σ)` is at most `F₀e^{−(κ_p−1)#σ}`: at every point of the polydisc of the
radius `e^{κ_p} < e^{κ₁}` the field satisfies `a_i‖𝓗(x)‖, a_i²‖∇_U𝓗(x)‖ ⩽ η₀ω^{n−i_X−1}/5` (`fieldSites_decay`), and
`a_{i+1} = La_i`, `L ⩾ 1`. This is `consTQ_bound_field_loc` with the pointwise bounds of `eq:scaled-norms` in the place of
`FieldBounds`; no bound of the transports and no scale `⩾ 1` is asked of the sites. The data are asked on `Y(σ)` for
the one `σ ⊂ σ₀` bounded (`consTQ_bound_loc`). -/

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

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The terms of a constituent from a bound of its function at the fields with pointwise bounds** (see the module
documentation). -/
theorem consTQ_bound_sites {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) σ) (Quad.move U v))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hgood : ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁ C K σ)
    -- the bounds of the field on `X`
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2))
    {Xs : Set (Site (SequenceAverages.N0 (TT)))} {i : ℕ}
    (iX : ℕ) (hj : ∀ x ∈ Xs, i ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ iX)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb *
      Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - iX - 1) ≤ η)
    -- the bound of the function at the fields with pointwise bounds
    {F₀ : ℝ} (hKB : ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)), (∀ x ∈ Xs,
      sp (TT).L (TT).k (i + 1) * ‖fun μ => H₀ μ x‖ ≤ ((TT).L : ℝ) ^ 2 * η ∧
      sp (TT).L (TT).k (i + 1) ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC (TT)) Ub ι.1 (H₀ ι.2) x‖ ≤
        ((TT).L : ℝ) ^ 2 * η) → ‖K H₀‖ ≤ F₀) :
    ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A‖ ≤
      F₀ * Real.exp (-(κp - 1) * σ.card) := by
  obtain ⟨CS, hK, hKan⟩ := hgood
  have hσP : ((σ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have h := hσ hc
    rw [centreSigma0, Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact ⟨h.1, h.2⟩
  refine consTQ_bound_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g U v K A hPF hc₁₂ hκ1 hκ₁
    hv hskew h𝔟 σ hσ hadm h𝔟s CS hK hKan fun p hp => ?_
  have hp' : ∀ c, ‖p c‖ < Real.exp κ₁ := fun c => (hp c).trans (Real.exp_lt_exp.2 hκ₁)
  set ω := Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) with hωd
  set η₀ := 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb with hη₀d
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hsp : sp (TT).L (TT).k (i + 1) = ((TT).L : ℝ) * sp (TT).L (TT).k i := by unfold sp; ring
  have hspi := Lattices.sp_pos (k := (TT).k) (TT).Lpos i
  refine hKB _ fun x hx => ?_
  obtain ⟨h1, h2⟩ := fieldSites_decay hG hPF hC₁₉ hL hθ hr σ hσP U p v hv hskew
    hadm hp' (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    (fun c => h𝔟 c.val) h𝔟s hlayer hBb0 hBb hc1 iX x (hj x hx).1 (hj x hx).2
  rw [hUe] at h2
  -- `a_{i+1} = La_i` and `η₀ω^{n−i_X−1}/5 ⩽ η`
  have hη5 : η₀ * ω ^ (n - iX - 1) / 5 ≤ η := by
    have h0 : 0 ≤ η₀ * ω ^ (n - iX - 1) := by rw [hη₀d, hωd]; positivity
    linarith only [hη, h0]
  have hη0 : 0 ≤ η := by
    have h0 : 0 ≤ η₀ * ω ^ (n - iX - 1) := by rw [hη₀d, hωd]; positivity
    linarith only [hη, h0]
  have hLL : ((TT).L : ℝ) ≤ ((TT).L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by positivity) hL1
  constructor
  · rw [hsp, mul_assoc]
    calc ((TT).L : ℝ) * (sp (TT).L (TT).k i * ‖fun μ => _‖) ≤ ((TT).L : ℝ) * η :=
          mul_le_mul_of_nonneg_left (h1.trans hη5) (by positivity)
      _ ≤ ((TT).L : ℝ) ^ 2 * η := mul_le_mul_of_nonneg_right hLL hη0
  · rw [hsp, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans hη5) (by positivity)

end RetainedUnit
end CoreLean
