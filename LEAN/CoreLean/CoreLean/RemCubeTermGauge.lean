module

public import CoreLean.RemCubeTermLocal
public import CoreLean.RemCubeGauge
public import CoreLean.RemCentralGauge
public import CoreLean.ParamFieldS

@[expose] public section

/-! # The invariance of the terms of the lifts

`lem:remainder-local`(ii), invariance, for a gauge transformation `u` with values in `G` (F601): the gauge transform of a
moved quadruple is a moved quadruple (`Quad_move_gauge`, `LieCQuad_gauge`); if the quadruple and its transform are
admissible on `Y(σ')` and the data on the rows of `Z(σ')` are covariant (`rows_quad_gauge`) and small with the factor
`16` of `prop:parameter-field`(vi), the cube functions at `(Φ^u, A^w)` and `(Φ, A)` agree on the parameter polydisc
(`cubeFQ_gauge`, with (vi) at the data and at `0`), and so do the terms of the parameter expansion (`term_congr_on`,
the holomorphy of both by `cubeFQ_analyticAt_s`; `cube_term_gauge`).
* `AdF_smul'`, `Quad_move_gauge`, `LieCQuad_gauge`, `cube_term_gauge`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- `Ad_w(cA) = c·Ad_wA` on the forms of `T^{(0)}`. -/
lemma AdF_smul' {n : ℕ} (w : Site n → GLN) (a : ℂ) (A : Fin 4 → Site n → Mat) : AdF w (a • A) = a • AdF w A := by
  funext μ z
  simp only [AdF, Pi.smul_apply, Ad_smul]

/-- **The gauge transform of a moved quadruple is a moved quadruple**:
`(e^{ia₀v₁}U, v₂)^u = (e^{ia₀Ad_uv₁}U^u, Ad_uv₂)`. -/
theorem Quad_move_gauge {T : SeqDom} (U : Config N (SequenceAverages.N0 T))
    (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN) :
    (Quad.move U v).gauge u = Quad.move (U.gauge u) (AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x),
      fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2) := by
  simp only [Quad.move, Quad.gauge]
  congr 1
  rw [← AdF_smul', moveC_gauge]

omit [NeZero N] in
/-- **The second entry of a gauge transform has values in `𝔤^c`.** -/
theorem LieCQuad_gauge {T : SeqDom}
    {v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)} {u : Site (SequenceAverages.N0 T) → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hv : LieCQuad G v) :
    LieCQuad G (AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2) :=
  ⟨fun μ x => G.Ad_mem_lieC_of_mem (hu x) (hv.1 μ x), fun μ ν x => G.Ad_mem_lieC_of_mem (hu x) (hv.2.1 μ ν x),
    fun x => G.Ad_mem_lieC_of_mem (hu x) (hv.2.2.1 x), fun μ x => G.Ad_mem_lieC_of_mem (hu x) (hv.2.2.2 μ x)⟩

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The term of a lift is invariant** under a gauge transformation with values in `G` which keeps the quadruple
admissible on `Y(σ')`, where the data on the rows are covariant and small. -/
theorem cube_term_gauge {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hκ : 0 < κp) (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (u : Site (SequenceAverages.N0 (TT)) → GLN) (hu : ∀ x, u x ∈ G.carrier) (hGC : ∀ x, u x ∈ G.complexified)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (hadmu : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      ((Quad.move U v).gauge u))
    (A A' : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟cov : rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g ((Quad.move U v).gauge u) A') =
      rowAd (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) u (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)))
    (h𝔟 : 16 * (Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))) ≤ c₁₂)
    (l : List (stepSigma0 S n mw hmw' hC hmn k)) (τ : Finset (stepSigma0 S n mw hmw' hC hmn k)) :
    term l τ (cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g ((Quad.move U v).gauge u)
      A') 0 =
      term l τ (cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A) 0 := by
  have hR1 : 1 < Real.exp κp := Real.one_lt_exp_iff.2 hκ
  have hE0 := (Real.exp_pos (112 * κp)).le
  have hn0 := retainedTripleSetLayerNorm_nonneg (S := TT) (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (fun _ => zero_le_one) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
  have h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖ := fun x Y => by
    rw [GaugeGroup.opNorm_Ad (hu x)]; linarith [norm_nonneg Y]
  -- the data are small at `Φ` and at `Φ^u`
  have h𝔟1 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂ := by
    nlinarith only [h𝔟, mul_nonneg hE0 hn0]
  have h𝔟u : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g ((Quad.move U v).gauge u) A')) ≤ c₁₂ := by
    rw [h𝔟cov]
    have := layerNorm_rowAd_le (S := TT) (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (fun _ => zero_le_one) h16 (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    calc _ ≤ Real.exp (112 * κp) * (16 * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))) :=
          mul_le_mul_of_nonneg_left this hE0
      _ = 16 * (Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))) := by ring
      _ ≤ c₁₂ := h𝔟
  -- `Φ^u` as a moved quadruple
  have hgauge := Quad_move_gauge U v u
  have hvu := LieCQuad_gauge hu hv
  have hsu : ∀ μ ν x, (AdF u v.1, (fun μ ν x => Ad (u x) (v.2.1 μ ν x)), (fun x => Ad (u x) (v.2.2.1 x)),
      AdF u v.2.2.2).2.1 μ ν x = -(AdF u v.1, (fun μ ν x => Ad (u x) (v.2.1 μ ν x)),
        (fun x => Ad (u x) (v.2.2.1 x)), AdF u v.2.2.2).2.1 ν μ x := fun μ ν x => by
    show Ad (u x) (v.2.1 μ ν x) = -Ad (u x) (v.2.1 ν μ x)
    rw [hs μ ν x, Ad_neg]
  have hadmu' := hadmu
  rw [hgauge] at hadmu' h𝔟u
  refine term_congr_on l τ hR1 (fun p hp => ?_)
    (fun p hp => cubeFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g U v hv hs hadm A h𝔟1 p hp)
    (fun p hp _ => ?_)
  · rw [hgauge]
    exact cubeFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g _ _ hvu hsu hadmu' A' h𝔟u p hp
  · -- the pointwise invariance: `cubeFQ_gauge` with the covariance (vi) of `prop:parameter-field`
    have hρp : ∀ c, ‖restrLift σ' p c‖ < Real.exp κp := fun c => hp _
    obtain ⟨-, -, -, -, -, hvi, -⟩ := hPF (stepYc S n mw hmw' hC k) (finT σ') hσ' U (restrLift σ' p) v hv hs hadm hρp
    have hmem : ∀ c, (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) c ∈ G.lieC := fun c => rowsProj_mem hG _ _
    have hcov𝔟 := hvi u hGC h16 hadmu _ hmem (by simpa only [mul_assoc] using h𝔟)
    have h0n : 16 * (Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat))) ≤ c₁₂ := by
      have h : retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) ≤ 0 :=
        (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
      nlinarith only [h, h𝔟, mul_nonneg hE0 hn0, hE0]
    have hcov0 := hvi u hGC h16 hadmu (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) (fun _ => (G.lieCSubmodule hG).zero_mem)
      (by simpa only [mul_assoc] using h0n)
    rw [show rowAd (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) u (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) = (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) from by
      rw [show (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) = 0 from rfl, rowAd_zero]] at hcov0
    exact cubeFQ_gauge S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) u A A' p
      h𝔟cov hcov𝔟 hcov0

end Quad

end RetainedUnit
end CoreLean
