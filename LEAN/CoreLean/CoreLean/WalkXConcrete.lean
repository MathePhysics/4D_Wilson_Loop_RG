/-
The kernel of the given `X = Q'G'^2Q'^*` on the data at the walk configuration (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse), on the fine model: `X` of the concrete layer carried to the site
functions (`XgD`) factors as `Q'(πG')^2Q'^*` with `π = a₀²π_𝔤` (`Gp_eq`, `Gp'_univ`, `inverse_toCLM_apply`), and
`X_BB` gives its kernel from the block bound of `G'` (`Gp_ker`), the pointwise bounds of `π` (`opNorm_proj_le`), of
`Q'` (`Qpseq_eq`, `avgW_norm_le`), and of `Q'^*` (`QpseqStar_eq`, `QpStar_nrmB_le`).

* `XgD`, `XgD_eq`, `X_BB_fine`, `X_kernel`.
-/
module

public import CoreLean.WalkLocalCData

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The given `X` carried to the sites**: `extB πQ'G'^2Q'^* RpL`. -/
def XgD (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  extBL S ∘ₗ piFun hG (SequenceIndex.BPt S) ∘ₗ
    Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) ∘ₗ
    RpL S

/-- **`X = Q'(πG')^2Q'^*`** with `π = a₀²π_𝔤` and `G' = Δ'_𝖺(𝐔)^{-1}`. -/
lemma XgD_eq (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) = DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hΔ : IsUnit (DeltaC S U)) :
    ⇑(XgD S hG U) =
      (fun g => extB S (piFun hG (SequenceIndex.BPt S) (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U g))) ∘
        (((fun v => ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) ∘
            (fun v => Ring.inverse (DeltaC S U) v)) ∘
          ((fun v => ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) ∘
            (fun v => Ring.inverse (DeltaC S U) v))) ∘
        (fun f => QpStar S (Wf S U) (extB S (RpL S f))) := by
  have hT1 : IsUnit (DeltaS S.toDomSeq U (Wf S U)) := hΔ.map ContinuousLinearMap.toLinearMapRingHom
  have hK : IsUnit (CompressedInverse.ckern (piD Set.univ) (DeltaS S.toDomSeq U (Wf S U))) := by
    unfold CompressedInverse.ckern; rw [piD_univ]; simpa using hT1
  have hGp : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v) := fun v => by
    rw [Gp_eq S hG U Set.univ hcomm hK, LinearMap.smul_apply, Module.End.mul_apply, Gp'_univ,
      inverse_toCLM_apply S U hΔ v]
  funext f
  show extB S (piFun hG _ (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
    (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
      (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S f)))))) = _
  rw [QpseqStar_eq S U, hGp, hGp]
  rfl

/-- **The kernel of `Q'(a²π_𝔤G')^2Q'^*` on the data of a sequence `T`**, from the block bound of `G'` on the blocks of
`T` and the transports of `T`; `X_kernel` (the given sequence, `G' = Δ'_𝖺(𝐔)^{-1}`) and `Xq_kernel` (the local
sequence of a cube, the Dirichlet `G'_□`) are its two instances. -/
theorem X_BB_fine (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    (G' : (Site (SequenceAverages.N0 T) → Mat) → (Site (SequenceAverages.N0 T) → Mat)) {a : ℝ} (ha : 0 < a)
    (hWS : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {BG ρ c : ℝ} (hBG : 0 ≤ BG) (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hGk : ∀ (μ : Site (SequenceAverages.N0 T) → Mat) (y : Bp T),
      nrmB T (G' μ) y ≤
        BG * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y.1) * ∑ y' : Bp T, Real.exp (-(ρ * T.dF y.1 y'.1)) * nrmB T μ y')
    (hε : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ 1 / 2 * ρ / 2)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(1 / 2 * ρ / 2 * dB T y z)) ≤ c) :
    BB (aB T) (dB T)
      ((fun g => extB T (piFun hG (SequenceIndex.BPt T) (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U g))) ∘
        (((fun v => ((a : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) ∘ G') ∘
          ((fun v => ((a : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) ∘ G')) ∘
        (fun f => QpStar T (Wf T U) (extB T (RpL T f))))
      (nrmD T) (nrmD T) Finset.univ Finset.univ
      (Real.sqrt N * 2 * (c * (T.L : ℝ) ^ (2 : ℤ).natAbs *
        ((a ^ 2 * Real.sqrt N * BG) * (a ^ 2 * Real.sqrt N * BG)) * 2))
      (2 + 2) ((1 - 1 / 2) * ρ) := by
  have ha0 := ha
  have hsN := Real.sqrt_nonneg (N : ℝ)
  refine X_BB T _ _ _ _ hBG hρ (by positivity) (by positivity) hc ?_ ?_ ?_ ?_ hε hsum
  · -- the block bound of `G'`
    intro μ y
    refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
    refine (hGk μ y).trans (le_of_eq ?_)
    unfold aB dB
    rw [show ((T.L : ℝ) ^ (T.toDomSeq).sc y.1) ^ (2 : ℤ) = (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y.1) by
      rw [zpow_ofNat, ← pow_mul, mul_comm]]
  · -- `π = a₀²π_𝔤`
    intro v y
    refine nrmB_le_of (by have := nrmB_nonneg v y; positivity) fun x hx => ?_
    show ‖((a : ℝ) : ℂ) ^ 2 • (piF0 hG Set.univ v) x‖ ≤ _
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hpx : (piF0 hG Set.univ v) x = piProj hG (v x) := by simp [piF0, Set.indicator_apply]
    rw [hpx]
    calc (a) ^ 2 * ‖piProj hG (v x)‖ ≤ (a) ^ 2 * (Real.sqrt N * ‖v x‖) :=
          mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) (by positivity)
      _ ≤ (a) ^ 2 * (Real.sqrt N * nrmB T v y) := by
          gcongr; exact norm_le_nrmB v y hx
      _ = _ := by ring
  · -- `Q'`
    intro g y
    show ‖extB T (piFun hG _ (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U g)) y.1‖ ≤ _
    rw [show extB T (piFun hG _ (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U g)) y.1 =
      piProj hG (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U g (toBP T y.1 y.2)) from dif_pos y.2,
      Qpseq_eq T U g, ptOfBP_toBP T y.1 y.2]
    refine (opNorm_proj_le hG _).trans ?_
    have h := avgW_norm_le T (Wf T U) y (fun x hx Z => (hWS y.1 y.2 x hx Z).1) g
    calc Real.sqrt N * ‖avgW T.toDomSeq (Wf T U) y.1 g‖ ≤ Real.sqrt N * (2 * nrmB T g y) :=
          mul_le_mul_of_nonneg_left h hsN
      _ = _ := by ring
  · -- `Q'^*`
    intro f y
    exact QpStar_nrmB_le T (Wf T U) y (fun x hx Z => (hWS y.1 y.2 x hx Z).2) f

/-- **The kernel of the given `X` on the data.** -/
theorem X_kernel (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) = DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hΔ : IsUnit (DeltaC S U))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {BG ρ c : ℝ} (hBG : 0 ≤ BG) (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hGk : ∀ (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
      nrmB S (Ring.inverse (DeltaC S U) μ) y ≤
        BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ∑ y' : Bp S, Real.exp (-(ρ * S.dF y.1 y'.1)) * nrmB S μ y')
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c) :
    BB (aB S) (dB S) (XgD S hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ
      (Real.sqrt N * 2 * (c * (S.L : ℝ) ^ (2 : ℤ).natAbs *
        (((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * BG) * ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * BG)) * 2))
      (2 + 2) ((1 - 1 / 2) * ρ) := by
  rw [XgD_eq S hG U hcomm hΔ]
  exact X_BB_fine S hG U (fun v => Ring.inverse (DeltaC S U) v) (SequenceAverages.a0_pos S) hWS hBG hρ hc hGk hε hsum

end WalkLocal
end CoreLean

end
