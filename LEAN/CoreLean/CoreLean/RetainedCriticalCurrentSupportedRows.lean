module

public import CoreLean.RetainedCriticalCurrentRowBox
public import CoreLean.RetainedCriticalCurrent

@[expose] public section

/-! The averaging row and its real and flat comparisons on a retained support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  BlockFormDirichlet LayerBump SFBounds BlockHolonomies RelativeAverage
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) logUnit V

/-- Each physical averaging site of a retained row belongs to its prescribed support. -/
theorem currentRow_support_mem (S : SeqDom) {W : Set Fine[S]} {U : Cfg[S]}
    (hW : CriticalCurrentSupport S W U) (c : LBond S)
    (hc : c ∈ retainedLayerBonds S (S.ef '' W)) {x : Fine[S]}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2) : x ∈ W := by
  have e := (mem_Xc_iff S c.property.1 (initialFine_inLat S c) c.val.2.2 x).mp hx
  rw [ef_initialFine] at e
  rcases e with h | h
  · exact (hW c hc).1 h
  · exact (hW c hc).2.1 h

/-- Every retained positive-scale row admits small logarithms on its two
endpoint blocks, using plaquettes of the support in the previous layer. -/
theorem currentRow_gauge_on_support (S : SeqDom) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {W : Set Fine[S]} (U : Cfg[S]) (hU : LatticeKappa.IsGField G U)
    (hW : CriticalCurrentSupport S W U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 / 4)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
      (εp * (a0 S / sp S.L S.k j)^2))
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) (hj : 0 < c.scale) :
    ∃ u : Fine[S] → GLN, (∀ x, u x ∈ G.carrier) ∧
      ∀ d : Bond (SequenceAverages.N0 S),
        d.site ∈ Xc S c.scale (initialFine S c) c.val.2.2 →
        d.plus ∈ Xc S c.scale (initialFine S c) c.val.2.2 →
        ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
          ‖X‖ ≤ 19 * Real.sqrt N * (S.L : ℝ)^2 * εp * ((S.L : ℝ)^c.scale)⁻¹ := by
  have hbox {x : Fine[S]} (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
      x ∈ W ∩ S.toDomSeq.Ω (c.scale - 1) :=
    ⟨currentRow_support_mem S hW c hc hx, rowBox_mem_prev S hRM c (Xc_subset_rowBox S c hx)⟩
  exact currentRow_gauge_logs S U hU hε hsmall c hj fun i κ x hx =>
    hP _ ((Nat.sub_le _ _).trans c.property.1) i κ x
      ⟨hbox hx.1, hbox hx.2.1, hbox hx.2.2.1, hbox hx.2.2.2⟩

/-- The gauged row has a flat comparison, is covariant, and preserves real
Lie data at a common uniform logarithm radius. -/
theorem supportedRow_analytic_bounds (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), S.L = L →
      (∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ (b : LBond S) (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
        (∀ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ∃ X : Mat,
          (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ)^b.scale)⁻¹) →
        (∀ A : Form[S],
          ‖Q[S, U.gauge u] A b - Q[S, oneC] A b‖ ≤
            C * ε * (((S.L : ℝ)^b.scale)^4)⁻¹ *
              ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖) ∧
        (∀ A : Form[S], Q[S, U.gauge u] (AdF1 u A) b = Ad (u (initialFine S b)) (Q[S, U] A b)) ∧
        (∀ A : Form[S], (∀ i x, A i x ∈ G.lie) → Q[S, U] A b ∈ G.lie) := by
  obtain ⟨d₀, C, hd₀, hC, hdiff⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL
  obtain ⟨d₁, hd₁, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL
  obtain ⟨d₂, hd₂, hreal⟩ := Qseq_mem_lie_of_box_logs_uniform_active G hGc hG L hL
  let d := min d₀ (min d₁ d₂)
  refine ⟨d, C, lt_min hd₀ (lt_min hd₁ hd₂), hC, ?_⟩
  intro S hSL hn U hU b u hu ε hε hle hlogs
  refine ⟨?_, hcov S hSL hn U b u hu hε (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) hlogs,
    hreal S hSL hn U hU b u hu hε (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) hlogs⟩
  intro A
  rw [qseq_rowIndex, qseq_rowIndex]
  exact hdiff S hSL hn (rowIndex_mem S b) (U.gauge u) hε (hle.trans (min_le_left _ _)) hlogs A

/-- Gauge covariance and the exact flat row give the retained row kernel
bound directly from its perturbation estimate. -/
theorem supportedRow_norm (S : SeqDom)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Cfg[S]) (b : LBond S) (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier)
    {d : ℝ} (hd : d ≤ 1)
    (hdiff : ∀ A : Form[S], ‖Q[S, U.gauge u] A b - Q[S, oneC] A b‖ ≤
      d * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖)
    (hcov : ∀ A : Form[S], Q[S, U.gauge u] (AdF1 u A) b = Ad (u (initialFine S b)) (Q[S, U] A b))
    (A : Form[S]) :
    ‖Q[S, U] A b‖ ≤ 3 * (((S.L : ℝ)^b.scale)^4)⁻¹ *
      ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖ := by
  have hunit (x : Fine[S]) (Z : Mat) : ‖Ad (u x) Z‖ = ‖Z‖ :=
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x)) Z
  have he : ‖Q[S, U.gauge u] (AdF1 u A) b‖ = ‖Q[S, U] A b‖ := by rw [hcov, hunit]
  have hsum : (∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖AdF1 u A e.2 e.1‖) =
      ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖ :=
    Finset.sum_congr rfl fun e _ => hunit e.1 _
  have hD := hdiff (AdF1 u A)
  have hF := Qat_one_le_active S (AdF1 u A) (rowIndex_mem S b) hn
  change ‖Qat S oneC (AdF1 u A) (rowIndex S b)‖ ≤
    2 * (((S.L : ℝ)^b.scale)^4)⁻¹ *
      ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖AdF1 u A e.2 e.1‖ at hF
  rw [← qseq_rowIndex, hsum] at hF
  rw [hsum] at hD
  rw [← he]
  let x := Q[S, U.gauge u] (AdF1 u A) b
  let y := Q[S, oneC] (AdF1 u A) b
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  refine htri.trans ((add_le_add hD hF).trans ?_)
  let t := (((S.L : ℝ)^b.scale)^4)⁻¹
  let k := ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ t * k by dsimp [t, k]; positivity)
  change d * t * k + 2 * t * k ≤ 3 * t * k
  nlinarith only [hm]

end

end CoreLean.RetainedVariational
