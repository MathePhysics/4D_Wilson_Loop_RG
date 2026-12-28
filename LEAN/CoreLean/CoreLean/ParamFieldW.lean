module

public import CoreLean.ParamBackground

@[expose] public section

/-!
# `prop:parameter-field`(vi): the inputs at an admissible quadruple

The constants of the holomorphy of the rows (`retainedTripleSet_row_joint`) and of the levels of the averages
(`retainedTripleSet_average_levels_lie`) as properties of numbers depending on `G` and `L` only (`PFRowConsts`,
`PFLevelConsts`); at a quadruple admissible on `Y(σ)` they give the charts `QGood1` at the rows of `Z(σ)` and the
holomorphy of the remainder at a row on the forms with `a_c‖A(e)‖ ≤ r` (`pf_rows_at`). The action of a gauge
transformation on a moved quadruple (`quad_move_gauge`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The constants of the holomorphy of the rows of a triple (`retainedTripleSet_row_joint`). -/
def PFRowConsts (G : GaugeGroup N) (L : ℕ) (c r : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (Z Y : Set (Tor (ellT S.L S.mT))) (εp α₁ : ℝ) (trivial : Prop),
    (∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y) →
    0 ≤ εp → (S.L : ℝ) ^ 2 * εp ≤ c → 0 ≤ α₁ → (S.L : ℝ) * α₁ ≤ c →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Config N (SequenceAverages.N0 S)) (q₀ : E),
      (∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → AnalyticAt ℂ (fun q => ((V q i x : GLN) : Mat)) q₀) →
      RetainedTripleSetBackground (G := G) Z (V q₀) εp α₁ trivial →
      ∀ b : retainedTripleSetRows Z,
        (∀ A B : Form1 N (SequenceAverages.N0 S),
          AnalyticAt ℂ (fun q => retainedTripleSetQuadratic Z (V q) A B b) q₀) ∧
        ∀ (A : Form1 N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → t ≤ r →
          (∀ e ∈ layerAverageSupport S b.val, b.val.ac * ‖A e.2 e.1‖ ≤ t) →
          AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) =>
            retainedTripleSetRemainder Z (V p.1) p.2 b) (q₀, A)

theorem pfRowConsts_exists (G : GaugeGroup N) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (L : ℕ) (hL : 3 ≤ L) : ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ PFRowConsts G L c r :=
  retainedTripleSet_row_joint G hGc hconn L hL

/-- The constants of the levels of the averages read by a triple (`retainedTripleSet_average_levels_lie`). -/
def PFLevelConsts (G : GaugeGroup N) (L : ℕ) (c : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (εp α₁ : ℝ) (trivial : Prop),
      0 ≤ εp → (S.L : ℝ) ^ 2 * εp ≤ c → 0 ≤ α₁ → (S.L : ℝ) * α₁ ≤ c →
      RetainedTripleSetBackground (G := G) Z V εp α₁ trivial →
      ∀ (c : retainedTripleSetRows Z), SFBounds.RegionalAverageLevelsLie G S V c.val.scale
        (BlockFormDirichlet.LayerBump.initialFine S c.val)
        (BlockFormDirichlet.LayerBump.initialFine_inLat S c.val) c.val.val.2.2 1

theorem pfLevelConsts_exists (G : GaugeGroup N) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (L : ℕ) (hL : 3 ≤ L) : ∃ c : ℝ, 0 < c ∧ PFLevelConsts G L c :=
  retainedTripleSet_average_levels_lie G hGc hconn L hL one_pos

section Quadruples

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- `Ad_u` on the entries `(A', K, ψ, p)` of a moved quadruple. -/
def adQ (u : Site (SequenceAverages.N0 S) → GLN)
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) :=
  (AdF1 u v.1, AdF2 u v.2.1, AdF0 u v.2.2.1, AdF1 u v.2.2.2)

omit [NeZero N] in
/-- **The transform of a moved quadruple** is the moved quadruple of the transformed configuration and entries. -/
theorem quad_move_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    (Quad.move U v).gauge u = Quad.move (U.gauge u) (adQ u v) := by
  have h1 : (AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • v.1)).gauge u =
      AverageHolo.moveC (U.gauge u) (((SequenceAverages.a0 S : ℝ) : ℂ) • AdF1 u v.1) := by
    rw [← RelativeAverage.moveC_gauge]
    congr 1
    funext μ x
    simp only [RelativeAverage.AdF, AdF1, Pi.smul_apply, Ad_smul]
  have h1' : (Quad.move U v).U.gauge u =
      AverageHolo.moveC (U.gauge u) (((SequenceAverages.a0 S : ℝ) : ℂ) • (adQ u v).1) := h1
  show (⟨_, _, _, _⟩ : Quad S N) = ⟨_, _, _, _⟩
  rw [h1']
  rfl

theorem lieCQuad_adQ {G : GaugeGroup N} (hG : G.LieInput) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified)
    {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)} (hv : LieCQuad G v) : LieCQuad G (adQ u v) :=
  ⟨fun μ x => GaugeGroup.Ad_mem_lieC hG (hu x) (hv.1 μ x),
    fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hu x) (hv.2.1 μ ν x),
    fun x => GaugeGroup.Ad_mem_lieC hG (hu x) (hv.2.2.1 x),
    fun μ x => GaugeGroup.Ad_mem_lieC hG (hu x) (hv.2.2.2 μ x)⟩

/-- **The charts and the holomorphy of the rows at an admissible quadruple.** -/
theorem pf_rows_at {G : GaugeGroup N} {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL)
    (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ) (hM3 : 3 ≤ S.mM)
    (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) {ccube cE γ β : ℝ} {RX : ℕ} (hc512 : ccube ≤ 1 / 512)
    (hc0 : 0 ≤ ccube)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))} {Φ : Quad S N}
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ) :
    (∀ b : retainedTripleSetRows (ZSigma hD m n Yc σ),
      SFCov.QGood1 (hS S) S.mT S.k Φ.U b.val.1.1 b.val.1.2.2 (crd S b.val.1.1 b.val.1.2.1)) ∧
    ∀ (b : retainedTripleSetRows (ZSigma hD m n Yc σ)) (A : Form1 N (SequenceAverages.N0 S)),
      (∀ e ∈ layerAverageSupport S b.val, b.val.ac * ‖A e.2 e.1‖ ≤ rJ) →
      AnalyticAt ℂ (fun A => retainedTripleSetRemainder (ZSigma hD m n Yc σ) Φ.U A b) A := by
  have hm : 2 ≤ S.mM := by omega
  have hR4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have h : (4 * S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by push_cast at hRM4 ⊢; linarith only [hRM4]
    exact_mod_cast h
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  have hBg := triple_background hD hR' h12 hc512 hadm False not_false
  have h0 : (0 : ℝ) ≤ 10 * (S.L : ℝ) ^ 2 * ccube := by positivity
  have h0' : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 * ccube := by positivity
  refine ⟨fun b => ?_, fun b A hA => ?_⟩
  · exact retainedTripleSet_good_average_row G S hn Φ.U b.val 1
      (hLev S rfl hm hR4 _ Φ.U _ _ False h0 hcL1 h0' hcL2 hBg b)
  · have h := (hRow S rfl hm hR4 _ Set.univ _ _ False (fun _ _ => Set.subset_univ _) h0 hcJ1 h0' hcJ2
      (E := ℂ) (fun _ => Φ.U) 0 (fun _ _ _ => analyticAt_const) hBg b).2 A rJ hrJ.le le_rfl hA
    have hc : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) => ((0 : ℂ), A)) A :=
      analyticAt_const.prod analyticAt_id
    have h2 := h.comp hc
    exact h2

end Quadruples

end WalkFamilies
end CoreLean
