module

public import CoreLean.RetainedTripleSetLocality
public import CoreLean.RegionalAverageLevels
public import CoreLean.RetainedConstraintRemainderLocal
public import CoreLean.RetainedLinearisingLieRemainder

@[expose] public section

/-! The averaging chart of a triple whose pair is specified locally. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom Blocks SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump SmallFieldBlocks SFBounds RelativeAverage LatticePaths BlockHolonomies
  BoxGeometry AxialStraightLattice

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem retainedTripleSet_average_levels_zero (G : GaugeGroup N) (S : SeqDom)
    (V : Config N (SequenceAverages.N0 S)) {j : ℕ} (hj : j = 0)
    (y : Site (SequenceAverages.N0 S)) (hy : InLat S.L j y) (μ : Fin 4) (e : ℝ) :
    RegionalAverageLevelsLie G S V j y hy μ e := by
  subst j
  exact regional_average_levels_zero G S V y hy μ e

/-- Each relative average read by the triple gets its level data from
one actual row of the pair given on the set. -/
theorem retainedTripleSet_average_levels_lie (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM →
      4 * S.L ≤ S.R*S.L^S.mM →
      ∀ (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
        (εp α₁ : ℝ) (trivial : Prop),
        0 ≤ εp → (S.L : ℝ)^2 * εp ≤ c → 0 ≤ α₁ → (S.L : ℝ)*α₁ ≤ c →
        RetainedTripleSetBackground (G := G) Z V εp α₁ trivial →
        ∀ (c : retainedTripleSetRows Z), RegionalAverageLevelsLie G S V c.val.scale (initialFine S c.val)
          (initialFine_inLat S c.val) c.val.val.2.2 ε := by
  obtain ⟨a,ha,hLevels⟩ :=
    regional_average_levels_lie_of_scaled_plaquettes ((L-1)/2) (by omega) G hGc hε
  refine ⟨a/2,by positivity,?_⟩
  intro S hSL hm hRM Z V εp α₁ trivial hεp hεc hα₁ hαc hV c
  let b := c.val
  let y := initialFine S b
  let d := rowBox S b
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  have hh : hS S = (L-1)/2 := by simp only [hS,hSL]
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  by_cases hb : b.scale = 0
  · exact retainedTripleSet_average_levels_zero G S V hb y (initialFine_inLat S b) c.val.val.2.2 ε
  have hb₀ : 0 < b.scale := Nat.pos_of_ne_zero hb
  have hRM' : 2*S.L ≤ S.R*S.L^S.mM :=
    (Nat.mul_le_mul_right S.L (show 2 ≤ 4 by decide)).trans hRM
  obtain ⟨U,X,hU,hX,hMove,hPla,hVal⟩ := retainedTripleSet_row_reference hRM' V hV c
  have hrIndex := rowIndex_mem S b
  have hRegion (z : Fin 4 → ℤ) (hz : Rg (hS S) b.scale b.val.2.2 0 z) :
      let x := y + fun i => (z i : ZMod (SequenceAverages.N0 S))
      x ∈ S.toDomSeq.Ω (b.scale-1) ∧ x ∈ d := by
    intro x
    have hRow : x ∈ d := Xc_subset_rowBox S b (region_Xc S hrIndex z hz)
    exact ⟨S.mem_toDomSeq_Ω.2 (rowBox_mem_prev S hRM b hRow),hRow⟩
  have hP : PlaqBoundHS U (S.toDomSeq.Ω (b.scale-1) ∩ d)
      (εp / ((S.L : ℝ)^(b.scale-1))^2) := by
    intro i k x hx
    have hx' : PlaqIn (d ∩ S.toDomSeq.Ω (b.scale-1)) i k x :=
      ⟨hx.1.symm,hx.2.1.symm,hx.2.2.1.symm,hx.2.2.2.symm⟩
    have h := hPla (b.scale-1) ((Nat.sub_le _ _).trans b.property.1) i k x hx'
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    let q := (S.L : ℝ)^(b.scale-1)
    have hη : a0 S / sp S.L S.k (b.scale-1) = q⁻¹ := by
      change a0 S / (q*a0 S) = _
      field_simp [(a0_pos S).ne', (pow_pos hL (b.scale-1)).ne']
    rwa [hη,inv_pow,← div_eq_mul_inv] at h
  have hBase := regionalScaledPlaquettes_of_row_region S hb₀ y b.val.2.2 U
    (S.toDomSeq.Ω (b.scale-1) ∩ d) εp hRegion hP
  have hc : (S.L : ℝ)^2*εp ≤ a := hεc.trans (by linarith only [ha])
  have hcx : α₁*S.L < a := by linarith only [hαc,ha]
  exact hLevels S hh hn hGG b.scale y (initialFine_inLat S b) b.property.1 b.val.2.2 d U V X
    ((S.L : ℝ)^2*εp) α₁ hU hX (by positivity) hc hBase hα₁ hcx
    (fun i x hx hx₀ _ => hVal (b.scale-1) i x hx hx₀) hMove (fun _ => hRegion)

/-- The logarithm conditions of the regional chart give the good
principal-average chart at the actual retained row. -/
theorem retainedTripleSet_good_average_row (G : GaugeGroup N) (S : SeqDom)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (V : Config N (SequenceAverages.N0 S)) (b : LBond S) (ε : ℝ)
    (h : RegionalAverageLevelsLie G S V b.scale (initialFine S b) (initialFine_inLat S b) b.val.2.2 ε) :
    SFCov.QGood1 (hS S) S.mT S.k V b.scale b.val.2.2 (crd S b.scale b.val.2.1) := by
  let base := layerChartBase S b
  have hBase (l : ℕ) (hl : l < b.scale) :
      MultiscaleAverages.up (hS S) S.mT S.k l (base (l+1)) = base l :=
    LevelsBridge.base_up (hS S) S.mT S.k (c0Of S (initialFine_inLat S b)) b.scale l hl
      (hl.trans_le b.property.1)
  have hBoxes := h.2.1
  have hRB := RB_top S b.scale b.val.2.2
  have hQ := SFAnalytic.QGood1_of_averagingBoxesGood b.property.1 hn base hBase V hBoxes
    b.scale le_rfl b.val.2.2 0 hRB.1 hRB.2.1 hRB.2.2
  have hBasej : crd S b.scale b.val.2.1 = base b.scale := by
    have h := crd_ef S b.property.1 (initialFine_inLat S b)
    rwa [ef_initialFine] at h
  rw [show img (hS S) (base b.scale) b.scale 0 = crd S b.scale b.val.2.1 from
    (img_top S b.scale _).trans hBasej.symm] at hQ
  exact hQ

/-- The actual relative-average remainder on the layer bonds read by
the triple sends small Lie-valued forms to the same Lie algebra. -/
theorem retainedTripleSet_remainder_lie (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM →
      4 * S.L ≤ S.R*S.L^S.mM →
      ∀ (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
        (εp α₁ : ℝ) (trivial : Prop),
        0 ≤ εp → (S.L : ℝ)^2 * εp ≤ c → 0 ≤ α₁ → (S.L : ℝ)*α₁ ≤ c →
        RetainedTripleSetBackground (G := G) Z V εp α₁ trivial →
        ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ i x, A i x ∈ G.lieC) →
          (S.L : ℝ)*landauValueNorm (fun _ => 1) (-1) A ≤ r →
          ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z V A b ∈ G.lieC := by
  obtain ⟨r,hr,hLie⟩ := retainedConstraintRemainder_row_lie G hGc hG L hL
  obtain ⟨c,hc,hLevels⟩ := retainedTripleSet_average_levels_lie G hGc hconn L hL hr
  refine ⟨c,r,hc,hr,?_⟩
  intro S hSL hm hRM Z V εp α₁ trivial hεp hεc hα hαc hBg A hA hSmall b
  have hRM' : 2 * S.L ≤ S.R*S.L^S.mM :=
    (Nat.mul_le_mul_right S.L (show 2 ≤ 4 by decide)).trans hRM
  have hrm : 2 * (S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM'
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  obtain ⟨⟨d,hDg,hDc⟩⟩ := (hLevels S hSL hm hRM Z V εp α₁ trivial hεp hεc hα hαc hBg b).2.2
  let t := (S.L : ℝ)*landauValueNorm (fun _ => 1) (-1) A
  have ht : 0 ≤ t := constraintSize_nonneg A
  have hSize (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ layerAverageSupport S b.val) :
      b.val.ac * ‖A e.2 e.1‖ ≤ t := constraintSize_le_on_support hrm A b.val e he
  have h := hLie S hSL V b.val hn r hr.le le_rfl d hDg hDc A t ht hSmall hA hSize
  exact (G.lieCSubmodule hG).smul_mem _ h

end CoreLean.WalkLocal

end
