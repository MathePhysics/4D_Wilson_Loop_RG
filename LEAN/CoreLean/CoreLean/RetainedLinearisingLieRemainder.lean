module

public import CoreLean.RetainedConstraintRemainder
public import CoreLean.RetainedLandauOperatorsComplexAverage

@[expose] public section

/-! Complex Lie preservation of the nonlinear constraint on the physical layer chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
  RelativeAverage RegularAverages MultiscaleAverages BoxGeometry
  AxialStraightLattice BlockFormDirichlet BlockFormDirichlet.LayerBump
  SFBounds LatticePaths AverageHolo
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))
local notation "Nₗ[" S "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The actual nonlinear relative average has Lie values throughout the
small physical row chart. -/
theorem retainedConstraintRemainder_row_lie (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), S.L = L →
    ∀ (U : Config N (SequenceAverages.N0 S)) (c : LBond S),
      (∀ l, 4 * hS S + 4 ≤ Nₗ[S] l) →
    ∀ e : ℝ, 0 ≤ e → e ≤ ε → ∀ d : LayerAverageLevelData S U c e,
      (∀ l < c.scale, LatticeKappa.IsGField G (d.reference l)) →
      (∀ l < c.scale, ∀ i x, d.relative l i x ∈ G.lieC) →
    ∀ (A : Form1 N (SequenceAverages.N0 S)) t, 0 ≤ t → t ≤ ε →
      (∀ i x, A i x ∈ G.lieC) → (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      RemainderLink.Cseq S (fun _ => True) logUnit U c A ∈ G.lieC := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨εF, hεF, hForms⟩ := constraintLayerForm_analytic (N := N) h hh
  obtain ⟨εQ, hεQ, hQ⟩ := retained_landau_Qseq_complex_of_regional G hGc hG L
  choose r hr hStep using fun ρ : Fin 4 => relative_average_lieC G hGc h ρ
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).2 fun ρ _ => hr ρ
  let ε := min (min εF εQ) (r₀ / 4)
  have hε : 0 < ε := lt_min (lt_min hεF hεQ) (by positivity)
  have hεF' : ε ≤ εF := (min_le_left _ _).trans (min_le_left _ _)
  have hεQ' : ε ≤ εQ := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε ≤ r₀ / 4 := min_le_right _ _
  refine ⟨ε, hε, ?_⟩
  intro S hSL U c hn e he heε d hDg hDc A t ht htε hA hSize
  have hS : SequenceAverages.hS S = h := by simp [h, SequenceAverages.hS, hSL]
  let j := c.scale
  let μ := c.val.2.2
  let base := layerChartBase S c
  let q : ℝ := ((2 * SequenceAverages.hS S + 1 : ℕ) : ℝ)
  have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hInv (l : ℕ) : (q ^ (j - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq)
  have hrρ (ρ : Fin 4) : r₀ ≤ r ρ := Finset.inf'_le r (Finset.mem_univ ρ)
  have hFormSize := hForms S hS U c hn e he (heε.trans hεF') d A t ht (htε.trans hεF') hSize
  have hMem : ∀ l ≤ j, ∀ ρ x, RB (SequenceAverages.hS S) j μ l x ρ →
      constraintLayerForm U A l ρ (img (SequenceAverages.hS S) (base l) l x) ∈ G.lieC := by
    intro l
    induction l with
    | zero =>
      intro _ ρ x _
      change aC S • A ρ (img (SequenceAverages.hS S) (base 0) 0 x) ∈ G.lieC
      exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA _ _)
    | succ l ih =>
      intro hl ρ x hx
      have hlj : l < j := hl
      let y := img (SequenceAverages.hS S) (base l) l x
      let B := restrictF (constraintLayerForm U A l) (InBoxB y (SequenceAverages.hS S) ρ)
      have hB (ν : Fin 4) (z : Site (Nₗ[S] l)) (hz : BoxBond y (SequenceAverages.hS S) ρ ν z) :
          ‖constraintLayerForm U A l ν z‖ ≤ 2 * t * (q ^ (j - l))⁻¹ := by
        obtain ⟨v, hv, h₁, h₂, rfl⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 hz
        exact (hFormSize l hlj.le ν v ⟨hv,h₁,h₂⟩).1
      have hBs : ‖B‖ < r ρ := by
        have hM : 0 ≤ 2 * t * (q ^ (j - l))⁻¹ := by positivity
        have h₁ := norm_restrictF_box_le hM hB
        have h₂ := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) (hInv l)
        exact h₁.trans_lt (h₂.trans_lt (by linarith only [htε.trans hεr, hrρ ρ, hr ρ]))
      have hBC : ∀ ν z, B ν z ∈ G.lieC := by
        intro ν z
        by_cases hz : BoxBond y (SequenceAverages.hS S) ρ ν z
        · change restrictF (constraintLayerForm U A l) (InBoxB y (SequenceAverages.hS S) ρ) ν z ∈ G.lieC
          rw [restrictF_box_apply _ hz]
          obtain ⟨v, hv, h₁, h₂, rfl⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 hz
          exact ih hlj.le ν v ⟨hv,h₁,h₂⟩
        · change restrictF (constraintLayerForm U A l) (InBoxB y (SequenceAverages.hS S) ρ) ν z ∈ G.lieC
          rw [restrictF_box_apply' _ hz]
          exact (GaugeGroup.lieCSubmodule hG).zero_mem
      obtain ⟨hPlaq, hRel⟩ := d.boxBounds l hlj ρ x hx
      obtain ⟨hCurv, hRelSize, hSmall⟩ := d.small l hlj
      have hSmall' : d.curvature l + d.size l ≤ e := hSmall.trans (mul_le_of_le_one_right he (hInv l))
      have hc' : d.curvature l ≤ r ρ := by linarith only [hSmall', hRelSize, heε.trans hεr, hrρ ρ, hr ρ]
      have hs' : d.size l ≤ r ρ := by linarith only [hSmall', hCurv, heε.trans hεr, hrρ ρ, hr ρ]
      have hCore := @hStep ρ (Nₗ[S] l) inferInstance
      rw [← hS] at hCore
      have hBSize : ‖restrictF B (InBoxB y (SequenceAverages.hS S) ρ)‖ < r ρ := by
        change ‖restrictF (restrictF (constraintLayerForm U A l) (InBoxB y (SequenceAverages.hS S) ρ))
          (InBoxB y (SequenceAverages.hS S) ρ)‖ < r ρ
        rw [restrictF_restrictF]
        exact hBs
      have hmid := hCore (d.reference l) (hDg l hlj) (hn l) y
        (d.curvature l) (d.size l) hCurv hRelSize hc' hs' hPlaq (d.relative l) (hDc l hlj) hRel B hBC hBSize
      rw [constraintLayerForm_step U c hn d A hlj hx,
        LocalLevels.relLog_restrict ((by omega : 4 * SequenceAverages.hS S + 2 ≤ 4 * SequenceAverages.hS S + 4).trans (hn l))]
      exact hmid
  have hBase := crd_ef S c.property.1 (initialFine_inLat S c)
  rw [ef_initialFine] at hBase
  change crd S j c.val.2.1 = base j at hBase
  have hTop : img (SequenceAverages.hS S) (base j) j 0 = crd S j c.val.2.1 := (img_top S j _).trans hBase.symm
  have hBtop := hMem j le_rfl μ 0 (RB_top S j μ)
  rw [hTop] at hBtop
  have hLtop := hQ S hSL hn U c e he (heε.trans hεQ') d hDg hDc A hA
  rw [RemainderLink.Cseq, RemainderLink.Lseq_apply]
  exact (GaugeGroup.lieCSubmodule hG).sub_mem hBtop ((GaugeGroup.lieCSubmodule hG).smul_mem _ hLtop)

/-- Lie preservation of the retained remainder at all small regular pairs. -/
theorem retainedConstraintRemainder_lie_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      (2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
      (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ → (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
    ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ i x, A i x ∈ G.lieC) →
      (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A ≤ ε →
    ∀ c : retainedLayerBonds S ΩD,
      retainedConstraintRemainder ΩD (moveC U (truncD S (S.ef ⁻¹' ΩD) X)) A c ∈ G.lieC := by
  obtain ⟨ε, hε, hRows⟩ := retainedConstraintRemainder_row_lie G hGc hG L hL
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular_lie G hGc hconn L hL hε
  refine ⟨a, ε, ha, hε, ?_⟩
  intro S hSL hm hR hRM ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hXc hX hSmall A hAc hA c
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  obtain ⟨d⟩ := hData S hSL hR hn (retainedFluctuation_wideDom_of_isWide hWide) U α₀ hα₀ hU hReg
    X hXc α₁ hα₁ hX hSmall c.val
  exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (hRows S hSL _ c.val hn ε hε.le le_rfl d.val d.property.1
    d.property.2 A _ (constraintSize_nonneg A) hA hAc (constraintSize_le_on_support hRM A c.val))

end

end CoreLean.WalkLocal
