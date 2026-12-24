module

public import CoreLean.RetainedVariationalDataCovariance
public import CoreLean.RetainedInteriorAveragesStep
public import CoreLean.PropagatorsCorCovarianceCone
public import CoreLean.RetainedLandauBoxAxial

@[expose] public section

/-! Averaging charts and gauge covariance for the retained variational problem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages SFBounds
  RetainedGauge RelativeAverage BoxGeometry AxialStraightLattice AxialReference
  LatticePaths LatticeKappa RegularAverages LevelsBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

private theorem qGood_of_regional_boxes (S : SeqDom) (U : Cfg[S]) (n : ℕ) (hn : n ≤ S.k)
    (d : Fin 4) (c : Fin 4 → ℤ)
    (hBoxes : SFAnalytic.AveragingBoxesGood (baseOf (hS S) S.mT S.k c n) n d (averaged S U)) :
    SFCov.QGood1 (hS S) S.mT S.k U n d (baseOf (hS S) S.mT S.k c n n) := by
  let h := hS S
  let base := baseOf h S.mT S.k c n
  have hCone : ∀ l ≤ n, ∀ μ x, RB h n d l x μ →
      SFCov.QGood1 h S.mT S.k U l μ (img h (base l) l x) := by
    intro l
    induction l with
    | zero => intros; trivial
    | succ l ih =>
      intro hl μ x hx
      have hlt : l < n := by omega
      have hlk : l < S.k := hlt.trans_le hn
      have hup := LevelsBridge.up_img h S.mT S.k base l hlk (base_up h S.mT S.k c n l hlt hlk) x hx.1
      change (let z := up h S.mT S.k l (img h (base (l + 1)) (l + 1) x)
        GoodAt (averaged S U l) z h ∧ GoodAt (averaged S U l) (cPlus z μ h) h ∧
          LoopsGood (averaged S U l) z μ h ∧
          ∀ ν z', BoxBond z h μ ν z' → SFCov.QGood1 h S.mT S.k U l ν z')
      rw [hup]
      obtain ⟨h₀, h₁, h₂⟩ := hBoxes l hlt μ x hx.1 hx.2.1 hx.2.2
      refine ⟨h₀, h₁, h₂, fun ν z hz => ?_⟩
      have hSize := RetainedInteriorAveragesStep.level_size S hlk
      obtain ⟨x', hx', hx₀, hx₁, rfl⟩ := box_site hSize (base l) hx.1 hx.2.1 hx.2.2 hz
      exact ih hlt.le ν x' ⟨hx', hx₀, hx₁⟩
  have h0 : RB h n d n 0 d := by
    refine ⟨fun i => dvd_zero _, ?_, ?_⟩
    · intro i
      change -Hw h n n ≤ 0 ∧ (0 : ℤ) ≤ (if i = d ∨ i = d then Lz h ^ n else 0) + Hw h n n
      rw [Hw_self, neg_zero, add_zero]
      refine ⟨le_rfl, ?_⟩
      split_ifs
      · exact pow_nonneg (Lz_pos h).le _
      · exact le_rfl
    · intro i
      simp only [Rg, RegularAverages.InR, Hw_self, neg_zero, Pi.zero_apply, zero_add, add_zero,
        Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = d <;> simp [Pi.single_apply, hi, pow_nonneg (Lz_pos h).le]
  have H := hCone n le_rfl d 0 h0
  have hImg : img h (base n) n 0 = base n := by
    funext i
    simp [img, qt, ofs]
  rw [hImg] at H
  exact H

/-- **The logarithm charts of the variational derivative from the plaquettes of the rows** (Core,
`prop:relative-average-order`, its hypothesis on the plaquettes, under which (v) gives
`Q(U^u) Ad_u = Ad_u Q(U)`; `lem:layer-bonds`(ii)): below a threshold `δ` on `L² α`, the cone
condition `SFCov.QGood1` holds at every layer bond of a `G`-valued field whose plaquettes are
bounded on the regions read by the positive rows (`LayerConstraintRowPlaquettes`).

For a bond `c` of a layer of index `j` the blocks of `c` lie in `Ω_{j-1}` (`lem:layer-bonds`(ii)),
where the bound `α (a₀/a_{j-1})² = L² α (a₀/a_j)²` holds; the Core asks `α₀ ≤ c'₄` of
`prop:relative-average-order`, here `L² α ≤ δ`.  Only these plaquettes enter, so that the
statement applies to a field on a support continued by `1`
(`retained_support_nearby_chart_row_plaquettes`). -/
theorem variationalRowCharts_of_rowPlaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      IsGField G U → LayerConstraintRowPlaquettes S U α →
      ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.scale c.val.2.2
        (crd S c.scale c.val.2.1) := by
  classical
  obtain ⟨δ₁, hδ₁, hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  choose d hd hCore using fun μ : Fin 4 => core_good (N := N) h μ
  let d₀ := Finset.univ.inf' Finset.univ_nonempty d
  have hd₀ : 0 < d₀ := (Finset.lt_inf'_iff _).2 fun μ _ => hd μ
  refine ⟨min δ₁ (d₀ / 2), lt_min hδ₁ (by positivity), ?_⟩
  intro S hEq hRM U α hα hSmall hU hP c
  subst h
  let n := c.scale
  let μ := c.val.2.2
  let t := δ₁ / (S.L : ℝ)
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have ht : 0 < t := div_pos hδ₁ hL
  have ht' : (S.L : ℝ) * t ≤ δ₁ := by dsimp only [t]; rw [mul_div_cancel₀ _ hL.ne']
  have hSize (l : ℕ) (hl : l < S.k) := RetainedInteriorAveragesStep.level_size S hl
  obtain ⟨b, hBase, hLevels⟩ := hChart S rfl hSize hRM U α t hα
    (hSmall.trans (min_le_left _ _)) hU ht.le ht' 0 (by simpa using ht) c (hP c)
  let base := baseOf (hS S) S.mT S.k b n
  let V := VBchain (hS S) S.mT S.k G U
  have hBoxes : SFAnalytic.AveragingBoxesGood base n μ (averaged S U) := by
    intro l hl ρ x hx hx₀ hx₁
    let y := img (hS S) (base l) l x
    have hlk : l < S.k := hl.trans_le c.property.1
    have hSize' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := by have := hSize l hlk; omega
    have h₀ : 0 ≤ 2 * ((S.L : ℝ)^2 * α) := by positivity
    have hη : 2 * ((S.L : ℝ)^2 * α) ≤ d ρ := by
      have hdρ : d₀ ≤ d ρ := Finset.inf'_le _ (Finset.mem_univ ρ)
      have h := hSmall.trans (min_le_right δ₁ (d₀ / 2))
      linarith
    have hP' (ν κ : Fin 4) (z : Site (nn (hS S) S.mT S.k l))
        (hz : PlaqIn (boxR y (loD (hS S)) (hiD (hS S) ρ ρ)) ν κ z) :
        hs ((plaq (V l) ν κ z : Mat) - 1) ≤ 2 * ((S.L : ℝ)^2 * α) := by
      have H := hLevels.2.1 l hl ρ x ⟨hx, hx₀, hx₁⟩ ν κ z hz
      refine H.trans ?_
      have hL' : 1 ≤ Lreal[hS S] := by rw [← L_eq S]; exact_mod_cast S.Lpos
      have hp : ((Lreal[hS S] ^ 2)⁻¹) ^ (n - l) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL'))
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hp) (by norm_num)
    have hCore' := hCore ρ (V l) (IsGField.gauge (VBchain_mem _ _ _ G hGc U hU l))
      (hSize l hlk) y (2 * ((S.L : ℝ)^2 * α)) 0 h₀ le_rfl hη (hd ρ).le hP' 0 (by simp)
    have hLocal (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) (hz : BoxBond y (hS S) ρ ν z) :
        averaged S U l ν z = V l ν z := by
      obtain ⟨x', hx', ha, hb, rfl⟩ := box_site (hSize l hlk) (base l) hx hx₀ hx₁ hz
      exact (hLevels.1 l hl.le ν x' ⟨hx', ha, hb⟩).1
    have hGood : GoodAt (V l) y (hS S) ∧ GoodAt (V l) (cPlus y ρ (hS S)) (hS S) ∧
        LoopsGood (V l) y ρ (hS S) := by
      rw [← moveC_zero (V l)]
      exact ⟨hCore'.1, hCore'.2.1, hCore'.2.2.1⟩
    exact ⟨(goodAt_local hSize' (fun ν z hz hz' => hLocal ν z ⟨Or.inl hz, Or.inl hz'⟩)).2 hGood.1,
      (goodAt_local hSize' (fun ν z hz hz' => hLocal ν z
        ⟨Or.inr (bp_of_bm_plus hSize' hz), Or.inr (bp_of_bm_plus hSize' hz')⟩)).2 hGood.2.1,
      (loopsGood_local hSize' (fun ν z hz hz' => hLocal ν z ⟨hz, hz'⟩)).2 hGood.2.2⟩
  rw [← hBase]
  exact qGood_of_regional_boxes S U n c.property.1 μ b hBoxes

/-- The logarithm charts of the variational derivative follow from the
scaled plaquette bounds on the same retained sequence. -/
theorem variationalRowCharts_of_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
      ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.scale c.val.2.2
        (crd S c.scale c.val.2.1) := by
  obtain ⟨δ, hδ, hCharts⟩ := variationalRowCharts_of_rowPlaquettes G hGc h hh
  exact ⟨δ, hδ, fun S hS hRM U α hα hSmall hU hP ↦
    hCharts S hS hRM U α hα hSmall hU (LayerConstraintRowPlaquettes.of_layers S U α hP)⟩

/-- **The critical condition is gauge covariant under the cone condition** (Core,
`lem:problem-covariance`, the critical clause): if `SFCov.QGood1` holds at every layer bond of `U`,
then `Q(U^u) Ad_u = Ad_u Q(U)` (`SFCov.Qseq_gauge_loc_active`), and a critical field `U` has a
critical transform `U^u` for every `G`-valued `u` (`CriticalField.gauge_of_rows`). -/
theorem CriticalField.gauge_of_qGood1 {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {U : Cfg[S]} (h : CriticalField S hG U) (hComplex : G.carrier ≤ G.complexified)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.scale c.val.2.2
      (crd S c.scale c.val.2.1))
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    CriticalField S hG (U.gauge u) := by
  refine h.gauge_of_rows hComplex u hu fun A c => ?_
  refine SFCov.Qseq_gauge_loc_active S U u (fun x X => ?_)
    (fun l hl => RetainedInteriorAveragesStep.level_size S hl) hg A c
  rw [GaugeGroup.opNorm_Ad (hu x)]
  linarith only [norm_nonneg X]

/-- The gauge action on the actual regular data fibre preserves the
action, stationarity, minima and regularity of the data. -/
theorem retained_problem_covariance (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      ∀ (V : LBond S → GLN) (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) →
      let V' := gaugeLayerData S V u
      let F := DataFibre S G V ∩ {U | RegularField S hG U α}
      Set.BijOn (fun U : Cfg[S] => U.gauge u) F
        (DataFibre S G V' ∩ {U | RegularField S hG U α}) ∧
      (∀ U : Cfg[S], action (U.gauge u) = action U) ∧
      (∀ U ∈ F, CriticalField S hG U → CriticalField S hG (U.gauge u)) ∧
      (∀ U, MinimalField S hG α V U → MinimalField S hG α V' (U.gauge u)) ∧
      (∀ ε, RegularData S V ε → RegularData S V' ε) ∧
      (RetainedAxialRepresentative.FixesDetermining S u → ∀ U ∈ F,
        U.gauge u ∈ F ∧ (CriticalField S hG U → CriticalField S hG (U.gauge u)) ∧
          (MinimalField S hG α V U → MinimalField S hG α V (U.gauge u))) := by
  obtain ⟨δ, hδ, hCharts⟩ := variationalRowCharts_of_plaquettes G hGc h hh
  have hComplex : G.carrier ≤ G.complexified :=
    AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨δ, hδ, ?_⟩
  intro S hS hRM α hα hSmall V u hu V' F
  have hBij := regularFibre_gauge_bijOn S hG hComplex V α u hu
  have hCrit (U : Cfg[S]) (hU : U ∈ F) (hC : CriticalField S hG U) :
      CriticalField S hG (U.gauge u) := by
    have hReg : RegularField S hG U α := hU.2
    exact hC.gauge_of_qGood1 hComplex
      (hCharts S hS hRM U α hα hSmall hReg.1 fun j hj => (hReg.2 j hj).1) u hu
  have hMin (U : Cfg[S]) (hU : MinimalField S hG α V U) :
      MinimalField S hG α V' (U.gauge u) := hU.gauge hComplex u hu
  refine ⟨hBij, fun U => action_gauge U u, hCrit, hMin, fun ε hV => hV.gauge hRM u hu, ?_⟩
  intro hFix U hU
  have hData : V' = V := calc
    V' = layerData S (U.gauge u) := by rw [layerData_gauge, hU.1.2]
    _ = layerData S U := RetainedGauge.layerData_gauge_fixing_determining S U u hFix
      ((by omega : S.L ≤ 2 * S.L).trans hRM)
    _ = V := hU.1.2
  refine ⟨?_, hCrit U hU, ?_⟩
  · have he := hBij.1 hU
    change U.gauge u ∈ DataFibre S G V' ∩ {U | RegularField S hG U α} at he
    rwa [hData] at he
  · intro hU'
    rw [← hData]
    exact hMin U hU'

end

end CoreLean.RetainedVariational
