module

public import CoreLean.RetainedCriticalRegularAxialLink
public import CoreLean.RetainedAxialSmallness

@[expose] public section

/-! The sharper observation data bound on exterior lower blocks. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths LatticeKappa RelativeAverage RetainedGauge RetainedInteriorStraddling
  RetainedAxialSmallness RetainedCloseTransports AxialReference BlockPaths
  SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The one-step estimate at the identity reads only the two
actual lower blocks and their top bond average. -/
theorem critical_regular_inner_links [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (i : Fin 4) (α δ : ℝ),
      let B := twoBlocks y h i
      let L : ℝ := (2 * h + 1 : ℕ)
      4 * h + 4 ≤ n → 0 ≤ α → L ^ 2 * α + δ ≤ cax →
      LocalGaugeField G B V → BlockHolonomies.PlaqBoundHS V B α →
      (∀ p : Pts h, trans V y h p = 1) →
      (∀ p : Pts h, trans V (nextCentre y h i) h p = 1) →
      ‖(avgM V y i h : Mat) - 1‖ ≤ δ →
      ∀ b : Bond n, b.site ∈ B → b.plus ∈ B →
        ‖(V.val b : Mat) - 1‖ ≤ 59 * Real.sqrt N * (L ^ 2 * α) + δ := by
  obtain ⟨cax, hcax, hAxial⟩ := retained_axial_smallness_mean G hGc h hh
  refine ⟨cax, hcax, ?_⟩
  intro n _ V y i α δ B L hn hα hSmall hV hP hAx₀ hAx₁ hTop b hb hb'
  let W := extend B V
  have hW : IsGField G W := extend_isGField hV
  have h₀ : IsGField G (oneC : Config N n) := fun _ _ => G.carrier.one_mem
  have hα₀ : 0 ≤ L ^ 2 * α := mul_nonneg (sq_nonneg _) hα
  have hScale : L ^ 2 * α / L ^ 2 = α := by
    field_simp [show L ≠ 0 from (by dsimp [L]; positivity : 0 < L).ne']
  have hCurv₀ : BlockHolonomies.PlaqBoundHS (oneC : Config N n) B (L ^ 2 * α / L ^ 2) := by
    intro i k x hx
    simpa only [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, hScale] using hα
  have hCurv : BlockHolonomies.PlaqBoundHS W B (L ^ 2 * α / L ^ 2) := by
    intro i k x hx
    rw [hScale, show plaq W i k x = plaq V i k x from extend_plaq V hx]
    exact hP i k x hx
  have hM : avgM W y i h = avgM V y i h := by
    have hBox (x : Site n) (hx : Bm y h x ∨ Bp y h i x) : x ∈ B :=
      ⟨rep y h x, hx.elim inBox_M inBox_P, (StraightExtension.ofs_rep y h x).symm⟩
    exact avgM_local (by omega) fun d x hx hx' =>
      extend_val V ⟨x, d, true⟩ (hBox _ hx) (hBox _ hx')
  have hTop' : ‖((avgM W y i h * (avgM (oneC : Config N n) y i h)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ := by
    have hAvg₀ : avgM (oneC : Config N n) y i h = 1 := avgM_oneC y i h
    rw [hM, hAvg₀, _root_.inv_one, mul_one]
    exact hTop
  have hTransport (z : Site n) (hz : block z h ⊆ B) (hAx : ∀ p : Pts h, trans V z h p = 1) :
      ∀ p, blockTransport .mean W z h p = blockTransport .mean (oneC : Config N n) z h p := by
    intro p
    change trans (extend B V) z h p = trans (oneC : Config N n) z h p
    rw [extend_trans_of_subset V z h p hz, trans_oneC]
    exact hAx p
  have h := hAxial (oneC : Config N n) W y i (L ^ 2 * α) δ hn h₀ hW hα₀ hSmall hCurv₀ hCurv
    (hTransport y (left_subset y h i) hAx₀)
    (hTransport (nextCentre y h i) (right_subset y h i) hAx₁)
    hTop' b hb hb'
  have hOne : (oneC : Config N n).val b = 1 := by
    obtain ⟨x, d, e⟩ := b
    cases e <;> simp [Config.val, oneC]
  rwa [hOne, _root_.inv_one, mul_one, show W.val b = V.val b from extend_val V b hb hb'] at h

/-- When both ends have the same parent, the local one-block estimate
uses only that exterior block. -/
theorem critical_regular_inner_same_block [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (α : ℝ),
      let B := block y h
      let L : ℝ := (2 * h + 1 : ℕ)
      0 ≤ α → L ^ 2 * α ≤ cax →
      LocalGaugeField G B V → BlockHolonomies.PlaqBoundHS V B α →
      (∀ p : Pts h, trans V y h p = 1) →
      ∀ (m : Fin 4 → ℤ) (i : Fin 4), InM h m → InM h (m + Pi.single i 1) →
        ‖(V i (ofs y m) : Mat) - 1‖ ≤ 59 * Real.sqrt N * (L ^ 2 * α) := by
  obtain ⟨cax, hcax, hAxial⟩ := retained_axial_smallness_one_block G hGc h hh
  refine ⟨cax, hcax, ?_⟩
  intro n _ V y α B L hα hSmall hV hP hAx m i hm hm'
  let W := extend B V
  have hW : IsGField G W := extend_isGField hV
  have hOne : IsGField G (oneC : Config N n) := fun _ _ => G.carrier.one_mem
  have hα₀ : 0 ≤ L ^ 2 * α := mul_nonneg (sq_nonneg _) hα
  have hDen : L ≠ 0 := (by dsimp [L]; positivity : 0 < L).ne'
  have hScale : L ^ 2 * α / L ^ 2 = α := by field_simp [hDen]
  have hP₀ : BlockHolonomies.PlaqBoundHS (oneC : Config N n) B (L ^ 2 * α / L ^ 2) := by
    intro i k x hx
    rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, hScale]
    exact hα
  have hPW : BlockHolonomies.PlaqBoundHS W B (L ^ 2 * α / L ^ 2) := by
    intro i k x hx
    rw [hScale, show plaq W i k x = plaq V i k x from extend_plaq V hx]
    exact hP i k x hx
  have hTransfer (p : Pts h) : blockTransport .mean W y h p =
      blockTransport .mean (oneC : Config N n) y h p := by
    change trans (extend B V) y h p = trans (oneC : Config N n) y h p
    rw [extend_trans_of_subset V y h p (Set.Subset.rfl), trans_oneC]
    exact hAx p
  have h := hAxial .mean (oneC : Config N n) W y (L ^ 2 * α) hOne hW hα₀ hSmall
    hP₀ hPW hTransfer m i hm hm'
  let b : Bond n := ⟨ofs y m, i, true⟩
  have hb : b.site ∈ B := ⟨m, hm, rfl⟩
  have hb' : b.plus ∈ B := by
    change ofs y m + unit _ i ∈ B
    rw [← RegularAverages.ofs1]
    exact ⟨m + Pi.single i 1, hm', rfl⟩
  have hOneVal : (oneC : Config N n).val b = 1 := rfl
  change ‖((W.val b * ((oneC : Config N n).val b)⁻¹ : Matˣ) : Mat) - 1‖ ≤ _ at h
  rwa [hOneVal, _root_.inv_one, mul_one, show W.val b = V.val b from extend_val V b hb hb'] at h

/-- A region that projects wholly into the preceding layer reads the
small plaquettes of the prescribed data even after the observation gauge. -/
theorem critical_regular_periodic_prescribed_region_on [NeZero N] (G : GaugeGroup N)
    (S T : SeqDom) (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (j : ℕ) (hj : j ≤ T.k)
    (w : Site (SequenceAverages.N0 T) → Matˣ) (hw : ∀ x, w x ∈ G.carrier)
    {ε : ℝ} (hε : 0 ≤ ε) {Z : Set (Tor (ellT S.L S.mT))} (hData : RegularDataOn S Z (layerData S U) ε)
    (hGroup : ∀ c, layerData S U c ∈ G.carrier)
    (P : Set (Level[T, j])) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    (∀ x ∈ P, levelPoint S j (red j x) ∈ S.Γ j ∩ Z) →
    LocalGaugeField G P (averaged T (V.gauge w) j) ∧
      BlockHolonomies.PlaqBoundHS (averaged T (V.gauge w) j) P ε := by
  intro red V hP
  let Y := averaged T V j
  let wj := w ∘ SFCov.ups (hS T) T.mT T.k j
  have hGauge : averaged T (V.gauge w) j = Y.gauge wj :=
    SFCov.Mpow_gauge _ _ _ V w j hj
  have hjS : j ≤ S.k := hj.trans_eq hk.symm
  have hRed (i : Fin 4) (x : Level[T, j]) :
      Y i x = averaged S U j i (red j x) :=
    critical_regular_sequence_averages_pullback S T hL hk hm U j hj i x
  have hStep (x : Level[T, j]) (i : Fin 4) : red j (x + unit _ i) = red j x + unit _ i :=
    critical_regular_sequence_reduction_unit S T hL hk hm j x i
  rw [hGauge]
  constructor
  · have hPos (i : Fin 4) (x : Level[T, j]) (hx : x ∈ P) (hx' : x + unit _ i ∈ P) :
        (Y.gauge wj) i x ∈ G.carrier := by
      have hStart := (hP x hx).1
      have hEnd := (hP _ hx').1
      rw [hStep, levelPoint_step S hjS] at hEnd
      have hRow : IsLayerBond S (j, levelPoint S j (red j x), i) :=
        ⟨hjS, hStart.1.2, Or.inl hStart.1.1, hStart.2, hEnd.2⟩
      have hRead := criticalRegular_layer_read S U i (red j x) hRow
      have he : averaged S U j i (red j x) = layerData S U ⟨_, hRow⟩ :=
        hRead.symm.trans (dite_eq_left hRow)
      rw [Config.gauge, hRed, he]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hw _) (hGroup _)) (G.carrier.inv_mem (hw _))
    intro b hb hb'
    obtain ⟨x, i, e⟩ := b
    cases e
    · change ((Y.gauge wj) i (x - unit _ i))⁻¹ ∈ G.carrier
      exact G.carrier.inv_mem (hPos i _ hb' (by rwa [sub_add_cancel]))
    · exact hPos i x hb hb'
  · intro i k x hx
    have hPlaq : plaq Y i k x = plaq (averaged S U j) i k (red j x) := by
      simp only [plaq_eq, hRed, hStep]
    rw [plaq_gauge, hPlaq]
    change hs (Ad (wj x) (plaq (averaged S U j) i k (red j x) : Mat) - 1) ≤ ε
    have hwj : wj x ∈ G.carrier := hw _
    rw [Ad_sub_one, GaugeGroup.hs_Ad hwj]
    let E := {y : Level[S, j] | levelPoint S j y ∈ S.Γ j ∩ Z}
    refine critical_regular_layer_plaquettes_on S U j hε hData (P := E) hjS (fun _ h => h) i k _ ?_
    refine ⟨hP _ hx.1, ?_, ?_, ?_⟩
    · rw [← hStep]; exact hP _ hx.2.1
    · rw [← hStep]; exact hP _ hx.2.2.1
    · rw [← hStep, ← hStep]; exact hP _ hx.2.2.2
theorem critical_regular_periodic_prescribed_region [NeZero N] (G : GaugeGroup N)
    (S T : SeqDom) (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (j : ℕ) (hj : j ≤ T.k)
    (w : Site (SequenceAverages.N0 T) → Matˣ) (hw : ∀ x, w x ∈ G.carrier)
    {ε : ℝ} (hε : 0 ≤ ε) (hData : RegularData S (layerData S U) ε)
    (hGroup : ∀ c, layerData S U c ∈ G.carrier)
    (P : Set (Level[T, j])) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    (∀ x ∈ P, levelPoint S j (red j x) ∈ S.Γ j) →
    LocalGaugeField G P (averaged T (V.gauge w) j) ∧
      BlockHolonomies.PlaqBoundHS (averaged T (V.gauge w) j) P ε := by
  intro red V hP
  exact critical_regular_periodic_prescribed_region_on G S T hL hk hm U j hj w hw hε
    ((regularDataOn_univ_iff S _ ε).2 hData) hGroup P (fun x hx => ⟨hP x hx, Set.mem_univ _⟩)

end

end CoreLean.RetainedVariational
