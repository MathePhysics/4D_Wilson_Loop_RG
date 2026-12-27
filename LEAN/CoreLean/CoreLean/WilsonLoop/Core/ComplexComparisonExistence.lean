module

public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.ChartTranslation
public import CoreLean.WilsonLoop.Core.ComplexComparison
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The comparison at complex data, on the supports — `prop:comparison`(ii), (iii)

`Core/ComplexComparison.lean` compares the minimiser `U^{ax}` at complex data with a minimal
configuration, under hypotheses on the family of the comparison and on the definedness of `U^{ax}`.
This file derives them from `thm:minimiser` and `prop:comparison` on the supports: for regular data
`V'` near the data of a regular centre, and rows `b` with values in `𝔤^c` and small `‖b‖_∞`, the
minimiser at the complex data `e^{ib}V'` is a move of the minimiser of `V'`, with the bound
`eq:comparison`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_comparisonFamily`: the family of
  moves of `prop:comparison` over the minimiser of the data `V'`, which gives the minimisers at the
  complex data near `V'`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isComplexComparisonMove`:
  **`prop:comparison`(ii), (iii) at complex data**, at the centres and supports of the text.

## References

* Core, `prop:comparison`, `def:chain-pair`(ii), `thm:minimiser`, `thm:background-field`.
-/

@[expose] public section

open Finset Filter

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Lattices WalkFamilies _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The data of a field of `𝔙_W(V)` are its averages on the layers in `W`** (Core,
`def:regular-fields`(ii)), whatever its continuation: the averages at the bonds of the layers in `W`
read the bonds of `W` only. -/
theorem DomainSeq.ContainsLayerBlocks.eqOnLayers_averages_extend {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.ContainsLayerBlocks W) {V : Data G S} {U : SupportField G W}
    (hU : U ∈ fieldsWithData hr D W V) (B : GField G S.size) :
    V.EqOnLayers D W (Data.averages hr (U.extend B)) :=
  Data.EqOnLayers.trans ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.averages_apply_of_le hr _ hj]
    exact (hU j hj b hb h₁ h₂).symm⟩
    (hW.averages_extend_eqOnLayers hr subset_rfl U V.background B)

/-- **The family of the comparison at a minimiser, at complex data** (Core, `prop:comparison`(ii),
(iii)): there are numbers `Q` of `prop:comparison`, depending on the numbers `K` of `thm:minimiser`
only, and `ϱ`, `c₀ > 0`, depending on `K` and the numbers `Kd` of `thm:background-field` only, with
the following property.  Let `D` be a sequence of domains which fits `K`, with `RM ≥ ϱ`, and `W` a
support of it.  Let `Z` be a regular centre with the radius `C_d a₁`, `a₁ ≤ a ≤ c₀`, let its data
and the data `V'` be regular on `W` with the constant `a`, and on the bonds of the layers let
`‖V' (𝖣^r)⁻¹ - 1‖ ≤ t`, with `2t + 9s ≤ a₁`.  Let `U'` be the minimiser of `V'` in the axial gauge,
continued by `1`.  Then `prop:comparison` gives a family of moves `(φ, w)` over `U'`, and for all
rows `b` of `𝔤^c` with `‖b‖_∞ ≤ s` the minimiser `U^{ax}(e^{ib}V')`, formed at `Z`, is
`(e^{ia₀φ(b)}U')^{w(b)}` on `W`, with the bounds of `IsComplexComparisonMove`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_comparisonFamily [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) (Kd : BackgroundFieldNumbers) :
    ∃ (Q : ComparisonConstants) (ϱ c₀ : ℝ), 0 < c₀ ∧ c₀ ≤ Q.ρ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a a₁ t s : ℝ⦄, a ≤ c₀ →
      a₁ ≤ a → 0 ≤ t → 0 ≤ s → 2 * t + 9 * s ≤ a₁ → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.radius = Kd.Cd * a₁ → Z.bound = Kd.B₆ →
      ∀ ⦃V' : Data G S⦄, IsRegularData hr D W.sites V' a →
      (∀ c, ‖((V'.toLayer D c * (Z.data.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ t) →
      ∃ (Ω : Set (Tor (ellT S.L S.mT)))
        (φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
        (w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN),
        IsSupportedComparisonOn D.toSeqDom hG
          (Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))) Ω
          ((Data.averages hr ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG)
            K.a₀v K.a₁v V').extend 1)).toLayer D)
          (((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend
            1).toConfig.cast D.size_eq_N0) Q φ w ∧
        ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
          IsComplexComparisonMove D W.sites
            ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend 1)
            Q.δ₂ (16 * Q.B₆ * summationC1 L (1 / 2) (Q.δ₂ / 2)) Q.Ctm b
            (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (V'.toLayer D) b))
            (Form1.cast D.size_eq_N0.symm (φ b)) fun x ↦ w b (x.cast D.size_eq_N0) := by
  classical
  have hL := K.one_lt_L
  have hR₂ := K.twentyOne_mul_le_R₂
  have hB₃ := K.B₃_pos
  obtain ⟨Qc, hQc⟩ := K.hasRestrictionComparison hG hr
  by_cases hodd : Odd L ∧ 3 ≤ L
  swap
  · -- there are no sequences of such a scale factor
    exact ⟨Qc, 0, Qc.ρ, Qc.ρ_pos, le_rfl, fun S _ _ _ _ _ hD ↦
      absurd ⟨hD.L_eq ▸ S.odd_L, hD.L_eq ▸ S.three_le_L⟩ hodd⟩
  set T := SeqDom.torus L hodd.1 hodd.2 with hT
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_expMul hr hG L
  obtain ⟨cd, hcd, hdefined⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (G := G) hG L
  obtain ⟨c₀, hc₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ : ∃ c₀ > (0 : ℝ), c₀ ≤ cA ∧
      c₀ ≤ Qc.ρ ∧ CA * c₀ ≤ K.a₁v ∧ K.B₃ * CA * c₀ ≤ Qc.a₀ ∧
      (L : ℝ) ^ 2 * K.B₃ * c₀ ≤ regAvgSmallConst G r L ∧
      2 * (L : ℝ) ^ 2 * K.B₃ * c₀ ≤ Qc.εMax ∧ c₀ ≤ r ∧ c₀ ≤ 1 / 32 ∧ K.B₃ * c₀ ≤ cd ∧
      Kd.B₆ * c₀ ≤ cd := by
    have hsmall : ∀ (a : ℝ) {b : ℝ}, 0 < b → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), a * ε ≤ b := by
      intro a b hb
      have h : Tendsto (fun ε : ℝ ↦ a * ε) (nhds 0) (nhds 0) := by
        simpa using (continuous_const_mul a).tendsto 0
      exact (tendsto_nhdsWithin_of_tendsto_nhds h).eventually_le_const hb
    obtain ⟨ε, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((hsmall 1 hcA).and
      ((hsmall 1 Qc.ρ_pos).and ((hsmall CA K.a₁v_pos).and ((hsmall (K.B₃ * CA) Qc.a₀_pos).and
      ((hsmall ((L : ℝ) ^ 2 * K.B₃) (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL))).and
      ((hsmall (2 * (L : ℝ) ^ 2 * K.B₃) Qc.εMax_pos).and ((hsmall 1 hr.pos).and
      ((hsmall 1 (by norm_num : (0 : ℝ) < 1 / 32)).and ((hsmall K.B₃ hcd).and
      (hsmall Kd.B₆ hcd))))))))))).exists
    rw [one_mul] at h₁ h₂ h₇ h₈
    exact ⟨ε, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
  refine ⟨Qc,
    max Qc.ϱ (max (T.toContSeq.r1 (1 / 2) Qc.δ₂) (T.toContSeq.r1 (1 / 2) (Qc.δ₂ / 2))), c₀,
    hc₀, h₂, ?_⟩
  intro S e he R _ D hD hϱ heM₁ W a a₁ t s hac ha₁a ht hs hts Z hZ hZa hrad hbd V' hV' hdev
  obtain rfl : S.L = L := hD.L_eq
  simp only [max_le_iff] at hϱ
  have ha : 0 ≤ a := by linarith
  have hM := hK.minimiserHyp hD W
  have hCA₀ : 0 < CA := by linarith
  have hB₆' := Kd.B₆_nonneg
  have hCAa : CA * a ≤ K.a₁v := (mul_le_mul_of_nonneg_left hac hCA₀.le).trans h₃
  have haa : a ≤ K.a₁v := by nlinarith
  have hBa : K.B₃ * a ≤ K.B₃ * c₀ := mul_le_mul_of_nonneg_left hac hB₃.le
  have hLsq : (0 : ℝ) < (S.L : ℝ) ^ 2 := by have := S.L_pos; positivity
  have hlog := log_two_gt_eighth
  -- the rows of `V'` against the data of the centre
  have hA' : D.dataRows V' Z.data ∈ rowPolydisc G (LBond D.toSeqDom) (2 * t) :=
    DomainSeq.dataRows_mem_rowPolydisc hr (by positivity) (fun c ↦ (hdev c).trans (by linarith))
      fun c ↦ (DomainSeq.norm_dataRows_le ((hdev c).trans (by linarith))).trans
        (by linarith [hdev c])
  have hV'A : retainedBackgroundMovedData (Z.data.toLayer D) (D.dataRows V' Z.data) =
      V'.toLayer D := funext fun c ↦
    DomainSeq.retainedBackgroundMovedData_dataRows ((hdev c).trans_lt (by linarith))
  have hdef : ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData (V'.toLayer D) b) := by
    intro b hb
    have hA := rowPolydisc_subset_rowPolydiscC hA'
    have hΨ := chartTranslation_mem_rowPolydiscC hG hA hb (by linarith) (by linarith)
      (show 9 * s + 2 * t ≤ a₁ by linarith)
    set Ψ := chartTranslation (D.dataRows V' Z.data) b with hΨdef
    have hΨc (c) : ‖Ψ c‖ ≤ a := (norm_le_pi_norm Ψ c).trans (hΨ.2.trans ha₁a)
    have hmv (c) : retainedBackgroundMovedData (V'.toLayer D) b c =
        expU (Complex.I • Ψ c) * Z.data.toLayer D c := by
      rw [hΨdef, expU_chartTranslation (hA.2.trans (by linarith)) (hb.2.trans (by linarith)),
        ← hV'A, mul_assoc]
      rfl
    have hrows : layerRows (retainedBackgroundMovedData (V'.toLayer D) b) (Z.data.toLayer D) = Ψ :=
      funext fun c ↦ layerRows_eq_of_eq_expU_mul ((hΨc c).trans_lt (by linarith)) (hmv c)
    refine hdefined rfl D hD.two_mul_L_le W.sites hM.hasCollar K.a₀v Z.radius Z.bound Z.data Z.field
      hZ.isBase (K.B₃ * a) (by positivity) (hBa.trans h₉) (hZ.restrict_field ▸
        hM.axialMinimiser_mem_regularFields _ ha haa hZa) _ (fun c ↦ ?_) ?_ ?_
    · rw [hmv, mul_inv_cancel_right]
      exact (norm_expU_I_smul_sub_one_le_two_mul ((hΨc c).trans (by linarith))).trans_lt
        (by linarith [hΨc c])
    · rw [hrows, hrad]
      exact rowPolydiscC_mono (le_mul_of_one_le_left (by linarith) Kd.one_le_Cd) hΨ
    · rw [hrows, hbd]
      exact (mul_le_mul_of_nonneg_left (hΨ.2.trans (ha₁a.trans hac)) hB₆').trans h₁₀
  -- the family of the comparison at the minimiser of `V'`
  set U := axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' with hU
  have hUmin := hM.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hV'.mono haa)
  have hset := hK.isComparisonSetting_axialMinimiser hD hD W W (fun _ ↦ subset_rfl) subset_rfl
    (TransportRule.mean S hr hG) (Q := Qc) ha haa (by nlinarith [Qc.a₀_pos]) (by nlinarith)
    (by nlinarith) hV'
  obtain ⟨hmin, -, Ω, φ, w, hφ⟩ := hQc.holdsOnSupportsAt D hD heM₁ W hϱ.1 hset
  have hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr (U.extend 1) :=
    (DomainSeq.isAxialGauge_congr W.Ω_one_subset fun _ hb ↦ SupportField.extend_congr _ _ _ hb).1
      (hM.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) (hV'.mono haa))
  exact ⟨Ω, φ, w, hφ, fun b hb ↦ hφ.isComplexComparisonMove hmin hax hQc.a₀_le hϱ.2.1 hϱ.2.2 hM
    (ε₁ := CA * a) (by positivity) hCAa (by nlinarith) (by linarith)
    (hM.containsLayerBlocks.eqOnLayers_averages_extend hUmin.1.2 1)
    (fun B hB ↦ hA rfl D hD.two_mul_L_le W (one_le_two.trans K.two_le_eM₁) (by omega) ha
      (hac.trans h₁) hV' B fun j _ b _ _ _ ↦ (hB j b).trans (by linarith))
    hZ.isRegularData hZ.restrict_field hdef hb⟩

/-- **Comparison of two minimisers at complex data, on the supports** (Core,
`prop:comparison`(ii), (iii)): there are numbers `δ > 0`, `C ≥ 0`, `C' ≥ 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only (`δ`, `C`
and `C'` on `K` only), with the following property.  Let `D` be a sequence of domains which fits
`K`, with `RM ≥ ϱ`, and `W` a support of it.  Let `Z` be a regular centre with the radius `C_d a₁`,
`a₁ ≤ a ≤ c₀`, let its data and the data `V'` be regular on `W` with the constant `a`, and on the
bonds of the layers let `‖V' (𝖣^r)⁻¹ - 1‖ ≤ t`, with `2t + 9s ≤ a₁`.  Then for all rows `b` of `𝔤^c`
with `‖b‖_∞ ≤ s` the minimiser `U^{ax}(e^{ib}V')`, formed at `Z`, is `(e^{ia₀H}U')^w` on `W`, `U'`
the minimiser of `V'` in the axial gauge, continued by `1`, with the bounds of
`IsComplexComparisonMove`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isComplexComparisonMove [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) (Kd : BackgroundFieldNumbers) :
    ∃ δ C C' ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a a₁ t s : ℝ⦄, a ≤ c₀ →
      a₁ ≤ a → 0 ≤ t → 0 ≤ s → 2 * t + 9 * s ≤ a₁ → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.radius = Kd.Cd * a₁ → Z.bound = Kd.B₆ →
      ∀ ⦃V' : Data G S⦄, IsRegularData hr D W.sites V' a →
      (∀ c, ‖((V'.toLayer D c * (Z.data.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ t) →
      ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
        ∃ H w, IsComplexComparisonMove D W.sites
          ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend 1)
          δ C C' b (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
            (retainedBackgroundMovedData (V'.toLayer D) b)) H w := by
  obtain ⟨Q, ϱ, c₀, hc₀, -, h⟩ := hK.exists_comparisonFamily Kd
  have hB₆ := Q.B₆_nonneg
  have hc := summationC1_nonneg L (1 / 2) (Q.δ₂ / 2)
  refine ⟨Q.δ₂, 16 * Q.B₆ * summationC1 L (1 / 2) (Q.δ₂ / 2), Q.Ctm, ϱ, c₀, Q.δ₂_pos,
    by positivity, Q.Ctm_pos.le, hc₀, ?_⟩
  intro S e he R _ D hD hϱ heM₁ W a a₁ t s hac ha₁a ht hs hts Z hZ hZa hrad hbd V' hV' hdev b hb
  obtain ⟨-, φ, w, -, hφ⟩ := h hD hϱ W hac ha₁a ht hs hts hZ hZa hrad hbd hV' hdev
  exact ⟨_, _, hφ b hb⟩

end CoreLean.WilsonLoop
