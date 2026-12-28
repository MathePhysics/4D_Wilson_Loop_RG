module

public import CoreLean.LAVIk

@[expose] public section

/-! # The data of the pairs in the layers exist

BALABAN_CORE.tex, `prop:localised-action`(vi): "Then a function `𝐕(Y; (𝐔, 𝐉), A)` [...] is defined by
`eq:potential-pair` [...] with the critical pair of `Y` in the layers and its transports (Definition `def:layer-pair`,
for the new sequence)". The definition needs a chart of `lem:layer-pair` at the restrictions of `U` and `𝐔` to `Y^♯`;
`lem:layer-pair`(i) gives one as soon as `U` is a gauge field, `A'` has its values in `𝔤^c`, and the plaquettes and the
form are bounded by radii `α₀`, `α₁` with `L^M(α₀ + α₁) ⩽ c_dl`. By (a) and (b) these hold with `α₀ = α₁ = c`
(`layer_hyps_vi`, `t, n' ⩽ c`), so every pair with (a)–(c) and `2L^Mc ⩽ c_dl` has a datum `LayerChoice`
(`layerChoice_nonempty`), and `VlayerDef` is `eq:potential-pair` formed with it (`VlayerDef_eq`).

The background: "The restriction of `(U_{n+1}, J(U_{n+1}))` to `Y^∼`, with the forms `A' = 0`, `K = 0`, `ψ = 0`, and
`p = J(U_{n+1})`, satisfies (a)–(c)". A gauge field `U` with the bounds `RetainedBaseFieldBounds` of the radius `t` on
`Y^{♯∼}` (`eq:plaquette-regular` in the layer form) satisfies (a) with `t`; (b) holds for `A' = 0` with every `n'`; and
(c) holds with `K = ψ = 0`, `p = J(U)` and `γ'₀ = L³t` (`baseBounds_argument_regular`, `localSize_of_p`: at an interior
bond whose first site lies one layer above the second the unit of the first site is `L` times that of the layer of the
bond; FINDINGS F608). So the background has a datum as soon as `t + n' + L³t ⩽ c` (`layerChoice_bg`).
* `layerChoice_nonempty`, `layerChoice_bg`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open RetainedSmallField SequenceOperators in
/-- **Every pair with (a)–(c) has a datum** (see the module documentation). -/
theorem layerChoice_nonempty (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
      (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (t n' γ₀ : ℝ) (ht : 0 < t) (hn' : 0 < n') (hγ₀ : 0 < γ₀)
      (hsum : t + n' + γ₀ ≤ c)
      (U : Config N (SequenceAverages.N0 S)) (A' J : Form1 N (SequenceAverages.N0 S))
      (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
      (p : Form1 N (SequenceAverages.N0 S))
      (hU : ∀ μ x, U μ x ∈ G.carrier)
      (ha : RetainedBaseFieldBounds (S := S) hG
        (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)) U t)
      (hA'l : ∀ μ x, A' μ x ∈ G.lieC)
      (hb : WalkFamilies.FormBoundOn S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U A' n')
      (hKl : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψl : ∀ x, ψ x ∈ G.lieC) (hpl : ∀ μ x, p μ x ∈ G.lieC)
      (skew : ∀ μ ν x, K ν μ x = -K μ ν x)
      (hJ : ∀ μ x, IsInteriorBond S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x →
        J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x)
      (hcs : LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W) U Q.βd γ₀ K ψ p)
      (hq1 : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b.val.1 b.val.2) * U b.val.1 b.val.2)
      (hq2 : ∀ b, q.2 b = J b.val.1 b.val.2),
      ∃ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q, d.t = t ∧ d.U = U ∧ d.A' = A' ∧ d.J = J ∧ d.K = K ∧
        d.ψ = ψ ∧ d.p = p := by
  obtain ⟨cdl, _Cdl, hcdl, _hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y W hWn hYL c hc q t n' γ₀ ht hn' hγ₀ hsum U A' J K ψ p hU ha
    hA'l hb hKl hψl hpl skew hJ hcs hq1 hq2
  have hYcube : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hc0 : 0 < c := by linarith only [hsum, ht, hn', hγ₀]
  obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi (Yt := RetainedSmallField.tilde S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)
    S n Q hn hmc hRS (fun x (hx : x ∈ centreYc S n mw hmw' hC Y ∩ latSupport S W) => ⟨Or.inl hx.1, hx.2⟩) hU ha hA'l hb
  have htc : t ≤ c := by linarith only [hsum, hn', hγ₀]
  have hnc : n' ≤ c := by linarith only [hsum, ht, hγ₀]
  have hV : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn
        hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
        Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
        (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (pairConfig S q) =
      supportMove (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1)
        (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells
          (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)
          Q.P.m₁ Q.m₁_le (retained_base_cells
            (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹'
          (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U) (fun b => A' b.val.1 b.val.2) := by
    funext b
    have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩ :=
      dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _)
    show pairConfig S q b.val.1 b.val.2 = _
    rw [e1, hq1]
    rfl
  have hch := (hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) c c hc0 hc0 hc _ _ _
    h1 h2 hV (fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right htc (sq_nonneg _)))
    (fun i hi b hb' => (h4 i hi b hb').trans hnc)).1.1
  obtain ⟨d⟩ := hch
  exact ⟨⟨t, n', γ₀, ht, hn', hγ₀, hsum, U, A', J, K, ψ, p, hU, ha, hA'l, hb, hKl, hψl, hpl, skew, hJ, hcs, hq1, hq2,
    d⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open RetainedSmallField SequenceOperators in
/-- **The background has a datum** (see the module documentation). -/
theorem layerChoice_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (hR2 : 2 ≤ S.R * S.L ^ S.mM)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
      (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.carrier) (t n' : ℝ) (ht : 0 < t) (hn' : 0 < n')
      (hsum : t + n' + (S.L : ℝ) ^ 3 * t ≤ c)
      (hB : RetainedBaseFieldBounds (S := S) hG
        (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)) U t)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (hq1 : ∀ b, q.1 b = U b.val.1 b.val.2)
      (hq2 : ∀ b, q.2 b = current (aC S) hG U b.val.1 b.val.2),
      ∃ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q, d.t = t ∧ d.U = U ∧ d.A' = 0 ∧
        d.J = current (aC S) hG U ∧ d.K = 0 ∧ d.ψ = 0 ∧ d.p = current (aC S) hG U := by
  obtain ⟨cdl, hcdl, hLC⟩ := layerChoice_nonempty G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn hR2 Y W hWn hYL c hc U hU t n' ht hn' hsum hB q hq1 hq2
  have hL3 : 0 < (S.L : ℝ) ^ 3 := by have := S.Lpos; positivity
  have hUc : ∀ μ x, U μ x ∈ G.complexified := fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hU μ x)
  -- (c): the current at the interior bonds, in the unit of the first site
  have hcur := (WalkFamilies.baseBounds_argument_regular hG S hR2 ht.le hB).2
  have hcs := localSize_of_p (X := tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W) U Q.βd
    (mul_pos hL3 ht).le (current (aC S) hG U) (fun x _ μ hI => hcur μ x hI)
  refine hLC S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hWn hYL c hc q t n' ((S.L : ℝ) ^ 3 * t) ht hn'
    (mul_pos hL3 ht) hsum U 0 (current (aC S) hG U) 0 0 (current (aC S) hG U) hU hB (fun _ _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
    (WalkFamilies.FormBoundOn.of_norm fun x _ => ?_) (fun _ _ _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) (fun _ => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG)
    (fun μ x => current_mem _ hG hUc μ x) (fun _ _ _ => by simp) (fun μ x _ => ?_) hcs
    (fun b => ?_) hq2
  · -- (b) for `A' = 0`
    have e : (fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U (0 : Form1 N (SequenceAverages.N0 S)) q x) = 0 := by
      funext q
      simp [Transports.gradU, Dfw, Ad]
    rw [e]
    have e2 : (fun μ => (0 : Form1 N (SequenceAverages.N0 S)) μ x) = 0 := rfl
    rw [e2]
    simp only [norm_zero, mul_zero, add_zero]
    exact hn'.le
  · -- the second entry is `D^*_U0 + D_U0 + J(U)`
    rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero]
    simp
  · -- the configuration is `e^{0}U = U`
    rw [hq1]
    simp [expU_zero]

open RetainedSmallField in
/-- **A chart of two equal configurations** has the field `0` and the critical configuration `U₀` (`chart_field_self`,
`chart_critical_self`). -/
theorem chart_facts_of_eq {G : GaugeGroup N} {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V) (h : V = U) :
    d.field = 0 ∧ d.critical = supportedConfigValue (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) d.U₀ := by
  subst h
  exact ⟨chart_field_self d, chart_critical_self d⟩

open RetainedSmallField SequenceOperators in
/-- **The chart of a datum at the background** (`lem:layer-pair`(iii); see the module documentation): at a datum whose
gauge field is a regular, critical gauge field `U` in the axial gauge and whose form `A'` vanishes, the chart has the
field `0`, its critical configuration and its real part are `U` on the bonds of `Y^{∼−2}`, and its transports are `id`
at the sites of `Y^{∼−2}`. -/
theorem layerChoice_bg_chart (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
      (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q)
      (U : Config N (SequenceAverages.N0 S)) (hdU : d.U = U) (hdA : d.A' = 0)
      (hreg : RegularOn S hG W U Q.P.aV0) (hcrit : RetainedVariational.CriticalField S hG U)
      (hax : IsAxialGauge S U),
      chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart = 0 ∧
      (∀ μ x, x ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ∩ (centreYc S n mw hmw' hC Y ∩ latSupport S W)) → x + unit _ μ ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ∩ (centreYc S n mw hmw' hC Y ∩ latSupport S W)) →
        chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart μ x = U μ x ∧
        chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart μ x = U μ x) ∧
      ∀ x ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ∩ (centreYc S n mw hmw' hC Y ∩ latSupport S W)), chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart x = 1 := by
  obtain ⟨cdl, _Cdl, hcdl, _hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y W hWn hYL c hc q d U hdU hdA hreg hcrit hax
  have hYcube : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hc0 : 0 < c := by linarith only [d.hsum, d.ht, d.hn', d.hγ₀]
  obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi (Yt := RetainedSmallField.tilde S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)
    S n Q hn hmc hRS (fun x (hx : x ∈ centreYc S n mw hmw' hC Y ∩ latSupport S W) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
  have htc : d.t ≤ c := by linarith only [d.hsum, d.hn', d.hγ₀]
  have hnc : d.n' ≤ c := by linarith only [d.hsum, d.ht, d.hγ₀]
  have hV : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (pairConfig S q) =
      supportMove (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) d.U) (fun b => d.A' b.val.1 b.val.2) := by
    funext b
    have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩ :=
      dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _)
    show pairConfig S q b.val.1 b.val.2 = _
    rw [e1, d.hq1]
    rfl
  obtain ⟨-, -, hiii, -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) c c hc0 hc0 hc _ _ _
    h1 h2 hV (fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right htc (sq_nonneg _)))
    (fun i hi b hb' => (h4 i hi b hb').trans hnc)
  obtain ⟨hcr, htr⟩ := hiii U W hWn (fun _ hx => ef_mem_latSupport.1 hx.2) hreg hcrit hax (by rw [hdU]; rfl) (fun b => by rw [hdA]; rfl) d.chart
  have hVU : restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (pairConfig S q) = restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) d.U := by
    rw [hV, hdA]
    exact supportMove_zero _
  obtain ⟨hF0, hc0'⟩ := chart_facts_of_eq d.chart hVU
  have hW : ∀ x, x ∈ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ∩ (centreYc S n mw hmw' hC Y ∩ latSupport S W)) →
      x ∈ SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (centreYc S n mw hmw' hC Y) ∩ (centreYc S n mw hmw' hC Y ∩ latSupport S W)) := fun x hx => by
    rw [GridMaps.gridSide_eq_piSide]
    exact hx
  refine ⟨hF0, fun μ x hx hx' => ?_, fun x hx => htr x (hW x hx)⟩
  have e := hcr μ x ⟨hW x hx, hW _ hx'⟩
  refine ⟨e, ?_⟩
  show supportedConfigValue (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) d.chart.U₀ μ x = U μ x
  exact (congrFun (congrFun hc0' μ) x).symm.trans e

end RetainedUnit
end CoreLean
