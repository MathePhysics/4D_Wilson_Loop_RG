module

public import CoreLean.WilsonLoop.Core.WeightRemainderLink
public import CoreLean.WilsonLoop.Core.RemainderBackground

@[expose] public section

/-!
# The remainder of the Gaussian weight of a step as a sum of local terms

Core, `eq:weight-remainder`, `lem:component-weight`(iv), at the background of a step: at the outer variable the remainder of the Gaussian weight is
the sum of the terms `ℜ(X)` over the domains `X` of the grid of the next scale, if the background is regular and in the axial gauge.

* `SupportField.restrict_mem_regularFields_of_subset`: a field regular on `W` is regular on the subsets of `W`.
* `CoreTerm.exists_weightRemainder_eq_sum`: the remainder at the outer variable is `Σ_X ℜ(X)`, and the change of the weights from the outer variable to the
  outer field is `Σ_X 𝐖(X)` (Core, `lem:change-terms`(iv)).
-/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace DomainSeq

/-- A field which is regular on `W` is regular on every subset of `W`. -/
theorem SupportField.restrict_mem_regularFields_of_subset {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    {Y W : Finset (Site S.size)} (hYW : Y ⊆ W) {hG : G.LieInput} {α : ℝ} {F : GField G S.size} (h : SupportField.restrict W F ∈ regularFields D W hG α) :
    SupportField.restrict Y F ∈ regularFields D Y hG α := by
  refine ⟨fun j hj p hp => ?_, fun j hj b hb hbj => ?_⟩
  · have h1 := h.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter_right hYW) hp)
    have h2 : p ∈ plaquettesIn Y := plaquettesIn_mono Finset.inter_subset_left hp
    rw [SupportField.plaqDev_extend_congr 1 F _ (plaquettesIn_mono hYW h2), SupportField.extend_restrict] at h1
    rwa [SupportField.plaqDev_extend_congr 1 F _ h2, SupportField.extend_restrict]
  · have h1 := h.2 j hj b (innerBondsIn_mono hYW hb) hbj
    rw [SupportField.current_extend_congr _ hG 1 F _ (innerBondsIn_mono hYW hb), SupportField.extend_restrict] at h1
    rwa [SupportField.current_extend_congr _ hG 1 F _ hb, SupportField.extend_restrict]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages RetainedGauge RetainedSmallField PartitionUnity WalkBridge SequenceAverages

/-- **The remainder of the Gaussian weight of a step is the sum of the local terms `ℜ(X)`** (Core, `lem:component-weight`(iv)): at a background which is regular
with a small constant `α` on the support of the step and in the axial gauge, the remainder at the outer variable is the sum over the domains
of the grid `Hg` of the terms collected from the walks which leave the components and from the walks which stay. -/
theorem exists_weightRemainder_eq_sum {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {O : OldTestsConstants} {hk : n < C.k}
      {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
      {Λ : Finset (C.r (n + 1) hk).Idx} (_ : 2 ≤ C.mT) (_ : eMc + 5 ≤ C.eM)
      (_ : 10 * (refStep T Ω R Λ).seqDom.L ^ (refStep T Ω R Λ).seqDom.mM < (refStep T Ω R Λ).seqDom.L ^ (refStep T Ω R Λ).seqDom.mT)
      {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
      {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
      (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD), 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ mw →
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γ → 0 < F.β → F.β < 1 →
    ∀ {α : ℝ}, 0 < α → α ≤ c₀ →
      ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * α) ≤ c5' →
      2 * (C.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * α) ≤ F.cGam' / 2 →
      64 * (C.L : ℝ) ^ 6 * α ≤ γ → α ≤ 1 / (48 * Real.sqrt N) →
      C₀ * α < min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (C.L : ℝ) ^ 4)) (γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N)))) →
    ∀ (hγr : 0 ≤ F.γr) (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n)
      (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
      {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}, w ∈ (T.componentFibre hT f φ).regularSet Ω v → ∀ {B : BoundaryChangeConstants},
      B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂ → (fibreStepAt R Λ hT φ v w).Hyp B O → ∀ {Fb : GField G C.size},
      (∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites → Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x) →
      (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ → ∀ {m : ℕ}, 2 * (m + 2) ≤ C.R (n + 1) →
      SupportField.restrict ((stepLabel T Ω R Λ).outerRegion n) Fb ∈
        regularFields (stepLabel T Ω R Λ).toDomainSeq ((stepLabel T Ω R Λ).outerRegion n) (refStep T Ω R Λ).P.hG α →
      (stepLabel T Ω R Λ).toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales T.minimiserSetting.boundaryParams.hr T.minimiserSetting.boundaryParams.hG)
        T.minimiserSetting.boundaryParams.hr Fb →
    let D := (stepLabel T Ω R Λ).toDomainSeq
    let P := T.minimiserSetting.boundaryParams.toBoundaryNumbers
    let hg := C.eM_add_le hk
    let Sb := (refStep T Ω R Λ).innerSet Λ
    let F₀ : Config N (SequenceAverages.N0 D.toSeqDom) := Fb.toConfig.cast D.size_eq_N0
    let Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N := ⟨F₀, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG F₀⟩
    ∀ {𝒜 : A₀.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {u : A₀.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {c₁ C₂ : ℝ},
      (∀ ι X, (A₀.outerω Sb ι).X ⊆ outerRegion T Ω R Λ m X → IsMovedMinimiser D P (D.walkSupport hg (A₀.outerω Sb ι).X) n hk Fb c₁ C₂ (𝒜 ι) (u ι)) →
    ∀ (Hg : CubeGrid (SequenceAverages.N0 D.toSeqDom)), A₀.cubes.side ∣ Hg.side →
    let Z : A₀.outerI Sb → Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ := fun ι =>
      cutAd (D.walkSupport hg (A₀.outerω Sb ι).X) (1 : Site C.size → G.carrier) (D.pairForm 0)
    let U : A₀.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun ι =>
      AverageHolo.moveC (D.walkField P hk hg Fb (A₀.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z ι))
    ∀ {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n},
      IsFormLink (refStep T Ω R Λ).P.hG (refStep_size_eq T Ω R Λ) ΩD (fibreStepAt R Λ hT φ v w).unitForms Φ.U Φ.J σ →
      A₀.Bg Sb Φ σ → A₀.Bg (bStarO D.toSeqDom n) Φ σ →
    (∀ A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
      ((weightRemainder (unitComp T Ω R Λ) ((fibreStepAt R Λ hT φ v w).totalOuterForm Λ) (compQuad A₀ hγr hSb m (newFieldAt T φ v w) φ v)
          (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A) : ℝ) : ℂ) =
        ∑ X ∈ Cubes.domains Hg.num, A₀.remainderTerm Hg (fun Y => A₀.cutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ (outerData A₀ A) +
          A₀.uncutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ
            (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
            (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x)
            (outerData A₀ A)) X ∧
      ∀ A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
        ((weightChange (unitComp T Ω R Λ) (compQuad A₀ hγr hSb m (newFieldAt T φ v w) φ v)
            (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A)
            (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A') : ℝ) : ℂ) =
          ∑ X ∈ Cubes.domains Hg.num, A₀.remainderTerm Hg (fun Y => A₀.changePot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y
              (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
              (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x)
              (outerData A₀ A) (outerData A₀ A' - outerData A₀ A)) X) ∧
    ∀ (Y : Finset A₀.cubes.Idx) (A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG),
      (∀ c, WalkFamilies.cm c ∈ cubeSet A₀.cubes Y → outerData A₀ A c = 0) → (∀ c, WalkFamilies.cm c ∈ cubeSet A₀.cubes Y → outerData A₀ A' c = 0) →
        A₀.cutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ (outerData A₀ A) + A₀.uncutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
            (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x) (outerData A₀ A) = 0 ∧
        A₀.changePot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
            (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x) (outerData A₀ A) (outerData A₀ A' - outerData A₀ A) = 0 := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H₁⟩ := MinimiserConstants.exists_sum_remainderTerm (N := N) hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := H₁ K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, HL⟩ := HK eMc heMc
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  intro C n t c f O hk T Ω R Λ hmT2 heM hmT rM F hj mw hmw hC γ CD ΩD _ A₀ h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 α hα hαc n1 n2 n3 n4 hCc hγr hSb hT φ v w hw B hB hS
    Fb hF hΛ m hm hreg hax D P hg Sb F₀ Φ 𝒜 u c₁ C₂ hAu Hg hHg Z U σ hL h h'
  have hs := T.minimiserSetting
  have hYW : ∀ ι X, (A₀.outerω Sb ι).X ⊆ outerRegion T Ω R Λ m X → D.walkSupport hg (A₀.outerω Sb ι).X ⊆ (stepLabel T Ω R Λ).outerRegion n := fun ι X hX =>
    (refStep T Ω R Λ).walkSupport_subset_outerRegion (by omega) hX hg
  have hPt : P.𝔱 = TransportRule.mean C.toScales P.hr P.hG := hS.usesMeanTransports
  have hY : ∀ ι X, (A₀.outerω Sb ι).X ⊆ outerRegion T Ω R Λ m X → let W := D.walkSupport hg (A₀.outerω Sb ι).X
      W ⊆ D.Ω n ∧ SupportField.restrict W Fb ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr Fb l x = 1 :=
    fun ι X hX => ⟨(hYW ι X hX).trans (((stepLabel T Ω R Λ).outerRegion_subset n).trans ((stepLabel T Ω R Λ).Λ_subset_Ω n)),
      SupportField.restrict_mem_regularFields_of_subset (hYW ι X hX) hreg, fun x _ l hl => by rw [hPt]; exact hax x l hl⟩
  obtain ⟨h1, h2, h2', h2r, h2v⟩ := HL hs.L_eq hmT2 D P (congrArg CubeTestParams.r hs.cubeTest_eq) (congrArg CubeTestParams.eMc hs.cubeTest_eq) hPt
    (congrArg CubeTestParams.M₁ hs.cubeTest_eq) (congrArg CubeTestParams.a₀v hs.cubeTest_eq) (congrArg CubeTestParams.a₁v hs.cubeTest_eq) hs.eM₁_le (n := n) hk
    ((stepLabel T Ω R Λ).Ω_of_lt (n + 2) (by omega)) heM hmT (ΩD := ΩD) A₀ h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg (F := Fb) hα hαc n1 n2 n3 n4 hCc hγr hSb
    (comp := outerComp (hmw := hmw) (hC := hC) T Ω R Λ) (Yc := outerRegion (hmw := hmw) (hC := hC) T Ω R Λ m) hY (𝒜 := 𝒜) (w := u) (c₁ := c₁) (C₂ := C₂)
    hAu Hg hHg
  have herm : ∀ (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) b,
      (outerData A₀ A b)ᴴ = outerData A₀ A b := fun A b =>
    (GaugeGroup.mem_lie_iff.1 (((mem_realOn _).1 (A₀.dataOf_mem (refStep_size_eq T Ω R Λ) A)).2 b)).2
  have hre : ∀ {x : ℝ} {Tm : Finset Hg.Idx → ℂ}, (∀ X, starRingEnd ℂ (Tm X) = Tm X) → x = (∑ X ∈ Cubes.domains Hg.num, Tm X).re →
      (x : ℂ) = ∑ X ∈ Cubes.domains Hg.num, Tm X := fun {x Tm} h3 h4 =>
    (congrArg _ h4).trans (Complex.conj_eq_iff_re.1 ((map_sum _ _ _).trans (Finset.sum_congr rfl fun X _ => h3 X)))
  refine ⟨fun A => ?_, fun Y A A' h3 h4 => ⟨(h2v h Y (outerData A₀ A) 0).1 h3, (h2v h Y (outerData A₀ A) (outerData A₀ A' - outerData A₀ A)).2 fun c hc => by rw [Pi.sub_apply, h3 c hc, h4 c hc, sub_zero]⟩⟩
  refine ⟨hre (fun X => (h2r h (herm A) (herm A) X).1) ?_, fun A' => hre (fun X => (h2r h (herm A) (fun b => ?_) X).2) ?_⟩
  rotate_left
  · rw [Pi.sub_apply, Matrix.conjTranspose_sub, herm, herm]
  · have h3 := sum_compWeightForm A₀ hγr hSb hT hw hB hS hF hΛ hm h1 A
    have h4 := sum_compWeightForm A₀ hγr hSb hT hw hB hS hF hΛ hm h1 A'
    have h5 := congrArg Complex.re (h2' h (outerData A₀ A) (outerData A₀ A' - outerData A₀ A))
    rw [add_sub_cancel] at h5
    refine Eq.trans ?_ h5.symm
    unfold weightChange
    rw [blockForm_apply, blockForm_apply]
    simp only [compQuad_domRestrict]
    rw [h3, h4]
    have e : ∀ x y : ℂ, 2⁻¹ * (x.re - y.re) = (1 / 2 * (x - y)).re := fun x y => by
      have h6 : (1 / 2 * (x - y)) = ((2⁻¹ : ℝ) : ℂ) * (x - y) := by push_cast; ring
      rw [h6, Complex.re_ofReal_mul, Complex.sub_re]
    exact e _ _
  have hdisj := C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites (Ω : Finset _)) ((C.r (n + 1) hk).unionSites Λ)
  have hB0 : ∀ b : (refStep T Ω R Λ).unitBonds, b.1 ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ →
      extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A b = 0 := fun b hb =>
    extendFluct_apply_of_notMem _ _ (Finset.disjoint_left.1 hdisj hb)
  have hTT := (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds_subset_stepUnitBonds Λ
  have h3 := A₀.isInnerMean_dataOf (refStep_size_eq T Ω R Λ) hL hTT (refStep T Ω R Λ).bondsOf_unitBonds h h' hB0
  have h4 := A₀.restrBonds_outerSet_dataOf (refStep_size_eq T Ω R Λ) hTT (refStep T Ω R Λ).bondsOf_unitBonds hB0
  rw [A₀.dataOf_extendFluct] at h3 h4
  have h5 := h2 h h' (φ := outerData A₀ A) (fun b => (GaugeGroup.mem_lie_iff.1 (((mem_realOn _).1 (A₀.dataOf_mem (refStep_size_eq T Ω R Λ) A)).2 b)).1) h4 h3
  refine (weightRemainder_eq_re A₀ hγr hSb hT hw hB hS hF hΛ hm h1 hL h h' A).trans (congrArg Complex.re ?_)
  exact h5.symm

/-- **The terms of the Gaussian weight of a step sum up to its remainder and to its change** for the constants `c5'`, `B2'`, `m₁`, `c₀`, `C₀` (Core, `lem:component-weight`(iv)): at a background which is regular
with a small constant `α` on the support of the step and in the axial gauge. -/
structure WeightSumHolds {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) (eMc : ℕ)
    (c5' B2' : ℝ) (m₁ : ℕ) (c₀ C₀ : ℝ) : Prop where
  sum : ∀ {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {O : OldTestsConstants} {hk : n < C.k}
      {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
      {Λ : Finset (C.r (n + 1) hk).Idx} (_ : 2 ≤ C.mT) (_ : eMc + 5 ≤ C.eM)
      (_ : 10 * (refStep T Ω R Λ).seqDom.L ^ (refStep T Ω R Λ).seqDom.mM < (refStep T Ω R Λ).seqDom.L ^ (refStep T Ω R Λ).seqDom.mT)
      {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
      {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
      (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD), 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ mw →
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γ → 0 < F.β → F.β < 1 →
    ∀ {α : ℝ}, 0 < α → α ≤ c₀ →
      ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * α) ≤ c5' →
      2 * (C.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * α) ≤ F.cGam' / 2 →
      64 * (C.L : ℝ) ^ 6 * α ≤ γ → α ≤ 1 / (48 * Real.sqrt N) →
      C₀ * α < min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (C.L : ℝ) ^ 4)) (γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N)))) →
    ∀ (hγr : 0 ≤ F.γr) (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n)
      (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
      {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}, w ∈ (T.componentFibre hT f φ).regularSet Ω v → ∀ {B : BoundaryChangeConstants},
      B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂ → (fibreStepAt R Λ hT φ v w).Hyp B O → ∀ {Fb : GField G C.size},
      (∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites → Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x) →
      (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ → ∀ {m : ℕ}, 2 * (m + 2) ≤ C.R (n + 1) →
      SupportField.restrict ((stepLabel T Ω R Λ).outerRegion n) Fb ∈
        regularFields (stepLabel T Ω R Λ).toDomainSeq ((stepLabel T Ω R Λ).outerRegion n) (refStep T Ω R Λ).P.hG α →
      (stepLabel T Ω R Λ).toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales T.minimiserSetting.boundaryParams.hr T.minimiserSetting.boundaryParams.hG)
        T.minimiserSetting.boundaryParams.hr Fb →
    let D := (stepLabel T Ω R Λ).toDomainSeq
    let P := T.minimiserSetting.boundaryParams.toBoundaryNumbers
    let hg := C.eM_add_le hk
    let Sb := (refStep T Ω R Λ).innerSet Λ
    let F₀ : Config N (SequenceAverages.N0 D.toSeqDom) := Fb.toConfig.cast D.size_eq_N0
    let Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N := ⟨F₀, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG F₀⟩
    ∀ {𝒜 : A₀.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {u : A₀.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {c₁ C₂ : ℝ},
      (∀ ι X, (A₀.outerω Sb ι).X ⊆ outerRegion T Ω R Λ m X → IsMovedMinimiser D P (D.walkSupport hg (A₀.outerω Sb ι).X) n hk Fb c₁ C₂ (𝒜 ι) (u ι)) →
    ∀ (Hg : CubeGrid (SequenceAverages.N0 D.toSeqDom)), A₀.cubes.side ∣ Hg.side →
    let Z : A₀.outerI Sb → Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ := fun ι =>
      cutAd (D.walkSupport hg (A₀.outerω Sb ι).X) (1 : Site C.size → G.carrier) (D.pairForm 0)
    let U : A₀.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun ι =>
      AverageHolo.moveC (D.walkField P hk hg Fb (A₀.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z ι))
    ∀ {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n},
      IsFormLink (refStep T Ω R Λ).P.hG (refStep_size_eq T Ω R Λ) ΩD (fibreStepAt R Λ hT φ v w).unitForms Φ.U Φ.J σ →
      A₀.Bg Sb Φ σ → A₀.Bg (bStarO D.toSeqDom n) Φ σ →
    (∀ A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
      ((weightRemainder (unitComp T Ω R Λ) ((fibreStepAt R Λ hT φ v w).totalOuterForm Λ) (compQuad A₀ hγr hSb m (newFieldAt T φ v w) φ v)
          (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A) : ℝ) : ℂ) =
        ∑ X ∈ Cubes.domains Hg.num, A₀.remainderTerm Hg (fun Y => A₀.cutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ (outerData A₀ A) +
          A₀.uncutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ
            (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
            (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x)
            (outerData A₀ A)) X ∧
      ∀ A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
        ((weightChange (unitComp T Ω R Λ) (compQuad A₀ hγr hSb m (newFieldAt T φ v w) φ v)
            (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A)
            (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A') : ℝ) : ℂ) =
          ∑ X ∈ Cubes.domains Hg.num, A₀.remainderTerm Hg (fun Y => A₀.changePot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y
              (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
              (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x)
              (outerData A₀ A) (outerData A₀ A' - outerData A₀ A)) X) ∧
    ∀ (Y : Finset A₀.cubes.Idx) (A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG),
      (∀ c, WalkFamilies.cm c ∈ cubeSet A₀.cubes Y → outerData A₀ A c = 0) → (∀ c, WalkFamilies.cm c ∈ cubeSet A₀.cubes Y → outerData A₀ A' c = 0) →
        A₀.cutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ (outerData A₀ A) + A₀.uncutPot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y Φ (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
            (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x) (outerData A₀ A) = 0 ∧
        A₀.changePot Sb (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) Y (fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) (refStep T Ω R Λ).P.hG (U ι)⟩)
            (fun ι x => (D.cStepTransport n hk (AverageHolo.moveC (Fb.cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * u ι (Z ι) x) (outerData A₀ A) (outerData A₀ A' - outerData A₀ A) = 0

/-- The constants of the sums of the weights exist (`exists_weightRemainder_eq_sum`). -/
theorem exists_weightSumHolds {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      WeightSumHolds hr hG K eMc c5' B2' m₁ c₀ C₀ := by
  obtain ⟨c5', B2', m₁, h1, h2, H⟩ := exists_weightRemainder_eq_sum hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, h1, h2, fun K hK => ?_⟩
  obtain ⟨eMc₀, H⟩ := H K hK
  refine ⟨eMc₀, fun eMc he => ?_⟩
  obtain ⟨c₀, C₀, h3, h4, H⟩ := H eMc he
  exact ⟨c₀, C₀, h3, h4, ⟨@H⟩⟩

end CoreTerm

end WilsonLoop

end CoreLean

end
