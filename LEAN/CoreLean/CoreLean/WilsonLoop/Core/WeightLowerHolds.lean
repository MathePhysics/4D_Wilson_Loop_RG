module

public import CoreLean.WilsonLoop.Core.ComponentWeightLower
public import CoreLean.WilsonLoop.Core.StepRemainderSum

/-!
# The constants of the weights of the components

The lower bound of the weight of a component (`CoreTerm.mul_sum_norm_sq_le_compWeightForm`) holds
under the conditions on the numbers under which the terms of the weights sum up to the remainder
(`CoreTerm.WeightSumHolds`), if the number of the walks which are cut and the regularity of the
background are small with respect to `γ₀`.  Both statements are given with the same constants.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.stayCost`: the bound of the moves of the walks which stay.
* `CoreLean.WilsonLoop.CoreTerm.WeightLowerHolds`: the lower bound for the constants.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.exists_weightHolds`: common constants for both statements.

## References

* Core, `lem:component-weight`(i), (iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

/-- **The bound of the moves of the walks which stay** (`MinimiserConstants.exists_isStayMove_isUncut`), for the
constant `C₀`, the regularity `α`, and the bound `c` of the currents. -/
def stayCost (C₀ α c : ℝ) : ℝ := 2 / (c / (C₀ * α)) + 4 * (C₀ * α)

theorem stayCost_nonneg {C₀ α c : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 ≤ α) (hc : 0 ≤ c) : 0 ≤ stayCost C₀ α c := by
  unfold stayCost; positivity

theorem stayCost_mono {C₀ C₀' α c : ℝ} (hC₀ : 0 ≤ C₀) (h : C₀ ≤ C₀') (hα : 0 ≤ α) (hc : 0 ≤ c) :
    stayCost C₀ α c ≤ stayCost C₀' α c := by
  have h1 := mul_le_mul_of_nonneg_right h hα
  unfold stayCost
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hc)
    (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- The bound of the moves is linear in the regularity. -/
theorem stayCost_eq (C₀ α c : ℝ) : stayCost C₀ α c = (2 * C₀ / c + 4 * C₀) * α := by
  unfold stayCost
  rw [div_div_eq_mul_div]; ring

theorem stayCost_le_of_le {C₀ α α' c : ℝ} (hC₀ : 0 ≤ C₀) (h : α ≤ α') (hc : 0 ≤ c) : stayCost C₀ α c ≤ stayCost C₀ α' c := by
  rw [stayCost_eq, stayCost_eq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The lower bound of the weights of the components of a step** for the constants `c5'`, `B2'`, `m₁`, `c₀`, `C₀` (Core,
`lem:component-weight`(i)): at a background which is regular with a small constant `α` on the support of the step and
in the axial gauge, at which the form of the unit lattice is at least `γ₀`. -/
structure WeightLowerHolds {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) (eMc : ℕ)
    (c5' B2' : ℝ) (m₁ : ℕ) (c₀ C₀ : ℝ) : Prop where
  lower : ∀ {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {O : OldTestsConstants} {hk : n < C.k}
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
      (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ → Λ ⊆ Cubes.shrink 1 (Ω : Finset _) → ∀ {m : ℕ}, 2 * (m + 2) ≤ C.R (n + 1) →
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
    ∀ {σ : CoordSetting G (r0 (SequenceAverages.hS D.toSeqDom) rM) (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n},
      A₀.Bg Sb Φ σ → A₀.Bg (bStarO D.toSeqDom n) Φ σ → ∀ {γ₀ : ℝ}, 0 ≤ γ₀ →
      (∀ μ ∈ realOn (refStep T Ω R Λ).P.hG (ulpS D.toSeqDom mw hmw hC (bStarO D.toSeqDom n)),
        γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB (refStep T Ω R Λ).P.hG ΩD Φ σ (bStarO D.toSeqDom n) μ) μ) →
    ∀ {q : ℕ}, q + 2 ≤ C.M * C.R (n + 1) * C.L → q + 1 ≤ m * (C.M * C.L) → ∀ {ε : ℝ},
      stayCost C₀ α (min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (C.L : ℝ) ^ 4)) (γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N))))) ≤ ε →
      N * ((Real.exp (-(F.δI / 8 * (q - 2 * diamC (walkSeq D.toSeqDom n mw hmw hC) F.RW))) + ε) *
        (countND F.RW * F.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) *
        (8 * (walkSeq D.toSeqDom n mw hmw hC).toContSeq.c1 (1 / 2) (F.δI / 8))) ≤ 1 / 2 * γ₀ →
    ∀ (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)
      (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx),
      1 / 2 * γ₀ * outerMass T Ω R Λ X A ≤ compWeightForm A₀ hγr hSb m X (newFieldAt T φ v w) φ v A

/-- **The constants of the lower bound exist** (Core, `lem:component-weight`(i)). -/
theorem exists_weightLowerHolds {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      WeightLowerHolds hr hG K eMc c5' B2' m₁ c₀ C₀ := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H₁⟩ := MinimiserConstants.exists_isStayMove_isUncut (N := N) hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := H₁ K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, HL⟩ := HK eMc heMc
  refine ⟨c₀, C₀, hc₀, hC₀, ⟨?_⟩⟩
  intro C n t c f O hk T Ω R Λ hmT2 heM hmT rM F hj mw hmw hC γ CD ΩD _ A₀ h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 α hα hαc n1 n2 n3 n4 hCc hγr hSb hT φ v w hw B hB hHyp
    Fb hF hΛ hΛ1 m hm hreg hax D P hg Sb F₀ Φ σ h h' γ₀ hγ₀ hco q hq hqm ε hε hsm A X
  have hs := T.minimiserSetting
  have hYW : ∀ ι X, (A₀.outerω Sb ι).X ⊆ outerRegion T Ω R Λ m X → D.walkSupport hg (A₀.outerω Sb ι).X ⊆ (stepLabel T Ω R Λ).outerRegion n := fun ι X hX =>
    (refStep T Ω R Λ).walkSupport_subset_outerRegion (by omega) hX hg
  have hPt : P.𝔱 = TransportRule.mean C.toScales P.hr P.hG := hHyp.usesMeanTransports
  have hY : ∀ ι X, (A₀.outerω Sb ι).X ⊆ outerRegion T Ω R Λ m X → let W := D.walkSupport hg (A₀.outerω Sb ι).X
      W ⊆ D.Ω n ∧ SupportField.restrict W Fb ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr Fb l x = 1 :=
    fun ι X hX => ⟨(hYW ι X hX).trans (((stepLabel T Ω R Λ).outerRegion_subset n).trans ((stepLabel T Ω R Λ).Λ_subset_Ω n)),
      SupportField.restrict_mem_regularFields_of_subset (hYW ι X hX) hreg, fun x _ l hl => by rw [hPt]; exact hax x l hl⟩
  obtain ⟨h1, h2⟩ := HL hs.L_eq D P (congrArg CubeTestParams.r hs.cubeTest_eq) (congrArg CubeTestParams.eMc hs.cubeTest_eq) hPt
    (congrArg CubeTestParams.M₁ hs.cubeTest_eq) (congrArg CubeTestParams.a₀v hs.cubeTest_eq) (congrArg CubeTestParams.a₁v hs.cubeTest_eq) hs.eM₁_le (n := n) hk
    ((stepLabel T Ω R Λ).Ω_of_lt (n + 2) (by omega)) heM hmT (ΩD := ΩD) A₀ h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg (F := Fb) hα hαc n1 n2 n3 n4 _ rfl hCc Sb
    (outerRegion (hmw := hmw) (hC := hC) T Ω R Λ m) hY
  have hcm : 0 ≤ min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (C.L : ℝ) ^ 4)) (γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N)))) :=
    (mul_pos hC₀ hα).le.trans hCc.le
  have hB0 : 0 ≤ F.outerC (walkSeq D.toSeqDom n mw hmw hC) CD := majorant_nonneg (A₀.outer_family hγr hSb).choose_spec
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1' := (c1_pos (walkSeq D.toSeqDom n mw hmw hC) (α := 1 / 2) (δ := F.δI / 8) (by norm_num) (by linarith only [F.δI_pos])).le
  refine mul_sum_norm_sq_le_compWeightForm A₀ hγr hSb hT hw hB hHyp hF hΛ hΛ1 hm (fun ι X hX => (h2 _ ι X rfl hX).1) h h'
    G.carrier_le_complexified (stayCost_nonneg hC₀.le hα.le hcm) h1 hγ₀ hco hq hqm (le_trans ?_ hsm) A X
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right hε _)
    (mul_nonneg hND hB0)) (mul_nonneg (by norm_num) hc1')) (Nat.cast_nonneg N)

/-- The conditions on the numbers are weaker for larger `c5'` and smaller `B2'`, `m₁`, `C₀`. -/
theorem weight_conditions_mono {L : ℕ} (hL : 0 < L) (RW : ℕ) {mw m m' : ℕ} {a a' b b' C₀ C₀' α u v : ℝ} (ha : a' ≤ a) (hb₀ : 0 ≤ b) (hb : b ≤ b')
    (hm : m ≤ m') (hC : C₀ ≤ C₀') (hα : 0 < α) (h1 : 6 * L * (21 * L) * L ^ m' ≤ L ^ mw)
    (h2 : ((2 * RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m') * ((L : ℝ) ^ 3 * α) ≤ a')
    (h3 : 2 * (L : ℝ) ^ 2 * b' * ((2 * RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m') * ((L : ℝ) ^ 3 * α) ≤ u) (h4 : C₀' * α < v) :
    6 * L * (21 * L) * L ^ m ≤ L ^ mw ∧ ((2 * RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m) * ((L : ℝ) ^ 3 * α) ≤ a ∧
      2 * (L : ℝ) ^ 2 * b * ((2 * RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m) * ((L : ℝ) ^ 3 * α) ≤ u ∧ C₀ * α < v := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (2 * RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m ≤ (2 * RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m' :=
    add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hm) zero_le_two) _
  have hα' : 0 ≤ (L : ℝ) ^ 3 * α := by positivity
  refine ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hm)).trans h1, ((mul_le_mul_of_nonneg_right hp hα').trans h2).trans ha,
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hp (by positivity) ?_) hα').trans h3,
    (mul_le_mul_of_nonneg_right hC hα.le).trans_lt h4⟩
  exact mul_nonneg (by positivity) (hb₀.trans hb)

/-- The statement holds for smaller `c5'`, `c₀` and larger `B2'`, `m₁`, `C₀`. -/
theorem WeightSumHolds.mono {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    {a a' b b' : ℝ} {m m' : ℕ} {c₀ c₀' C₀ C₀' : ℝ} (H : WeightSumHolds hr hG K eMc a b m c₀ C₀) (ha : a' ≤ a) (hb₀ : 0 ≤ b) (hb : b ≤ b') (hm : m ≤ m')
    (hc : c₀' ≤ c₀) (hC : C₀ ≤ C₀') : WeightSumHolds hr hG K eMc a' b' m' c₀' C₀' := by
  refine ⟨?_⟩
  intro C n t c f O hk T Ω R Λ h1 h2 h3 rM F hj mw hmw hC' γ CD ΩD _ A₀ h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 α hα hαc n1 n2 n3 n4 hCc
  obtain ⟨g1, g2, g3, g4⟩ := weight_conditions_mono (L := C.L) C.L_pos F.RW ha hb₀ hb hm hC hα h126 n1 n2 hCc
  exact H.sum h1 h2 h3 A₀ g1 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hα (hαc.trans hc) g2 g3 n3 n4 g4

/-- The statement holds for smaller `c5'`, `c₀` and larger `B2'`, `m₁`, `C₀`. -/
theorem WeightLowerHolds.mono {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    {a a' b b' : ℝ} {m m' : ℕ} {c₀ c₀' C₀ C₀' : ℝ} (H : WeightLowerHolds hr hG K eMc a b m c₀ C₀) (ha : a' ≤ a) (hb₀ : 0 ≤ b) (hb : b ≤ b') (hm : m ≤ m')
    (hc : c₀' ≤ c₀) (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C₀') : WeightLowerHolds hr hG K eMc a' b' m' c₀' C₀' := by
  refine ⟨?_⟩
  intro C n t c f O hk T Ω R Λ h1 h2 h3 rM F hj mw hmw hC' γ CD ΩD _ A₀ h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 α hα hαc n1 n2 n3 n4 hCc
  obtain ⟨g1, g2, g3, g4⟩ := weight_conditions_mono (L := C.L) C.L_pos F.RW ha hb₀ hb hm hC hα h126 n1 n2 hCc
  intro hγr hSb hT φ v w hw B hB hHyp Fb hF hΛ hΛ1 m hm hreg hax D P hg Sb F₀ Φ σ h h' γ₀ hγ₀ hco q hq hqm ε hε hsm
  exact H.lower h1 h2 h3 A₀ g1 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hα (hαc.trans hc) g2 g3 n3 n4 g4 hγr hSb hT hw hB hHyp hF hΛ hΛ1 hm hreg hax h h' hγ₀ hco hq hqm
    ((stayCost_mono hC₀ hC hα.le (by positivity)).trans hε) hsm

/-- **Common constants for the sums and for the lower bound of the weights** (Core, `lem:component-weight`(i), (iv)). -/
theorem exists_weightHolds {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      WeightSumHolds hr hG K eMc c5' B2' m₁ c₀ C₀ ∧ WeightLowerHolds hr hG K eMc c5' B2' m₁ c₀ C₀ := by
  obtain ⟨a, b, m, ha, hb, H⟩ := exists_weightSumHolds hr hG L hL28 hLo
  obtain ⟨a', b', m', ha', hb', H'⟩ := exists_weightLowerHolds hr hG L hL28 hLo
  refine ⟨min a a', max b b', max m m', lt_min ha ha', hb.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨e, H⟩ := H K hK
  obtain ⟨e', H'⟩ := H' K hK
  refine ⟨max e e', fun eMc he => ?_⟩
  obtain ⟨c, C, hc, hC, H⟩ := H eMc ((le_max_left _ _).trans he)
  obtain ⟨c', C', hc', hC', H'⟩ := H' eMc ((le_max_right _ _).trans he)
  exact ⟨min c c', max C C', lt_min hc hc', hC.trans_le (le_max_left _ _),
    H.mono (min_le_left _ _) hb (le_max_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _),
    H'.mono (min_le_right _ _) hb' (le_max_right _ _) (le_max_right _ _) (min_le_right _ _) hC'.le (le_max_right _ _)⟩

end CoreTerm

end WilsonLoop

end CoreLean

end

end
