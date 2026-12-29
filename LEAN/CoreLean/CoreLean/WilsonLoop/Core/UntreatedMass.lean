module

public import CoreLean.WilsonLoop.Core.StepPairBound
public import CoreLean.WilsonLoop.Core.UntreatedChainConfigs
public import CoreLean.WilsonLoop.Core.UntreatedPointwise

/-!
# The mass of a component in which the operation fails

The Lean form of steps (2)–(5) of the proof of `lem:untreated-factor` (Core, `BALABAN_CORE.tex`) for a chain of steps and operations from the order `h` to the order `n`.

* `exists_exponent_le`: the actions of the configurations of `X` split into the number `a_Z` of the old region and the action outside it.
* `StepFrame.UntreatedChain.weightedMass_le`: `𝔗_n(X; 1 - P_X)` is at most a multiple of `e^{-T} 𝔗_h(Z)`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The action of the configurations of `X` outside the old region** (Core, the proof of `lem:untreated-factor`, step (2)): let the configurations `𝒦` of `X` be configurations `𝒦'` of the old region `Z`, with the plaquettes
`Q' ⊆ Q`, the couplings `w' = w` on `Q'`, and `w ≥ w₀ ≥ 0` on `Q`. Then there is a number `x ≥ 0` with `e^{-a_X} ≤ e^{-a_Z} e^{-x}` which is at least every lower bound of `w₀ A(χ_{Q ∖ Q'}, ·)` on `𝒦`. -/
theorem exists_exponent_le {m : ℕ} [NeZero m] {𝒦 𝒦' : Set (GField G m)} (h𝒦 : 𝒦 ⊆ 𝒦') {w w' : Site m → ℝ} {Q Q' : Finset (Site m × Fin 4 × Fin 4)} (hQ : Q' ⊆ Q) (hQ0 : ∀ p ∈ Q, p.2.1 < p.2.2) (hw : ∀ p ∈ Q', w' p.1 = w p.1) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hww : ∀ p ∈ Q, w₀ ≤ w p.1) :
    ∃ x : ℝ, 0 ≤ x ∧ EReal.exp (-(ENNReal.toEReal (infRegionAction 𝒦 w Q))) ≤ EReal.exp (-(ENNReal.toEReal (infRegionAction 𝒦' w' Q'))) * ENNReal.ofReal (Real.exp (-x)) ∧
      ∀ T : ℝ, 𝒦.Nonempty → (∀ U ∈ 𝒦, T ≤ w₀ * regionAction (fun _ ↦ 1) (Q \ Q') U.toConfig) → T ≤ x := by
  by_cases hne : 𝒦.Nonempty
  · have h1 := sum_infRegionAction_add_le (K := 𝒦) (w := w) (Q := Q) ({()} : Finset Unit) (fun _ ↦ 𝒦') (fun _ ↦ w') (fun _ ↦ Q') (fun _ _ ↦ h𝒦) (fun _ _ ↦ hQ) (by simp) (fun _ _ p hp ↦ hw p hp)
      fun p hp ↦ hw₀.trans (hww p hp)
    rw [sum_singleton, singleton_biUnion] at h1
    obtain ⟨I, hI⟩ : ∃ I, I = infRegionAction 𝒦 (fun _ ↦ w₀) (Q \ Q') := ⟨_, rfl⟩
    have h0 : ∀ U ∈ 𝒦, regionAction (fun _ ↦ w₀) (Q \ Q') U.toConfig ≤ regionAction w (Q \ Q') U.toConfig := fun U _ ↦ by
      have h : ∀ p ∈ Q \ Q', p.2.1 < p.2.2 := fun p hp ↦ hQ0 p (mem_sdiff.1 hp).1
      rw [regionAction_eq_sum _ h, regionAction_eq_sum _ h]
      exact sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hww p (mem_sdiff.1 hp).1) (by positivity)
    have hIle : I ≤ infRegionAction 𝒦 w (Q \ Q') := by
      rw [hI]
      exact le_iInf₂ fun U hU ↦ (infRegionAction_le hU).trans (ENNReal.ofReal_le_ofReal (h0 U hU))
    have hItop : I ≠ ⊤ := by
      obtain ⟨U, hU⟩ := hne
      rw [hI]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (infRegionAction_le hU)
    refine ⟨I.toReal, ENNReal.toReal_nonneg, ?_, fun T _ hT ↦ ?_⟩
    · have h2 : infRegionAction 𝒦' w' Q' + I ≤ infRegionAction 𝒦 w Q := (add_le_add le_rfl hIle).trans h1
      refine (EReal.exp_monotone (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h2))).trans ?_
      rw [exp_neg_toEReal_add]
      refine mul_le_mul' le_rfl (le_of_eq ?_)
      rw [← EReal.exp_coe, EReal.coe_neg]
      refine congrArg (fun z : EReal ↦ EReal.exp (-z)) ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal hItop, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    · refine (ENNReal.ofReal_le_iff_le_toReal hItop).1 ?_
      rw [hI]
      refine le_iInf₂ fun U hU ↦ ENNReal.ofReal_le_ofReal ((hT U hU).trans_eq ?_)
      have h : ∀ p ∈ Q \ Q', p.2.1 < p.2.2 := fun p hp ↦ hQ0 p (mem_sdiff.1 hp).1
      rw [regionAction_eq_sum _ h, regionAction_eq_sum _ h, mul_sum]
      exact sum_congr rfl fun p _ ↦ by rw [one_mul]
  · refine ⟨0, le_rfl, ?_, fun T h ↦ absurd h hne⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hne]
    have h : infRegionAction (∅ : Set (GField G m)) w Q = ⊤ := by simp [infRegionAction]
    rw [h]
    simp

variable [CompactSpace G.carrier] {C : CubeSystem}

/-- **The mass of a component in which the operation fails** (Core, the proof of `lem:untreated-factor`, steps (2)–(5)): let `X` be a small and old component of the term `t`, formed from the term `t₀` of the order `h` by steps and
by operations which do not treat it, and `Z = Z_h ∩ X`. Let `T` be a lower bound of `(2g_n²)⁻¹ A(χ_{X ∖ Z}, U) + 𝐆_j/g_j²` where a factor of the operation fails first, and of `γ(ϑ_j/g_j)²/(8N)`. Then `𝔗_n(X; 1 - P_X)` is at most a
multiple of `e^{-T} 𝔗_h(Z)`, with the numbers `κ_m` of the Gaussian integrals and the normalisations of the gauge fixings. -/
theorem StepFrame.UntreatedChain.weightedMass_le {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {n : ℕ} {P : ROperationParams} {t₀ : FormedTerm C G (P.oldOrder n)} {t : FormedTerm C G n}
    {b : t.1.Field → t₀.1.Field} (hc : Φ.UntreatedChain hL K S t₀ t b) (X : t.1.label.largeComponents) (hX : t.1.label.IsSmallOld P.toOperationParams X.1) (hSX : S = (C.pi n t.1.label.ord_le).unionSites X.1)
    {κ : ℕ → ℝ≥0∞} (hκ : ∀ m, P.oldOrder n ≤ m → m < n → ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) ^ (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ κ m)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 = t.1.label.Z (P.oldOrder n) ∩ (C.pi n t.1.label.ord_le).unionSites X.1) {Q₀ : ROperationParams} (hstar : Q₀.aStar = P.aStar)
    {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {B₃ : ℝ} (H : hX.StagesMinimal hL (Φ.c.stageNumbers Φ.s.g) B₃) {R : SignedPerm (Fin 4)} {s T : ℝ} (hbox : t.1.label.IsBoxMeasurable P X.1 (Φ.c.stageNumbers Φ.s.g) R s)
    (hε : ∀ m, P.oldOrder n + m < n → 0 < (Φ.c.historyTests.ε (P.oldOrder n + m)).toReal) (hg : ∀ m, P.oldOrder n + m < n → 0 < Φ.s.g (P.oldOrder n + m))
    (hϑ : ∀ m, P.oldOrder n + m < n → T ≤ WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM / (8 * N) * ((Φ.c.historyTests.ϑ (P.oldOrder n + m)).toReal / Φ.s.g (P.oldOrder n + m)) ^ 2)
    (hw : ∀ x ∈ (C.pi n t.1.label.ord_le).unionSites X.1, 1 / (2 * Φ.s.g n ^ 2) ≤ invCouplingSq Φ.s.g t.1.action.cutoff n x)
    (hT : ∀ x ψ, t.1.bareDensity Φ.c Φ.Sp t.2 X x ψ ≠ 0 → ∀ V' Gj, t.1.label.StageOrbit P X.1 (t.1.data (t.2.replace X x ψ)) P.depth V' → hX.FailsFirst hL (Φ.c.stageNumbers Φ.s.g) R s V' Gj →
      ∀ U ∈ t.1.label.componentConfigs X.1 Φ.c heM₁ (2 * P.aStar) V',
        T ≤ 1 / (2 * Φ.s.g n ^ 2) * regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n t.1.label.ord_le).unionSites X.1) \ plaquettesIn (t.1.label.Z (P.oldOrder n) ∩ (C.pi n t.1.label.ord_le).unionSites X.1)) U.toConfig + Gj) :
    weightedMass Φ.c Φ.Sp t.2 P heM₁ (2 * P.aStar) Φ.s.g X (fun x ψ ↦ ENNReal.ofReal (1 - t.1.operationAverageFactor P hL (Φ.c.stageNumbers Φ.s.g) X.1 R s (t.2.replace X x ψ))) ≤
      (∏ m ∈ Ico (P.oldOrder n) n, κ m) * (ENNReal.ofReal ((∏ m : Fin P.depth, (gaugeNormalisation G (Φ.s.g (P.oldOrder n + m)) (Φ.c.historyTests.ε (P.oldOrder n + m)).toReal ^
          ((C.L ^ 4 - 1) * #(t.1.label.stepGaugePoints X.1 (hX.isActive.oldOrder_add_lt m.2))))⁻¹) *
        (3 + ∑ m : Fin P.depth, (2 + t.1.label.stageGaugeFixingBound P.toOperationParams X.1 (Φ.c.stageNumbers Φ.s.g) (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)))) * ENNReal.ofReal (Real.exp (-T)) *
          t₀.1.componentMass Φ.c Φ.Sp t₀.2 Q₀ heM₁ (2 * Q₀.aStar) Φ.s.g Y₀) := by
  classical
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = (∏ m : Fin P.depth, (gaugeNormalisation G (Φ.s.g (P.oldOrder n + m)) (Φ.c.historyTests.ε (P.oldOrder n + m)).toReal ^
          ((C.L ^ 4 - 1) * #(t.1.label.stepGaugePoints X.1 (hX.isActive.oldOrder_add_lt m.2))))⁻¹) *
        (3 + ∑ m : Fin P.depth, (2 + t.1.label.stageGaugeFixingBound P.toOperationParams X.1 (Φ.c.stageNumbers Φ.s.g) (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2))) := ⟨_, rfl⟩
  have hXZ : (C.pi n t.1.label.ord_le).unionSites X.1 = t.1.label.Z n ∩ (C.pi n t.1.label.ord_le).unionSites X.1 :=
    (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents X.2)).symm
  have hext : t.1.label.ExtendsIn t.1.label ((C.pi n t.1.label.ord_le).unionSites X.1) := ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
  obtain ⟨hconf, hcoup⟩ := hc.componentConfigs_subset hX hSX le_rfl le_rfl hext (heM₁ := heM₁) (a := 2 * P.aStar) X hXZ Y₀ hY₀
  -- the weight at the fields where the density does not vanish
  obtain ⟨q, hq⟩ : ∃ q : t.1.Field → ℝ≥0∞, q = fun y ↦ if t.1.bareDensity Φ.c Φ.Sp t.2 X y ((t.2.split y).2 X) = 0 then 0 else
      ENNReal.ofReal (1 - t.1.operationAverageFactor P hL (Φ.c.stageNumbers Φ.s.g) X.1 R s y) *
        EReal.exp (-(ENNReal.toEReal (t.1.label.componentFactorExponent X.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t.1.action.cutoff n) (t.1.data y)))) := ⟨_, rfl⟩
  have hrep : ∀ x ψ, t.2.replace X (t.2.replace X x ψ) ((t.2.split (t.2.replace X x ψ)).2 X) = t.2.replace X x ψ := fun x ψ ↦ t.2.replace_self X _
  have hψ : ∀ x ψ, (t.2.split (t.2.replace X x ψ)).2 X = ψ := fun x ψ ↦ by
    rw [split_replace]
    exact Function.update_self ..
  have hbare : ∀ x ψ, t.1.bareDensity Φ.c Φ.Sp t.2 X (t.2.replace X x ψ) ((t.2.split (t.2.replace X x ψ)).2 X) = t.1.bareDensity Φ.c Φ.Sp t.2 X x ψ := fun x ψ ↦ by
    unfold bareDensity
    rw [hrep, hψ]
  have h1 : weightedMass Φ.c Φ.Sp t.2 P heM₁ (2 * P.aStar) Φ.s.g X (fun x ψ ↦ ENNReal.ofReal (1 - t.1.operationAverageFactor P hL (Φ.c.stageNumbers Φ.s.g) X.1 R s (t.2.replace X x ψ))) ≤
      leastMass t.2 P X fun x ψ ↦ q (t.2.replace X x ψ) * t.1.bareDensity Φ.c Φ.Sp t.2 X x ψ := by
    refine leastMass_mono _ P X fun x ψ ↦ ?_
    rw [massDensity_eq, hq]
    dsimp only
    rw [hbare]
    split_ifs with h0
    · rw [h0, mul_zero, mul_zero, mul_zero]
    · rw [mul_assoc]
  refine h1.trans ((hc.leastMass_le hX hSX le_rfl le_rfl hext hκ X hXZ Y₀ hY₀ (Q₀ := Q₀) (.inr hX.oldOrder_lt) q).trans (mul_le_mul' le_rfl ?_))
  -- the pointwise bound
  have hpt : ∀ y, q y * t.1.label.chainWeight X.1 Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) (P.oldOrder n) n (t.1.data y) (t.1.fluct y) ≤
      ENNReal.ofReal Cz * ENNReal.ofReal (Real.exp (-T)) *
        EReal.exp (-(ENNReal.toEReal (t₀.1.label.componentFactorExponent Y₀.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t₀.1.action.cutoff (P.oldOrder n)) (t₀.1.data (b y))))) := fun y ↦ by
    rw [hq]
    dsimp only
    split_ifs with h0
    · rw [zero_mul]
      exact zero_le
    have hQQ : plaquettesIn ((C.pi _ t₀.1.label.ord_le).unionSites Y₀.1) ⊆ plaquettesIn ((C.pi n t.1.label.ord_le).unionSites X.1) := plaquettesIn_mono (hY₀ ▸ inter_subset_right)
    obtain ⟨x, hx0, hx, hxT⟩ := exists_exponent_le (hconf y) (w := invCouplingSq Φ.s.g t.1.action.cutoff n) (w' := invCouplingSq Φ.s.g t₀.1.action.cutoff (P.oldOrder n)) hQQ (fun p hp ↦ (mem_plaquettesIn.1 hp).1)
      (fun p hp ↦ (hcoup Φ.s.g p.1 ((mem_plaquettesIn.1 hp).2 (by simp [plaqCorners]))).symm) (w₀ := 1 / (2 * Φ.s.g n ^ 2)) (by positivity) fun p hp ↦ hw p.1 ((mem_plaquettesIn.1 hp).2 (by simp [plaqCorners]))
    by_cases hne : (t.1.label.componentConfigs X.1 Φ.c heM₁ (2 * P.aStar) (t.1.data y)).Nonempty
    · have hfail : ∀ V' Gj, t.1.label.StageOrbit P X.1 (t.1.data y) P.depth V' → hX.FailsFirst hL (Φ.c.stageNumbers Φ.s.g) R s V' Gj → T ≤ x + Gj := fun V' Gj hV' hf ↦ by
        have h2 := hxT (T - Gj) hne fun U hU ↦ by
          obtain ⟨U', hU', hA⟩ := hV'.exists_componentConfigs hX hU
          have h3 := hT y _ h0 V' Gj (by rw [t.2.replace_self]; exact hV') hf U' hU'
          rw [hA, ← hY₀] at h3
          linarith only [h3]
        linarith only [h2]
      have h4 := hX.one_sub_operationAverageProduct_mul_chainWeight_le H (R := R) (s := s) hx0 (WalkFamilies.gammaGap_pos K.hG K.R₀ K.𝔫.rM).le hε hg hϑ (t.1.data y) (t.1.fluct y) hfail
      rw [t.1.operationAverageFactor_eq P hL _ hX hbox, hCz]
      calc _ ≤ ENNReal.ofReal (1 - hX.operationAverageProduct hL (Φ.c.stageNumbers Φ.s.g) R s (t.1.data y) (t.1.outerVariables y)) *
            (EReal.exp (-(ENNReal.toEReal (t₀.1.label.componentFactorExponent Y₀.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t₀.1.action.cutoff (P.oldOrder n)) (t₀.1.data (b y))))) * ENNReal.ofReal (Real.exp (-x))) *
              t.1.label.chainWeight X.1 Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) (P.oldOrder n) n (t.1.data y) (t.1.fluct y) := mul_le_mul' (mul_le_mul' le_rfl hx) le_rfl
        _ = (ENNReal.ofReal (1 - hX.operationAverageProduct hL (Φ.c.stageNumbers Φ.s.g) R s (t.1.data y) (t.1.outerVariables y)) * ENNReal.ofReal (Real.exp (-x)) *
              t.1.label.chainWeight X.1 Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) (P.oldOrder n) n (t.1.data y) (t.1.fluct y)) *
            EReal.exp (-(ENNReal.toEReal (t₀.1.label.componentFactorExponent Y₀.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t₀.1.action.cutoff (P.oldOrder n)) (t₀.1.data (b y))))) := by ring
        _ ≤ _ := mul_le_mul' h4 le_rfl
    · -- there is no configuration, and the factor is zero
      have h5 : t.1.label.componentFactorExponent X.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t.1.action.cutoff n) (t.1.data y) = ⊤ := by
        unfold componentFactorExponent
        rw [Set.not_nonempty_iff_eq_empty.1 hne]
        simp [infRegionAction]
      rw [h5]
      simp
  rw [← hCz]
  refine le_trans (leastMass_mono _ Q₀ Y₀ fun x ψ ↦ ?_) (weightedMass_const_mul_le (c := Φ.c) (Sp := Φ.Sp) (f := t₀.2) Q₀ heM₁ (2 * Q₀.aStar) Φ.s.g Y₀ (Real.toNNReal Cz * Real.toNNReal (Real.exp (-T))) (fun _ _ ↦ 1) |>.trans_eq ?_)
  · rw [massDensity_eq, mul_one, ← mul_assoc, hstar]
    refine mul_le_mul' (iSup₂_le fun y hy ↦ ?_) le_rfl
    rw [← hy]
    exact hpt y
  · rw [weightedMass_one]
    rfl

end CoreLean.WilsonLoop

end
