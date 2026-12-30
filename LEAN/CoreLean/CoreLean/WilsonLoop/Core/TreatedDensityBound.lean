module

public import CoreLean.WilsonLoop.Core.LumpedRelicBound
public import CoreLean.WilsonLoop.Core.OldRegionMass
public import CoreLean.WilsonLoop.Core.OperationBareDensity
public import CoreLean.WilsonLoop.Core.SecondClassDensity

/-!
# The density of a treated component at a field

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (4): the density of a component `X` of the second class, with the number of its relic region, against the density of its old region in the lineage.

* `StepFrame.UntreatedChain.bareDensity_treated_le`: the bound at a field, with the bounds of the lumped term, of the action of the old region, and of the gauge fixings as numbers.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {j : ℕ} {P : ROperationParams} {t₀ : FormedTerm C G (P.oldOrder (j + 1))} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **The density of a component of the second class at a field** (Core, the proof of `lem:second-class-factor`, step (4)). Let the relic term of `X` at the real arguments be at most `E - 𝔞` with the numbers of the old relic regions, `𝔞` the action of the old region of `X` at the minimal
configuration of its fields, let the display of `lem:old-region-factor` hold with the error `η`, and let the weights of the gauge fixings be at most `κ`. Then the density of `X` with the number of its relic region is at most `∏ κ exp(E + η + B₀ 𝒩)` times the Gaussian weight of the outer
variables of `X` times the density of the old region at the field in the lineage. -/
theorem bareDensity_treated_le (hc : Φ.UntreatedChain hL K S t₀ t b) {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp)
    {D : (d.formed a).2.ROperationData P} {R : Finset (C.pi (j + 1) (d.formed a).1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : (d.formed a).1.label.RChoice} {w : (d.formed a).2.RWeights P ρ} {F : (d.formed a).2.RSpace P hL ρ → ℂ} {hF : Measurable F}
    {𝒜 : TermAction N C (ROperationData.RPending (d.formed a).2 P ρ)} {Q : Set ((d.formed a).2.RSpace P hL ρ)} {hQ : MeasurableSet Q} {s : ℝ} (hw : D.IsOperationWeights hL R (Φ.c.stageNumbers Φ.s.g) s w)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hρ1 : ρ.first = ∅) (hf : (d.formed a).2.StateLocal) {Du : DensityCouplings N C} (hu : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).IsDensityTerm Φ.c Du Φ.Sp)
    (X : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).label.largeComponents) (hXt : X.1 ∈ ρ.treated) (hSX : S = (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1)
    {κ : ℕ → ℝ≥0∞} (hκ : ∀ m (hm : m < C.k) (hmn : m < j + 1), P.oldOrder (j + 1) ≤ m → ∀ V, ENNReal.ofReal (Φ.c.historyTests.𝔱.gaugeFixingWeight m hm (Φ.s.g m) (Φ.c.historyTests.ε m).toReal ((d.formed a).1.label.stepGaugePoints X.1 hmn) V) ≤ κ m)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 = (d.formed a).1.label.Z (P.oldOrder (j + 1)) ∩ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1)
    (hA : (d.formed a).1.label.ExtendsIn t₀.1.label ((C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1))
    (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (hsep : (d.formed a).1.label.Separated) (hcut : (d.formed a).1.label.AreCutoffs (d.formed a).1.action.cutoff) {η : ℝ} (hη : 0 ≤ η)
    (hold : (d.formed a).1.label.HasOldRegionFactorBound P X.1 Φ.c heM₁ Φ.s.g η) (hB : 0 ≤ Φ.c.B₀ * Φ.Sp.relicNumber (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1)) {E : ℝ}
    (hE : ∀ y ∈ Q, ∀ q ∈ (𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).term.domain {(𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).cube}
        ((d.formed a).1.fluct (D.basePoint y)) (D.rPending hL y), q.2.1 = 1 → BoundaryFamily.IsRealArg G q.1 ((d.formed a).1.fluct (D.basePoint y)) q.2.1 q.2.2 →
      (d.formed a).1.label.boxHalfFactorAt P X.1 (Φ.c.stageNumbers Φ.s.g) ((d.formed a).1.data (D.basePoint y)) ≠ 0 ∧
        ENNReal.ofReal (Real.exp ((𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).term {(𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).cube}
          q.1 ((d.formed a).1.fluct (D.basePoint y)) (D.rPending hL y) q.2.1 q.2.2).re) ≤
          ENNReal.ofReal (Real.exp E) * ENNReal.ofReal (Real.exp (-(weightedAction (((d.formed a).1.label.oldNbhd X.1 (P.oldOrder (j + 1)) 0 : Set (Site C.size)).indicator (invCouplingSq Φ.s.g (d.formed a).1.action.cutoff (j + 1)))
            (((d.formed a).1.label.boxHalfMinimiser P X.1 (Φ.c.stageNumbers Φ.s.g) ((d.formed a).1.data (D.basePoint y))).extend ((d.formed a).1.data (D.basePoint y)).background).toConfig).re)) *
              ∏ q ∈ (d.formed a).1.relicsIn X.1, (d.formed a).1.relicSup Φ.Sp (d.formed a).2 ⟨X.1, ρ.treated_subset hXt⟩ q (((d.formed a).2.split (D.basePoint y)).2 ⟨X.1, ρ.treated_subset hXt⟩))
    (y : (d.formed a).2.RSpace P hL ρ) (x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) (hx : x = D.basePoint y) :
    (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y (y.2 X) ≤
      (∏ m ∈ Ico (P.oldOrder (j + 1)) (j + 1), κ m) * ENNReal.ofReal (Real.exp (E + η + Φ.c.B₀ * Φ.Sp.relicNumber (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1))) *
        ((d.formed a).1.label.outerGauss X.1 (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) (P.oldOrder (j + 1)) (j + 1) ((d.formed a).1.fluct x) *
          t₀.1.massDensity Φ.c Φ.Sp t₀.2 heM₁ (2 * P.aStar) Φ.s.g Y₀ (b (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x))) ((t₀.2.split (b (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x)))).2 Y₀)) := by
  classical
  have hXm := ρ.treated_subset hXt
  have hX := hρ X.1 hXt
  have hX1 : X.1 ∉ ρ.first := by rw [hρ1]; exact notMem_empty _
  have hsplit : ∀ y' : (d.formed a).2.RSpace P hL ρ, ((d.formed a).2.split (D.basePoint y')).2 ⟨X.1, hXm⟩ = (y'.2 X).1 := fun y' ↦ D.split_basePoint_snd_of_notMem hL y' hXm hX1
  obtain ⟨z, hz⟩ : ∃ z, z = b (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x)) := ⟨_, rfl⟩
  -- the relic regions of the new label in `X`
  have hq : (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) ∈ (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).label.relics :=
    (Label.mem_rLabel_relics ρ (C.lt_L_mul_R_of_le_L hL (j + 1))).2 (.inl ⟨X.1, by rw [hρ1, sdiff_empty]; exact hXt, rfl⟩)
  have hrel : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicsIn X.1 = {⟨_, hq⟩} := by
    ext q
    unfold relicsIn
    rw [mem_singleton, mem_filter]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hs : q.1.2 ⊆ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1 := h.2
      rcases (Label.mem_rLabel_relics ρ (C.lt_L_mul_R_of_le_L hL (j + 1))).1 q.2 with ⟨Y, hY, he⟩ | ⟨-, hn⟩
      · have hYm := ρ.treated_subset (mem_sdiff.1 hY).1
        obtain ⟨c, hcY⟩ := Label.nonempty_of_mem_largeComponents hYm
        have h1 : (C.pi (j + 1) (d.formed a).1.label.ord_le).centre c ∈ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites Y := mem_unionSites.2 (by rwa [cubeOf_centre])
        have h2 := hs (by rw [← he]; exact h1)
        obtain rfl := Label.eq_of_mem_unionSites_of_mem_largeComponents hYm hXm h1 h2
        exact Subtype.ext he.symm
      · exact absurd (hs.trans (ρ.unionSites_subset_region hXt)) hn
    · rintro rfl
      exact ⟨mem_univ _, Subset.rfl⟩
  -- the weight
  have hwt : (w.weight X.1 (D.rBlock y) (y.2 X) : ℝ≥0∞) ≤ (d.formed a).2.weight X.1 ((d.formed a).1.toBlock (D.basePoint y)) (y.2 X).1 := by
    refine ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ((hw.second y X hXt).trans_le (mul_le_of_le_one_right (NNReal.coe_nonneg _) ?_)))
    have h1 := (d.formed a).1.label.componentTest_mem_Icc (X := X.1) (H := (Φ.c.stageNumbers Φ.s.g).toHistoryTests) (D.rBlock y)
    have h2 := (d.formed a).1.operationTestFactor_mem_Icc P hL (Φ.c.stageNumbers Φ.s.g) (X := X.1) (R := R X.1) (s := s) (D.basePoint y)
    have h3 := (d.formed a).1.label.boxDensityCutoff_nonneg (P := P) (X := X.1) (𝔫 := Φ.c.stageNumbers Φ.s.g) (R := R X.1) (s := s) (D.rBlock y)
    have h4 := (d.formed a).1.label.boxDensityCutoff_le_one (P := P) (X := X.1) (𝔫 := Φ.c.stageNumbers Φ.s.g) (R := R X.1) (s := s) (D.rBlock y)
    have h0 : 0 ≤ (384 : ℝ)⁻¹ * (1 - (d.formed a).1.label.componentTest X.1 (Φ.c.stageNumbers Φ.s.g).toHistoryTests (D.rBlock y)) := mul_nonneg (by norm_num) (sub_nonneg.2 h1.2)
    have h5 : (384 : ℝ)⁻¹ * (1 - (d.formed a).1.label.componentTest X.1 (Φ.c.stageNumbers Φ.s.g).toHistoryTests (D.rBlock y)) ≤ 1 :=
      (mul_le_of_le_one_right (by norm_num) (sub_le_self _ h1.1)).trans (by norm_num)
    exact (mul_le_of_le_one_right (mul_nonneg h0 h3) h2.2).trans ((mul_le_of_le_one_right h0 h4).trans h5)
  have hle : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).testedWeight Φ.c (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y ≤ (w.weight X.1 (D.rBlock y) (y.2 X) : ℝ≥0∞) := by
    unfold testedWeight
    split_ifs
    exacts [zero_le, le_rfl]
  have hform := hc.weight_formed_le d a hX hSX le_rfl hXm hκ Y₀ hY₀ x
  -- the relic term
  have hrs : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicSup Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X ⟨_, hq⟩ (y.2 X) ≤
      ENNReal.ofReal (Real.exp (Φ.c.B₀ * Φ.Sp.relicNumber (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1))) * (ENNReal.ofReal (Real.exp E) *
        (ENNReal.ofReal (Real.exp η) * EReal.exp (-(ENNReal.toEReal (t₀.1.label.componentFactorExponent Y₀.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t₀.1.action.cutoff (P.oldOrder (j + 1))) (t₀.1.data z))))) *
          ∏ q ∈ t₀.1.relicsIn Y₀.1, t₀.1.relicSup Φ.Sp t₀.2 Y₀ q ((t₀.2.split z).2 Y₀)) := by
    refine hu.relicSup_le_of_real hB fun (y' : (d.formed a).2.RSpace P hL ρ) hy' hψ s hs1 hs2 hs3 ↦ ?_
    have hψ' : ((d.formed a).2.split (D.basePoint y')).2 ⟨X.1, hXm⟩ = ((d.formed a).2.split x).2 ⟨X.1, hXm⟩ := by
      have h1 : y'.2 X = y.2 X := hψ
      rw [hx, hsplit, hsplit, h1]
    have key : ∀ (F' : ScaleForms N C.size) (p' : ROperationData.RPending (d.formed a).2 P ρ), (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).fluct y' = F' → ((D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).pending y' : ROperationData.RPending (d.formed a).2 P ρ) = p' →
        s ∈ (𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).term.domain {(𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).cube} F' p' ∧
        BoundaryFamily.IsRealArg G s.1 F' s.2.1 s.2.2 ∧
          ((D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicTerm _ hq).term {((D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicTerm _ hq).cube} s.1 ((D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).fluct y') ((D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).pending y') s.2.1 s.2.2 =
            (𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).term {(𝒜.relic (j + 1, (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) (d.formed a).1.label.ord_le).cube} s.1 F' p' s.2.1 s.2.2 := by
      rintro _ _ rfl rfl
      exact ⟨hs1, hs3, rfl⟩
    obtain ⟨h1, h2, h3⟩ := key _ _ (D.fluct_rNewTerm hL R Φ.c w F hF 𝒜 Q hQ y') (D.pending_rNewTerm hL R Φ.c w F hF 𝒜 Q hQ y')
    obtain ⟨htest, hbd⟩ := hE y' hy' s h1 hs2 h2
    refine (le_of_eq (congrArg (fun v : ℂ ↦ ENNReal.ofReal (Real.exp v.re)) h3)).trans (hbd.trans (mul_le_mul' (mul_le_mul' le_rfl ?_) ?_))
    · -- the action of the old region
      have hext : (d.formed a).1.label.ExtendsIn (d.formed a).1.label ((C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1) := ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
      obtain ⟨hdat, hcutoff⟩ := (StepFrame.UntreatedChain.step hk d a ht hc).isComponentData hX hSX le_rfl le_rfl hext ⟨X.1, hXm⟩ (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hXm)).symm Y₀ hY₀
      have hdata : t₀.1.label.IsComponentData Y₀.1 (t₀.1.data z) ((d.formed a).1.data (D.basePoint y')) := by
        obtain ⟨x', hx'⟩ : ∃ x', x' = (d.formed a).2.split.symm (((d.formed a).2.split x).1, ((d.formed a).2.split (D.basePoint y')).2) := ⟨_, rfl⟩
        have hs' : (d.formed a).2.split x' = (((d.formed a).2.split x).1, ((d.formed a).2.split (D.basePoint y')).2) := by rw [hx']; exact MeasurableEquiv.apply_symm_apply _ _
        have h4 := isComponentData_of_split_eq hf ⟨X.1, hXm⟩ (x := x) (x' := x') (fun b hb _ ↦ by rw [hs']) (by rw [hs']; exact hψ'.symm)
        have h5 := hdat x _ h4
        intro k hk' e he
        refine Eq.trans ?_ ((h5 k hk' e he).trans (by rw [hz]))
        rw [hf.data_eq (D.basePoint y') x' (by rw [hs']), Function.update_of_ne (by have := hX.oldOrder_lt; omega)]
      have ha := hold _ htest t₀.1.label hA Y₀.1 (subset_inter (Label.unionSites_subset_Z_of_mem_largeComponents Y₀.2) (hY₀.subset.trans inter_subset_right)) (d.formed a).1.action.cutoff t₀.1.action.cutoff hcut fun i _ hi x hx ↦ hcutoff i hi x hx
      rw [← Label.componentFactorExponent_congr hdata] at ha
      have hnn : 0 ≤ (weightedAction (((d.formed a).1.label.oldNbhd X.1 (P.oldOrder (j + 1)) 0 : Set (Site C.size)).indicator (invCouplingSq Φ.s.g (d.formed a).1.action.cutoff (j + 1)))
          (((d.formed a).1.label.boxHalfMinimiser P X.1 (Φ.c.stageNumbers Φ.s.g) ((d.formed a).1.data (D.basePoint y'))).extend ((d.formed a).1.data (D.basePoint y')).background).toConfig).re :=
        re_plaquetteAction_nonneg (fun q ↦ Set.indicator_nonneg (fun x _ ↦ hsep.invCouplingSq_nonneg hcut Φ.s.g x) _) (GField.isGaugeField_toConfig _)
      obtain ⟨A, hAdef⟩ : ∃ A, A = (weightedAction (((d.formed a).1.label.oldNbhd X.1 (P.oldOrder (j + 1)) 0 : Set (Site C.size)).indicator (invCouplingSq Φ.s.g (d.formed a).1.action.cutoff (j + 1)))
          (((d.formed a).1.label.boxHalfMinimiser P X.1 (Φ.c.stageNumbers Φ.s.g) ((d.formed a).1.data (D.basePoint y'))).extend ((d.formed a).1.data (D.basePoint y')).background).toConfig).re := ⟨_, rfl⟩
      rw [← hAdef] at ha hnn ⊢
      have h6 : ENNReal.ofReal (Real.exp (-(A + η))) ≤ EReal.exp (-(ENNReal.toEReal (t₀.1.label.componentFactorExponent Y₀.1 Φ.c heM₁ (2 * P.aStar) (invCouplingSq Φ.s.g t₀.1.action.cutoff (P.oldOrder (j + 1))) (t₀.1.data z)))) := by
        rw [← EReal.exp_coe, EReal.coe_neg]
        refine EReal.exp_monotone (EReal.neg_le_neg_iff.2 ((EReal.coe_ennreal_le_coe_ennreal_iff.2 ha).trans ?_))
        rw [EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg hnn hη)]
      refine (le_of_eq ?_).trans (mul_le_mul' le_rfl h6)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    · -- the old relic regions
      rw [hψ', hz]
      exact hc.prod_relicSup_formed_le d a ht hX hSX le_rfl hXm Y₀ hY₀ x
  -- the product
  have hspl : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y (y.2 X) =
      (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).testedWeight Φ.c (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y * ∏ q ∈ (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicsIn X.1, (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicSup Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X q (y.2 X) :=
    bareDensity_split _ Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y
  rw [hspl, hrel, prod_singleton, massDensity_eq, replace_self, bareDensity_split]
  rw [← hsplit y, ← hx] at hwt
  refine (mul_le_mul' (hle.trans (hwt.trans hform)) hrs).trans (le_of_eq ?_)
  rw [← hz, Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
