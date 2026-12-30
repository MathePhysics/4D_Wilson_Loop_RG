module

public import CoreLean.WilsonLoop.Core.ChainPointwise
public import CoreLean.WilsonLoop.Core.OldRegionLeastMass
public import CoreLean.WilsonLoop.Core.SecondClassChain

/-!
# The mass of a component of the second class from the bound of its density

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, steps (4), (5): let the density of a component `X` of the second class, with the numbers of its relic regions and without the factor `e^{-a_X}`, be at most a constant times a Gaussian weight
of the outer variables times the density of the component `Y = Z_h ∩ X` of the order `h`, at the field under the new one. This is the function `Φ(f)` of step (4). Then the mass of the density of `X` is at most this constant times the constants of the
Gaussian integrals and of the stages times the factor `𝔗_h(Y)`.

The density contains the weights of the steps, that is, the gauge fixings and the Gaussian weights of the outer variables. In the Core they belong to the lumped term `𝖥_X`, whose supremum over the pairs is the number of the relic region. The number of the
relic region alone has no such bound, as the logarithms of the weights at the fields of the term do not cancel in it.

* `StepFrame.UntreatedChain.leastMass_bareDensity_treated_le`: the bound of the mass.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame.UntreatedChain

attribute [local irreducible] Label.rLabel

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {Kc : StepConsts G} {j : ℕ} {P : ROperationParams} {t₀ : FormedTerm C G (P.oldOrder (j + 1))} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field} {S : Finset (Site C.size)}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}

/-- **The mass of a component of the second class** (Core, the proof of `lem:second-class-factor`, steps (4), (5)) from the bound `hbd` of its density: the constants are the numbers `σ` of the Gaussian integrals of the outer variables and those of the
bonds of the stages. -/
theorem leastMass_bareDensity_treated_le (hc : Φ.UntreatedChain hL Kc S t₀ t b) {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk Kc Dc t p) (a : ℝ) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp)
    {D : (d.formed a).2.ROperationData P} {R : Finset (C.pi (j + 1) (d.formed a).1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : (d.formed a).1.label.RChoice} {w : (d.formed a).2.RWeights P ρ} {F : (d.formed a).2.RSpace P hL ρ → ℂ} {hF : Measurable F}
    {𝒜 : TermAction N C (ROperationData.RPending (d.formed a).2 P ρ)} {Q : Set ((d.formed a).2.RSpace P hL ρ)} {hQ : MeasurableSet Q} {s : ℝ} (hw : D.IsOperationWeights hL R (Φ.c.stageNumbers Φ.s.g) s w)
    (X : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).label.largeComponents) (hXt : X.1 ∈ ρ.treated) (hX1 : X.1 ∉ ρ.first) (hSX : S = (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1)
    (hN : K.IsStageNumbers hr hG eMc c (Φ.c.stageNumbers Φ.s.g) P (j + 1)) (hcK : K.IsStageConstant hr hG c)
    (hX : (d.formed a).1.label.IsSmallOld P.toOperationParams X.1) (hℓ : (d.formed a).1.label.IsolatedRelics) (hf : (d.formed a).2.StateLocal) (havg : (d.formed a).1.HasAveragedData (Φ.c.stageNumbers Φ.s.g).cubeTest.hr)
    (hf₀ : t₀.2.StateLocal) (hA : (d.formed a).1.label.ExtendsIn t₀.1.label ((C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1)) {γ : ℝ} (hγ : 0 < γ) {σ : ℕ → ℝ≥0∞}
    (hσ : ∀ m, P.oldOrder (j + 1) ≤ m → m < j + 1 → ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / γ) ^ (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ σ m)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 = (d.formed a).1.label.Z (P.oldOrder (j + 1)) ∩ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1)
    (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (α : ℝ) (Q₀ : ROperationParams) {C₁ : ℝ≥0∞}
    (hbd : ∀ (y : (d.formed a).2.RSpace P hL ρ) (x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ), x = D.basePoint y →
      (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y (y.2 X) ≤ C₁ * ((d.formed a).1.label.outerGauss X.1 γ (P.oldOrder (j + 1)) (j + 1) ((d.formed a).1.fluct x) *
        t₀.1.massDensity Φ.c Φ.Sp t₀.2 heM₁ α Φ.s.g Y₀ (b (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x))) ((t₀.2.split (b (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x)))).2 Y₀))) :
    leastMass (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) P X ((D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X) ≤
      C₁ *
        ((∏ i ∈ Ico (P.oldOrder (j + 1)) (j + 1), ENNReal.ofReal (stageBondConst (Φ.c.stageNumbers Φ.s.g).cubeTest.hG (Φ.c.stageNumbers Φ.s.g).cubeTest.r C.L) ^ (8 * (100 ^ 4 * (C.L * (C.M * C.R (i + 1))) ^ 4))) *
          ((∏ m ∈ Ico (P.oldOrder (j + 1)) (j + 1), σ m) * t₀.1.componentMass Φ.c Φ.Sp t₀.2 Q₀ heM₁ α Φ.s.g Y₀)) := by
  have hXm := ρ.treated_subset hXt
  have hY₀' : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 = t₀.1.label.Z (P.oldOrder (j + 1)) ∩ (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites X.1 := hY₀.trans (by
    ext z
    have h1 := Finset.ext_iff.1 (hA.sets _ le_rfl).2.1 z
    simp only [mem_inter, Label.Z, mem_compl] at h1 ⊢
    tauto)
  obtain ⟨q, hqm, hq1, hq2⟩ := hX.exists_majorant_massDensity hL t₀.2 hf₀ hA Y₀ hY₀' Φ.c Φ.Sp heM₁ α Φ.s.g Q₀
  have hchain := hc.step hk d a ht
  rw [hSX] at hchain
  refine (hchain.leastMass_rNewForm_treated_le X hXt hX1 hN hcK hX hℓ hf havg hf₀ hA hγ hσ Y₀ hY₀ Q₀ q (s := s) (C₀ := C₁) fun x y ψ hy hne ↦ ?_).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hq2)))
  have hyX : y.2 X = ψ := by rw [← hy]; exact Function.update_self ..
  -- the density at the field `y`
  have hbare : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X x ψ = (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y (y.2 X) := by
    have h1 : (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace X y (y.2 X) = y := (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace_self X y
    unfold bareDensity
    rw [hy, h1, hyX]
  have hspl : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y (y.2 X) =
      (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).testedWeight Φ.c (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y * ∏ q ∈ (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicsIn X.1, (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).relicSup Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X q (y.2 X) :=
    bareDensity_split _ Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y
  have hle : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).testedWeight Φ.c (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y ≤ (w.weight X.1 (D.rBlock y) (y.2 X) : ℝ≥0∞) := by
    unfold testedWeight
    split_ifs
    exacts [zero_le, le_rfl]
  have hw0 : w.weight X.1 (D.rBlock y) (y.2 X) ≠ 0 := fun h ↦ hne (by
    rw [hbare, hspl, le_antisymm (hle.trans_eq (by rw [h, ENNReal.coe_zero])) zero_le, zero_mul])
  have hsec := hw.second y X hXt
  have htest : (d.formed a).1.operationTestFactor P hL (Φ.c.stageNumbers Φ.s.g) X.1 (R X.1) s (D.basePoint y) ≠ 0 := fun h ↦ hw0 (NNReal.coe_eq_zero.1 (hsec.trans (by rw [h, mul_zero, mul_zero])))
  refine ⟨htest, ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x' : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ, x' = D.basePoint y := ⟨_, rfl⟩
  rw [hbare]
  refine (hbd y x' hx').trans (mul_le_mul' le_rfl ?_)
  -- the density of the old region
  obtain ⟨z, hz⟩ : ∃ z, z = b (oldPoint t.2 p.region (stepTermFibre x') (stepTermVout x')) := ⟨_, rfl⟩
  have hfin := mul_le_mul' (le_refl ((d.formed a).1.label.outerGauss X.1 γ (P.oldOrder (j + 1)) (j + 1) ((d.formed a).1.fluct x'))) (hq1 z)
  subst hz
  subst hx'
  exact hfin

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
