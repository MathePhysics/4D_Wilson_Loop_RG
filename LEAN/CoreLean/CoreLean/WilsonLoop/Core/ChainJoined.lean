module

public import CoreLean.WilsonLoop.Core.ThirdPairRegular
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The configurations of a chain as joined pairs

Core, `def:evaluation-pairs`(ii), `lem:real-point`, `prop:chain-membership`(iii): the configuration of a chain at a complex pair, with its own current, is a pair over the critical gauge field of the
chain at the real point, and the configuration is its own base, whose form is the form of the pair. The chain is holomorphic along the family which joins its argument to a real one, so that the explicit conditions along this family are all that has to be proved.

* `ExplicitConditions.isBaseForm`: the first form of the explicit conditions is the form of the base, if the pair is its own base.
* `PairData.isJoined_of_family`: **a holomorphic family of configurations over one critical gauge field gives a pair which is joined to real pairs**.
* `StepFrame.isReadPair_of_family`: the condition `StepFrame.IsReadPair` for the terms which read the configuration, with a pair over the gauge field of the family.
-/

@[expose] public section

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A pair which is its own base has the form of the explicit conditions as the form of the base**: `W₀ = 𝐔 = e^{ia₀𝐀}U`. The bounds of the values and of the first differences are those of the explicit conditions; the Hölder bound of the first differences is a condition of its own. -/
theorem ExplicitConditions.isBaseForm {S : SeqDom} {ρ₀ ρ₁ d : ℕ → ℝ} {CJ βd β : ℝ} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} {W U : Config N (SequenceAverages.N0 S)}
    {J A : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {q : Form1 N (SequenceAverages.N0 S)}
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ W J U A K ψ q) (hH : HasHolderBound S β Ω j X (fun i => d i * ρ₁ i) U A) : IsBaseForm G β Ω j X (fun i => d i * ρ₁ i) W U A :=
  ⟨h.rep, h.form_mem, h.form_sup, h.form_grad, hH⟩

/-- **The form of the explicit conditions is small**: `a₀‖𝐀‖ ≤ 1/8` by the bound of the form in the layers, so that it is determined by the configuration. -/
theorem ExplicitConditions.a0_form_le {S : SeqDom} {ρ : StepRadii} (hρ : ρ.IsValid N S.L) {βd : ℝ} {s : PairSize} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {W U : Config N (SequenceAverages.N0 S)} {J A : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {q : Form1 N (SequenceAverages.N0 S)} (h0 : Ω 0 = univ)
    (h : ExplicitConditions S G βd Ω j X (ρ.factor s j) ρ.ρ₀ ρ.ρ₁ ρ.CJ W J U A K ψ q) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ) : SequenceAverages.a0 S * ‖A μ x‖ ≤ 1 / 8 := by
  obtain ⟨i, hi, -⟩ := exists_inLayer h0 j x
  have hd : ρ.factor s j i ≤ 1 := by
    have hθ : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
    cases s with
    | strict => exact mul_le_one₀ hρ.lt_one.le (layerFactor_nonneg (hρ.β_le.trans (by norm_num)) j i) (layerFactor_le_one hρ.β_nonneg j i)
    | large => exact layerFactorPlus_le_one hθ hρ.lt_one.le hρ.β_nonneg (hρ.β_le.trans (by norm_num)) j i
  have hρ₁ : ρ.ρ₁ i ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := le_mul_of_one_le_left (add_nonneg (hρ.ρ₀_nonneg i) (hρ.ρ₁_nonneg i)) h1
    have h3 : 1 / (512 * √(N : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le : (1 : ℝ) ≤ N)])
    linarith only [h2, h3, hρ.small i, hρ.ρ₀_nonneg i]
  exact (mul_le_mul_of_nonneg_right (a0_le_sp i) (norm_nonneg _)).trans ((h.form_sup i x hi μ hx).trans ((mul_le_of_le_one_left (hρ.ρ₁_nonneg i) hd).trans hρ₁))

/-- **The pair of a chain is joined to real pairs** (`def:evaluation-pairs`(ii)): the configurations `W_z`, holomorphic along the segment from `-i` to `i` and real near `0`, with their own currents and
with forms which satisfy the explicit conditions of the size `s` over one gauge field `U`, critical for a sequence of domains which contains the label, if every `W_z` on the segment satisfies the condition on a base, the first differences of its form have the Hölder bound of a base, and `U` is regular in the layers with the factors of the size `s`. -/
theorem PairData.isJoined_of_family {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {α : ℕ → ℝ}
    (𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S))) (hComplex : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {s : PairSize} {j : ℕ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} (hU : selfRoot hG S j Ω X U ∈ criticalRoots hG S α 𝔅) (h0 : Ω 0 = univ)
    (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) (hUl : IsLayerRegular hG S ρ.Kreg (fun i => ρ.factor s j i * ρ.reg i) (selfRoot hG S j Ω X U).P) (hg : LayerGauges S G Q.Br Ω j X (fun i => ρ.gaugeFactor s * ρ.ρ₀ i) U) {W : ℂ → Config N (SequenceAverages.N0 S)} {F : ℂ → BaseForms N S}
    (hW : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z => (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hF : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt X F (y * Complex.I))
    (hreal : ∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W r μ x ∈ G.carrier) ∧ FormsReal G X (F r))
    (hE : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions S G Q.βd Ω j X (ρ.factor s j) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W (y * Complex.I)) (current (aC S) hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K
      (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hH : ∀ y ∈ Icc (-1 : ℝ) 1, HasHolderBound S ((1 + Q.βd) / 2) Ω j X (fun i => ρ.factor s j i * ρ.ρ₁ i) U (F (y * Complex.I)).A)
    (h𝔅 : ∀ y ∈ Icc (-1 : ℝ) 1, 𝔅.holds j Ω X U (W (y * Complex.I))) :
    PairData.IsJoined Q ρ (stepRoots hG S α 𝔅) s ⟨j, Ω, X, W Complex.I, current (aC S) hG (W Complex.I), U⟩ := by
  refine ⟨⟨(F Complex.I).A, (F Complex.I).K, (F Complex.I).ψ, (F Complex.I).p, (F Complex.I).A⟩, fun z => ⟨j, Ω, X, W z, current (aC S) hG (W z), U⟩,
    fun z => ⟨(F z).A, (F z).K, (F z).ψ, (F z).p, (F z).A⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun y hy => ⟨hW y hy, fun μ x => ?_, ⟨(hF y hy).A, (hF y hy).K, (hF y hy).ψ, (hF y hy).p, (hF y hy).A⟩⟩, ?_, fun y hy => ?_⟩
  · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG (hW y hy)) μ) x
  · filter_upwards [hreal] with r hr
    exact ⟨fun μ x => ⟨hr.1 μ x, current_mem_lie hG (SequenceAverages.a0 S) hr.1 μ x⟩, ⟨hr.2.A, hr.2.K, hr.2.ψ, hr.2.p, hr.2.A⟩⟩
  · -- the root of the kind (ii)
    let r : Root S N := ⟨⟨j, Ω, X, W (y * Complex.I), current (aC S) hG (W (y * Complex.I)), U⟩, W (y * Complex.I), ⟨j, Ω, X, U, current (aC S) hG U, U⟩, U⟩
    have hr : r ∈ stepRoots hG S α 𝔅 := ⟨hU, rfl, rfl, fun _ _ _ => rfl, .inr (h𝔅 y hy)⟩
    have hx : r.P.IsExplicit Q ρ s := ⟨hg, _, _, _, _, hE y hy⟩
    exact ⟨⟨r, false, r.R, ⟨.root hr ⟨le_rfl, h0, hanti, fun _ _ => subset_rfl, subset_rfl⟩, hx, baseCurrent_of_explicit hComplex hρ hx fun _ _ _ => rfl⟩, ⟨(hE y hy).isBaseForm (hH y hy), hUl.below le_rfl (fun _ _ => subset_rfl) subset_rfl rfl fun _ _ => le_rfl⟩⟩, hE y hy⟩

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- The conditions on the supports and the bases of the roots of a step. -/
abbrev StepFrame.bases (Φ : StepFrame C G) : RootBases (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT)) (Site (SequenceAverages.N0 Φ.D₀.toSeqDom)) (Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)) :=
  rootBases Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb Φ.ρ.Kreg Φ.ρ.reg Φ.D₀

/-- **The configuration of a chain is read by a term** whose set is `X`: the reduction of `prop:chain-membership`(iii) to the explicit conditions and the Hölder bound of the form along the family, the regularity of the gauge field near
`X` and in the layers, and the room near the anchors. The gauges (E2) follow from the regularity. -/
theorem StepFrame.isReadPair_of_family {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) {ℓ : Label C n} {s : PairSize} {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj : j ≤ n)
    (hjk : j ≤ Φ.D₀.toSeqDom.k) {X : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hΩ : ∀ l, Ω l = C.toScales.toTorus (ℓ.Ω l))
    {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hY : Y = C.toScales.toTorus (X ∩ ℓ.support)) {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hU : selfRoot Φ.c.hG Φ.D₀.toSeqDom j Ω Y U ∈ criticalRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr Φ.bases)
    (hUl : IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg (fun i => Φ.ρ.factor s j i * Φ.ρ.reg i) (selfRoot Φ.c.hG Φ.D₀.toSeqDom j Ω Y U).P)
    (hreg : IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j Ω
      (extSet Φ.D₀.toSeqDom (C.toScales.toTorus X) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j)) ∩
        latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) U)
    {W : ℂ → Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} {F : ℂ → BaseForms N Φ.D₀.toSeqDom}
    (hW : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z => (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hF : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt Y F (y * Complex.I))
    (hreal : ∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W r μ x ∈ G.carrier) ∧ FormsReal G Y (F r))
    (hE : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd Ω j Y (Φ.ρ.factor s j) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ (W (y * Complex.I)) (current (aC Φ.D₀.toSeqDom) Φ.c.hG (W (y * Complex.I))) U
      (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hH : ∀ y ∈ Icc (-1 : ℝ) 1, HasHolderBound Φ.D₀.toSeqDom ((1 + Φ.Q₀.βd) / 2) Ω j Y (fun i => Φ.ρ.factor s j i * Φ.ρ.ρ₁ i) U (F (y * Complex.I)).A)
    (h𝔅 : ∀ y ∈ Icc (-1 : ℝ) 1, Φ.bases.holds j Ω Y U (W (y * Complex.I)))
    (hroom : (⟨j, Ω, Y, W Complex.I, current (aC Φ.D₀.toSeqDom) Φ.c.hG (W Complex.I), U⟩ : PairData Φ.D₀.toSeqDom N).HasRoom Φ.Q₀ Φ.ρ n (Φ.ρ.θ * Φ.ρ.β / 8) {z | ∃ q ∈ 𝒬, z ∈ anchorSites Φ.D₀ Φ.Da q})
    {R : Config N C.size} (hR : ∀ μ x, W Complex.I μ (x.cast Φ.D₀.size_eq_N0) = R μ x) : ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData ℓ s 𝒬 j X R P ∧ P.U = U := by
  have hg : LayerGauges Φ.D₀.toSeqDom G Φ.Q₀.Br Ω j Y (fun i => Φ.ρ.gaugeFactor s * Φ.ρ.ρ₀ i) U := by
    rw [hY]
    exact (hn.gauges ℓ hj hjk X (fun l _ => hΩ l) hUl.real hreg).mono_radii (zero_le_one.trans Φ.Q₀.one_le_Br) fun i _ => mul_le_mul_of_nonneg_right (by cases s with
      | strict => exact le_rfl
      | large => exact hΦ.valid.lt_one.le) (hΦ.valid.ρ₀_nonneg i)
  have h0 : Ω 0 = univ := (hΩ 0).trans ℓ.toDomainSeq.toSeqDom.Ω_zero
  have h1 : ∀ i < j, Ω (i + 1) ⊆ Ω i := fun i _ => ((hΩ (i + 1)).trans_subset (ℓ.toDomainSeq.toSeqDom.Ω_succ i)).trans_eq (hΩ i).symm
  have hJ := PairData.isJoined_of_family Φ.bases (Q := Φ.Q₀) (ρ := Φ.ρ) (α := Φ.αr) (s := s) hΦ.complex hΦ.valid hU h0 h1 hUl hg hW hF hreal hE hH h𝔅
  have e : W Complex.I = R.cast Φ.D₀.size_eq_N0 := funext fun μ => funext fun x => by
    have h1 := hR μ (x.cast Φ.D₀.size_eq_N0.symm)
    have h2 := Config.cast_apply_cast Φ.D₀.size_eq_N0 R μ (x.cast Φ.D₀.size_eq_N0.symm)
    rw [Site.cast_cast_symm] at h1 h2
    exact h1.trans h2.symm
  refine ⟨_, ⟨rfl, fun l _ => hΩ l, hY, hJ, hreg, hroom, fun b _ => (hR b.1 b.2).symm, fun b _ => ?_⟩, rfl⟩
  change _ = current (aC Φ.D₀.toSeqDom) Φ.c.hG (W Complex.I) b.1 (b.2.cast Φ.D₀.size_eq_N0)
  rw [e, Φ.D₀.aC_toSeqDom]
  exact (current_cast Φ.D₀.size_eq_N0 (C.spacing 0 : ℂ) Φ.c.hG R b.1 b.2).symm

end CoreLean.WilsonLoop

end
