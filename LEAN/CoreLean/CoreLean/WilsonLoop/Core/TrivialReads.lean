module

public import CoreLean.FieldPairMem
public import CoreLean.WilsonLoop.Core.MovedPairAnalytic
public import CoreLean.WilsonLoop.Core.StepBackgroundIn
public import CoreLean.WilsonLoop.Core.TrivialActionInvariance

@[expose] public section

/-!
# The terms of a density are defined along the small minimal configurations

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): "By `thm:background-field` the finitely many restrictions belong on a ball about zero to the
families of `def:evaluation-pairs`(i), with the identity gauges in (E2)". The configurations are `W_A = e^{ia₀A}` for a small form `A` with values in `𝔤^c`;
the pairs of `W_A` have the representative with the gauge field `1`, and the classes of the pairs of the terms are open and contain the trivial pair.

* `eventually_fieldPair_rep`: the pair of `W_A` has a representative over the gauge field `1`.
* `IsPairClass.eventually_fieldPair`: it lies in every class of pairs which contains the trivial pair.
* `StepWorld.eventually_openOver`: the pairs of the transforms of `W_A` lie in the class of the second family and in the spaces of the regular terms.
* `RTermFamily.eventually_domain`: the pairs of `W_A` lie in the domains of the `𝐑`-terms.
* `StepWorld.exists_readsFamily`: **the terms of a density are defined along the minimal configurations** `W(B)`, `‖B‖ < ρ`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal PairConcrete RetainedSmallField SequenceOperators
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Pairs

variable {S : SeqDom}

/-- The configuration `e^{ia₀A}` depends continuously on the form. -/
theorem continuous_expMul_liftForm (hG : G.LieInput) :
    Continuous fun A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG => expMul (aC S) (liftForm hG A) (fun _ _ => (1 : GLN)) :=
  continuous_pi fun μ => continuous_pi fun x => (continuous_expU.comp ((continuous_subtype_val.comp
    ((continuous_apply x).comp (continuous_apply μ))).const_smul (Complex.I * aC S))).mul continuous_const

omit [NeZero N] in
theorem expMul_liftForm_zero (hG : G.LieInput) : expMul (aC S) (liftForm hG (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)) (fun _ _ => (1 : GLN)) = fun _ _ => 1 := by
  funext μ x
  show expU ((Complex.I * aC S) • (0 : Mat)) * 1 = 1
  rw [smul_zero, expU_zero, mul_one]

/-- The pair of `e^{ia₀A}` depends continuously on the form. -/
theorem continuous_fieldPair (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) :
    Continuous fun A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG => fieldPair hG X (liftForm hG A) := by
  have hE := continuous_expMul_liftForm (S := S) hG
  exact Continuous.prodMk (continuous_pi fun b => (continuous_apply b.val.2).comp ((continuous_apply b.val.1).comp hE))
    (continuous_pi fun b => (continuous_current_config hG b.val.1 b.val.2).comp hE)

/-- **The pair of a small field has a representative over the gauge field `1`.** -/
theorem eventually_fieldPair_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (X : Set (Tor (ellT S.L S.mT))) :
    ∀ᶠ A in 𝓝 (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG),
      ∃ A', PairSpaceRep Q j X α₀ α₁ α₀ (fieldPair hG X (liftForm hG A)) (restrictSupport S (fineSet S X) (fun _ _ => 1)) A' := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨α, hα, hαa, hα0, hα1⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ a₆ ∧ α ≤ α₀ ∧ α ≤ α₁ :=
    ⟨min a₆ (min α₀ α₁), lt_min ha₆ (lt_min hα₀ hα₁), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hK : 0 ≤ xNormK S j := le_max_of_le_left (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have hev : ∀ᶠ A in 𝓝 (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG), xNormK S j * ‖A‖ < c₁₅ * α := by
    refine (continuous_const.mul continuous_norm).continuousAt.eventually_lt continuousAt_const ?_
    show xNormK S j * ‖(0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)‖ < c₁₅ * α
    rw [norm_zero, mul_zero]
    positivity
  filter_upwards [hev] with A hA
  have hF : FieldBounds S X j (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (fun _ _ => (1 : GLN)))) Q.βd (c₁₅ * min α α) (liftForm hG A) := by
    rw [one_value, min_self]
    exact fieldBounds_of_xNormF S (((xNormF_le_norm S X j Q.βd_pos.le Q.βd_lt_one.le _).trans
      (mul_le_mul_of_nonneg_left (norm_liftForm_le S hG A) hK)).trans hA.le)
  have hρ : 0 ≤ c₁₅ * min α α := mul_nonneg hc₁₅.le (le_min hα.le hα.le)
  obtain ⟨hmr, -⟩ := hSS S Q hSL hSame hϱ hM hj hα.le hα.le hαa hαa (trivial_pairSpaceRep G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM j X (α / 2) (α / 2)
    (by positivity) (by positivity)) (liftForm hG A) (fun μ x => (A μ x).2) 0 (fun _ => (G.lieCSubmodule hG).zero_mem) le_rfl hF.sup hF.grad hF.holder
    (by rw [sup0On_zero, mul_zero]; exact hρ) (by rw [holder0On_zero, mul_zero]; exact hρ)
  refine ⟨_, (hmr.congr_interior ?_ (fun b hb => (moved_second_current (S := S) hG (X := X) (fun _ _ => 1) (liftForm hG A) b.val.1 b.val.2 hb).symm)
    (fieldPair_manifold hG X A · |>.2)).mono hα0 hα1 hα0⟩
  show restrictSupport S (fineSet S X) (expMul (aC S) (liftForm hG A) (fun _ _ => 1)) =
    restrictSupport S (fineSet S X) (MovedPlaquette.move (pairConfig S (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : GLN))))) (liftForm hG A) (a0 S))
  have hpc : pairConfig S (restrictPair S X (fun _ _ => (1 : GLN)) (current (aC S) hG (fun _ _ => (1 : GLN)))) = fun _ _ => 1 := one_value (N := N) S X
  rw [hpc, move_one_eq_expMul]

/-- **The pair of a small field lies in every class of pairs which contains the trivial pair**, over the gauge field `1`. -/
theorem IsPairClass.eventually_fieldPair {𝒪 : RealPairSets S N} (h : IsPairClass G 𝒪) (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    (h1 : (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : GLN))), restrictSupport S (fineSet S X) (fun _ _ => 1)) ∈ 𝒪 X) :
    ∀ᶠ A in 𝓝 (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG),
      (fieldPair hG X (liftForm hG A), restrictSupport S (fineSet S X) (fun _ _ => (1 : GLN))) ∈ 𝒪 X := by
  have e : fieldPair hG X (liftForm hG (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)) = restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : GLN))) := by
    rw [fieldPair, expMul_liftForm_zero]
  have hm := fieldPair_manifold hG X (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)
  have h2 := h.nhds X _ _ h1 (e ▸ hm)
  rw [← e] at h2
  filter_upwards [(continuous_fieldPair hG X).continuousAt.eventually h2] with A hA
  exact hA (fieldPair_manifold hG X A)

end Pairs

section Configurations

variable {n : ℕ} [NeZero n]

/-- The configuration `W_A = e^{iaA}` of a form with values in `𝔤^c`. -/
def fieldConfig (a : ℂ) (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) : Config N n :=
  expMul a (fun μ x => (A μ x : Mat)) (fun _ _ => 1)

/-- The transport of a form to an equal lattice. -/
def castForm {n' : ℕ} (h : n = n') (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) : Fin 4 → Site n' → G.lieCSubmodule hG :=
  fun μ x => A μ (x.cast h.symm)

omit [NeZero N] [NeZero n] in
theorem continuous_castForm {n' : ℕ} (h : n = n') (hG : G.LieInput) : Continuous (castForm (G := G) h hG) :=
  continuous_pi fun μ => continuous_pi fun x => (continuous_apply (x.cast h.symm)).comp (continuous_apply μ)

omit [NeZero N] in
theorem analyticAt_castForm {n' : ℕ} [NeZero n'] (h : n = n') (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) : AnalyticAt ℂ (castForm (G := G) h hG) A := by
  subst h
  exact analyticAt_id

omit [NeZero N] in
theorem fieldConfig_cast {n' : ℕ} [NeZero n'] (h : n = n') (a : ℂ) (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) :
    (fieldConfig a hG A).cast h = fieldConfig a hG (castForm h hG A) := by
  subst h
  rfl

omit [NeZero N] in
theorem coe_fieldConfig (a : ℂ) (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
    ((fieldConfig a hG A μ x : GLN) : Mat) = NormedSpace.exp ((Complex.I * a) • (A μ x : Mat)) := by
  show ((expU ((Complex.I * a) • (A μ x : Mat)) * 1 : GLN) : Mat) = _
  rw [mul_one, expU_val]

/-- The configuration of a form is continuous, takes values in `G^c`, is `1` at `0`, and depends holomorphically on the form. -/
theorem continuous_fieldConfig (a : ℂ) (hG : G.LieInput) : Continuous (fieldConfig (N := N) (n := n) a hG) :=
  continuous_pi fun μ => continuous_pi fun x => (continuous_expU.comp ((continuous_subtype_val.comp
    ((continuous_apply x).comp (continuous_apply μ))).const_smul (Complex.I * a))).mul continuous_const

omit [NeZero N] in
theorem fieldConfig_mem_complexified (a : ℂ) (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) : fieldConfig a hG A μ x ∈ G.complexified := by
  show expU ((Complex.I * a) • (A μ x : Mat)) * 1 ∈ G.complexified
  rw [mul_one, ← smul_smul]
  exact Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem _ (A μ x).2, rfl⟩

omit [NeZero N] [NeZero n] in
theorem fieldConfig_zero (a : ℂ) (hG : G.LieInput) : fieldConfig (N := N) (n := n) a hG 0 = 1 := by
  funext μ x
  show expU ((Complex.I * a) • (0 : Mat)) * 1 = 1
  rw [smul_zero, expU_zero, mul_one]

omit [NeZero N] in
theorem analyticAt_fieldConfig (a : ℂ) (hG : G.LieInput) (A : Fin 4 → Site n → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun A => ((fieldConfig a hG A μ x : GLN) : Mat)) A := by
  simp only [coe_fieldConfig]
  exact (NormedSpace.exp_analytic _).comp (((G.lieCSubmodule hG).subtypeL.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => G.lieCSubmodule hG) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → G.lieCSubmodule hG) μ))).analyticAt A |>.fun_const_smul (c := Complex.I * a))

/-- **The pairs of a small field lie in a relatively open set of pairs which contains the trivial pair.** -/
theorem PairOn.IsRelOpen.eventually_fieldConfig {X : Finset (Site n)} {D : Set (PairOn N X)} (hD : PairOn.IsRelOpen G D) (h1 : PairOn.trivial ∈ D) (hG : G.LieInput) (a b : ℂ) :
    ∀ᶠ A in 𝓝 (0 : Fin 4 → Site n → G.lieCSubmodule hG), PairOn.ofCurrent a hG X (fieldConfig b hG A) ∈ D := by
  have hc : ContinuousAt (fun A : Fin 4 → Site n → G.lieCSubmodule hG => (PairOn.ofCurrent a hG X (fieldConfig b hG A)).toAmbient) 0 :=
    ContinuousAt.prodMk (continuousAt_pi.2 fun c => (analyticAt_fieldConfig b hG 0 c.1.1 c.1.2).continuousAt)
      (continuousAt_pi.2 fun c => (current_family_analyticAt a hG _ (fun μ' x' => analyticAt_fieldConfig b hG 0 μ' x') c.1.1 c.1.2).continuousAt)
  have e : PairOn.ofCurrent a hG X (fieldConfig b hG 0) = PairOn.trivial := by rw [fieldConfig_zero, PairOn.ofCurrent_one]
  have hm : (PairOn.ofCurrent a hG X (fieldConfig b hG 0)).MemComplexified G := PairOn.memComplexified_ofCurrent a hG (fieldConfig_mem_complexified b hG 0)
  rw [← e] at h1
  have h2 := hD _ h1 hm
  filter_upwards [hc.eventually h2] with A hA
  exact hA _ rfl (PairOn.memComplexified_ofCurrent a hG (fieldConfig_mem_complexified b hG A))

end Configurations

variable {C : CubeSystem}

/-- The pair of the configuration on a set of the torus, for the sequence of any domains. -/
theorem ofCurrent_fieldConfig {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (hG : G.LieInput) {X : Finset (Site C.size)} {X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hX : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' (X : Set (Site C.size))) (A : Fin 4 → Site C.size → G.lieCSubmodule hG) :
    PairOn.ofCurrent (aC D.toSeqDom) hG X (fieldConfig (aC D.toSeqDom) hG A) = (pairOnEquiv hX).symm (fieldPair (S := D.toSeqDom) hG X' (liftForm (S := D.toSeqDom) hG (castForm D.size_eq_N0 hG A))) := by
  rw [← pairOnEquiv_symm_currentPair (D := D) hG hX, fieldConfig_cast]
  rfl

omit [NeZero N] in
/-- The transforms of the trivial gauge field, on the lattice and on a set of the torus. -/
theorem supportGauge_one_apply {n : ℕ} [NeZero n] {S : SeqDom} {h : n = SequenceAverages.N0 S} {X : Finset (Site n)} {X' : Set (Tor (ellT S.L S.mT))}
    (hX : fineSet S X' = Site.cast h '' (X : Set (Site n))) (w : Site n → GLN) (b : bondsIn X) :
    supportGauge (restrictSupport S (fineSet S X') (fun _ _ => (1 : GLN))) (fun x => w (x.cast h.symm)) (bondsInEquivOfEq hX b) = (1 : Config N n).gauge w b.1.1 b.1.2 := by
  rw [supportGauge, one_value]
  refine Eq.trans ?_ (Config.cast_apply_cast h ((1 : Config N n).gauge w) b.1.1 b.1.2)
  rw [Config.cast_gauge, Config.cast_one]
  rfl

variable [CompactSpace G.carrier] {Φ : StepFrame C G} {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- **The pairs of the transforms of a small field** lie in the class of the second family, over the transforms of the gauge field `1`, and in the spaces of the
regular terms. -/
theorem StepWorld.eventually_openOver (𝒲 : StepWorld Φ) {j : ℕ} (hj : j ≤ C.k) (hj1 : 1 ≤ j) (hRf : ∀ i (hi : i ≤ C.k), 1 ≤ i → i < j → Φ.IsRFamily hi (Rf i hi))
    (F : Finset (C.pi j hj).Idx) :
    ∀ᶠ A in 𝓝 (0 : Fin 4 → Site C.size → G.lieCSubmodule Φ.c.hG), ∀ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) →
      (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ ((fieldConfig (C.spacing 0) Φ.c.hG A).gauge w), (1 : Config N C.size).gauge w) ∈ torusOver Φ.D₀ hj (Φ.openOver Rf j) F ∧
        PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ ((fieldConfig (C.spacing 0) Φ.c.hG A).gauge w) ∈ Φ.Sp.regularPairs Φ.c j hj F := by
  have hs := 𝒲.numbers.P_eq
  have h2 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have h3 : 2 * (27 + Φ.D₀.toSeqDom.L) * Φ.D₀.toSeqDom.L ^ Φ.Q₀.mc ≤ Φ.D₀.toSeqDom.L ^ Φ.D₀.toSeqDom.mM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  obtain ⟨X', hX'⟩ : ∃ X' : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT)), X' = C.toTorus ((C.pi j hj).unionSites F) := ⟨_, rfl⟩
  have hX : fineSet Φ.D₀.toSeqDom X' = Site.cast Φ.D₀.size_eq_N0 '' ((C.pi j hj).unionSites F : Set (Site C.size)) := hX' ▸ Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites F)
  have hz : Tendsto (castForm (G := G) Φ.D₀.size_eq_N0 Φ.c.hG) (𝓝 0) (𝓝 0) := (continuous_castForm Φ.D₀.size_eq_N0 Φ.c.hG).tendsto 0
  have ha : aC Φ.D₀.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) := congrArg _ (DomainSeq.a0_toSeqDom (D := Φ.D₀))
  have k1 := eventually_fieldPair_rep G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good Φ.D₀.toSeqDom Φ.Q₀ 𝒲.L_eq hs h2 h3 hj 𝒲.ᾱ₀_pos 𝒲.ᾱ₁_pos X'
  have k2 := ((𝒲.classes.openClassData hj hRf).isPairClass j le_rfl).eventually_fieldPair Φ.c.hG
    (𝒲.classes.orbitOver_subset hj hRf X' (𝒲.classes.trivial_over j hj X')).1
  filter_upwards [hz.eventually k1, hz.eventually k2] with A h4 h5 w hw
  have h6 := 𝒲.classes.openOver_gauge hj hRf (show (_, _) ∈ Φ.openOver Rf j X' from ⟨h5, h4⟩) (w := fun x => w (x.cast Φ.D₀.size_eq_N0.symm)) fun x => hw _
  have e : PairOn.ofCurrent (C.spacing 0) Φ.c.hG ((C.pi j hj).unionSites F) ((fieldConfig (C.spacing 0) Φ.c.hG A).gauge w) =
      (pairOnEquiv hX).symm (gaugePair Φ.D₀.toSeqDom (fun x => w (x.cast Φ.D₀.size_eq_N0.symm)) (fieldPair (S := Φ.D₀.toSeqDom) Φ.c.hG X' (liftForm (S := Φ.D₀.toSeqDom) Φ.c.hG (castForm Φ.D₀.size_eq_N0 Φ.c.hG A)))) := by
    rw [PairOn.ofCurrent_gauge_of_mem_carrier _ Φ.c.hG _ hw, Equiv.eq_symm_apply, pairOnEquiv_gauge hX]
    exact congrArg _ ((Equiv.eq_symm_apply _).1 (ha ▸ ofCurrent_fieldConfig Φ.D₀ Φ.c.hG hX A))
  rw [e]
  constructor
  · exact (mem_torusOver_iff hX' hX (supportGauge_one_apply hX w)).2 h6
  · subst hX'
    rw [𝒲.regularPairs_eq j hj hj1 F]
    obtain ⟨A', h7⟩ := h6.2
    exact (exists_mem_pairSpace_of_upstream G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good 𝒲.L_half 𝒲.one_le_hL 𝒲.pairGrid).choose_spec.2 Φ.Pd Φ.D₀ 𝒲.L_eq 𝒲.numbers.P_eq
      (by have := 𝒲.block_le; rwa [← 𝒲.numbers.mc_eq] at this) 𝒲.ᾱ₀_pos.le 𝒲.ᾱ₁_pos (𝒲.pair_le₀.trans (min_le_right _ _)) (𝒲.pair_le₁.trans (min_le_right _ _)) Φ.c.hr 𝒲.pair_exp _
      ⟨_, A', h7⟩

/-- **The terms of a density of the class are defined along the minimal configurations** `W(B)` for the data `B` in a ball. -/
theorem StepWorld.exists_readsFamily (𝒲 : StepWorld Φ) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) (ℓ : ϱ.Index) {Q : PairSetting Φ.c.hG C.seqDom} {m : ℕ} {hm : m ≤ C.k}
    (ch : ZoneChart C.seqDom Q Set.univ m hm) :
    ∃ ρ : ℝ, 0 < ρ ∧ (ϱ.term ℓ).ReadsFamily Φ.c Φ.Sp (fun j hj => torusOver Φ.D₀ hj (Φ.openOver Rf j)) (torusMinimiser ch) (Metric.ball 0 ρ) := by
  have hr : 0 < Q.P.C_d * cubeEps C.seqDom Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have hle := fun j : Fin n => (ϱ.term ℓ).label.succ_le_k j
  have E1 : ∀ᶠ A in 𝓝 (0 : Fin 4 → Site C.size → G.lieCSubmodule Φ.c.hG), ∀ j : Fin n, ∀ X ∈ domains (C.pi (j + 1) (hle j)).num,
      (∀ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) →
        (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ ((fieldConfig (C.spacing 0) Φ.c.hG A).gauge w), (1 : Config N C.size).gauge w) ∈ torusOver Φ.D₀ (hle j) (Φ.openOver Rf (j + 1)) X ∧
          PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ ((fieldConfig (C.spacing 0) Φ.c.hG A).gauge w) ∈ Φ.Sp.regularPairs Φ.c (j + 1) (hle j) X) ∧
        PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldConfig (C.spacing 0) Φ.c.hG A) ∈ ((ϱ.term ℓ).rFamily j).domain X :=
    eventually_all.2 fun j => (eventually_all_finset _).2 fun X hX =>
      (𝒲.eventually_openOver (hle j) (Nat.succ_pos _) (fun i hi h1 h2 => h.rFamilies i hi h1 (h2.le.trans j.isLt)) X).and
        (((h.isDensity.term ℓ).rTerm_open j X hX).eventually_fieldConfig (((h.isDensity.term ℓ).rTerm j).trivial_mem X hX) Φ.c.hG _ _)
  have hc := (zoneHK_analyticAt ch (B := 0) (by rw [norm_zero]; exact hr)).continuousAt
  have hz : Tendsto (castForm (G := G) C.size_eq_N0.symm Φ.c.hG) (𝓝 0) (𝓝 0) := (continuous_castForm C.size_eq_N0.symm Φ.c.hG).tendsto 0
  have E2 := hc.eventually (by rw [zoneHK_zero ch]; exact hz.eventually E1)
  obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff_ball.1 E2
  refine ⟨min ρ (Q.P.C_d * cubeEps C.seqDom Q), lt_min hρ hr, ?_⟩
  have ha : aC C.seqDom = ((C.spacing 0 : ℝ) : ℂ) := congrArg _ (DomainSeq.a0_toSeqDom (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)))
  have hB : ∀ B ∈ Metric.ball (0 : LBond (zoneT C.seqDom Q Set.univ m hm) → G.lieCSubmodule Φ.c.hG) (min ρ (Q.P.C_d * cubeEps C.seqDom Q)), ‖B‖ < Q.P.C_d * cubeEps C.seqDom Q :=
    fun B hB => (mem_ball_zero_iff.1 hB).trans_le (min_le_right _ _)
  have hW : ∀ B ∈ Metric.ball (0 : LBond (zoneT C.seqDom Q Set.univ m hm) → G.lieCSubmodule Φ.c.hG) (min ρ (Q.P.C_d * cubeEps C.seqDom Q)),
      torusMinimiser ch B = fieldConfig (C.spacing 0) Φ.c.hG (castForm C.size_eq_N0.symm Φ.c.hG (zoneHK ch B)) := fun B hB' => by
    rw [← fieldConfig_cast, ← ha]
    exact congrArg (fun U : Config N _ => U.cast C.size_eq_N0.symm) (zoneE_eq ch (hB B hB'))
  have H' := fun B (hB' : B ∈ Metric.ball (0 : LBond (zoneT C.seqDom Q Set.univ m hm) → G.lieCSubmodule Φ.c.hG) (min ρ (Q.P.C_d * cubeEps C.seqDom Q))) => H B (Metric.ball_subset_ball (min_le_left _ (Q.P.C_d * cubeEps C.seqDom Q)) hB')
  exact
    { mem_complexified := fun B hB' μ x => by rw [hW B hB']; exact fieldConfig_mem_complexified _ _ _ μ x
      analytic := fun B hB' μ x => ((analyticAt_fieldConfig ((C.spacing 0 : ℝ) : ℂ) Φ.c.hG _ μ x).comp ((analyticAt_castForm C.size_eq_N0.symm Φ.c.hG _).comp (zoneHK_analyticAt ch (hB B hB')))).congr
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hB') fun B' h' => (congrArg (fun U : Config N C.size => ((U μ x : GLN) : Mat)) (hW B' h')).symm)
      mem_regular := fun B hB' w hw j X hX => by rw [hW B hB']; exact ((H' B hB' j X hX).1 w hw).2
      mem_derived := fun B hB' w hw j X hX => by rw [hW B hB']; exact ⟨_, ((H' B hB' j X hX).1 w hw).1⟩
      families := fun j X hX φ ⟨L, hL, hO⟩ => ⟨(1 : Config N C.size).gauge 1, fun w hw => by
        have h1 := ((H' (L w) (hO hw) j X hX).1 1 fun _ => G.carrier.one_mem).1
        rw [gauge_one_eq, ← hW _ (hO hw)] at h1
        rw [hL]
        exact h1⟩
      mem_rTerm := fun B hB' j _ X hX => by rw [hW B hB']; exact (H' B hB' j X hX).2 }

end CoreLean.WilsonLoop
