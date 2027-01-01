module

public import CoreLean.WilsonLoop.Core.FamilyGridCovariance
public import CoreLean.WilsonLoop.Core.NearChartCauchy
public import CoreLean.WilsonLoop.Core.NearRegular
public import CoreLean.WilsonLoop.Core.SmallRegular
public import CoreLean.WilsonLoop.Proof.FrameFirstFamily

/-!
# The second family at the small fields — Core `def:derived-terms`, `lem:cell-energy`

The families of Core `def:derived-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`) are regular
along classes of pairs with their gauge fields. This file reads them near the trivial pair, over the
gauge field `1`:

* in the chart `(A, J) ↦ (e^{iaA}, J)` the terms are analytic, with the first derivative `0`
  (`RegularFamily.IsRegularAlong.isNearRegular`);
* a family of a frame with a reference coefficient (Core `def:reference-coefficient`) is regular at
  the small fields (`StepFrame.exists_isSmallRegular_of_isCoefficient`), which is what Core
  `lem:cell-energy` needs.

The classes enter through the pairs of a size `ρ` over the gauge field `1` only. The holomorphy, the
bound and the gauge invariance at the fields `e^{ia₀𝐀}` with a radius which does not depend on the
torus come from the family of old terms of the coefficient (`field_term_facts`), and the covariance
from the regularity along the classes.

## Main definitions

* `invariantPairs G E 𝔒`: the pairs over the gauge field `1` at which the family is gauge invariant.

## Main statements

* `exists_hasRealFieldBounds_oldFamily`: a family of old terms is regular at the small fields.
* `RegularFamily.IsRegularAlong.isNearRegular`, `RegularFamily.IsRegularAlong.isInvariant`: the
  second family in the chart, and its invariance.
* `StepFrame.exists_isSmallRegular_of_isCoefficient`: the second family of a frame.

## References

* Core `def:derived-terms`, `def:reference-coefficient`, `prop:space-stability`(ii),
  `prop:near-derivatives`, `lem:cell-energy`; Supplement `lem:cell-identity`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Pointwise Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The pairs near the trivial one over the gauge field `1` -/

/-- The transport of the trivial configuration along a symmetry of the lattice is trivial. -/
@[simp]
theorem LatticeSymm.moveConfig_one {n : ℕ} [NeZero n] (h : LatticeSymm n) :
    h.moveConfig (1 : Config N n) = 1 := by
  funext μ x
  simp [LatticeSymm.moveConfig]

section Chart

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {E : RegularFamily N π c} {𝔒 : PairSetsOver N π}
  {E₀ κ : ℝ}

/-- The chart at a field and a second entry with values in `𝔤` is real. -/
theorem isReal_nearChart_realField (hG : G.LieInput) (a : ℝ) (X : Finset (Site n))
    (v : (Fin 4 × Site n) ⊕ (Fin 4 × Site n) → GaugeGroup.LieSpace hG) :
    (nearChart hG (a : ℂ) X (realField hG _ v)).IsReal G := fun b ↦ by
  refine ⟨?_, GaugeGroup.LieSpace.val_mem (v (.inr b.1))⟩
  change expU ((Complex.I * (a : ℂ)) • GaugeGroup.LieSpace.val (v (.inl b.1))) ∈ G.carrier
  rw [mul_smul]
  exact expU_mem_of_lie (G.smul_mem_lie (GaugeGroup.LieSpace.val_mem _) a)

/-- **A family which is regular along classes of pairs is regular in the chart at the trivial pair**
(Core `def:derived-terms`(i), (ii)), if the classes contain the pairs near the trivial one over the
gauge field `1`. The first derivative vanishes, since it is invariant under the constant gauge
transformations and `𝔤` is simple. -/
theorem RegularFamily.IsRegularAlong.isNearRegular (hE : E.IsRegularAlong G 𝔒 E₀ κ)
    (hsimple : G.IsSimple) {hG : G.LieInput} {a : ℝ}
    (hD : ∀ X ∈ Cubes.domains π.num, ∀ᶠ v in 𝓝 (0 : NearForms n hG),
      (nearChart hG (a : ℂ) (π.unionSites X) v, 1) ∈ 𝔒 X) :
    E.IsNearRegular hG (a : ℂ) := by
  have han : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
      AnalyticAt ℂ (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0 :=
    fun X hX z hz ↦ (hE.holomorphicAlong X hX z hz 1).analyticOnNhd_nearChart hG a 0
      (mem_interior_iff_mem_nhds.2 (hD X hX))
  refine ⟨han, fun X hX z hz ↦ ?_⟩
  refine fderiv_eq_zero_of_adInvariant hsimple (han X hX z hz).differentiableAt fun w ↦ ?_
  have ht : Tendsto (realField hG ((Fin 4 × Site n) ⊕ (Fin 4 × Site n)))
      (𝓝 0) (𝓝 0) := (realField hG _).continuous.tendsto' 0 0 (map_zero _)
  have hw : Tendsto (adField hG ((Fin 4 × Site n) ⊕ (Fin 4 × Site n)) w)
      (𝓝 0) (𝓝 0) := (adField hG _ w).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually (hD X hX), hw.eventually (ht.eventually (hD X hX))] with v hv hv'
  rw [nearChart_adField] at hv' ⊢
  exact hE.gauge_invariant X hX z hz _ ⟨1, hv⟩ (isReal_nearChart_realField hG a _ v) _
    (fun _ ↦ w.2) ⟨1, hv'⟩

end Chart

/-! ### The sets of pairs on which the family is invariant -/

section Invariant

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {E : RegularFamily N π c} {𝔒 : PairSetsOver N π}
  {E₀ κ : ℝ}

/-- The pairs over the gauge field `1` at which a family is invariant under all gauge
transformations with values in `G`; no condition is made at the sets of cubes which are not
domains. -/
def invariantPairs (G : GaugeGroup N) (E : RegularFamily N π c) (𝔒 : PairSetsOver N π) :
    PairSets N π := fun X ↦
  {q | X ∈ Cubes.domains π.num → (q, 1) ∈ 𝔒 X ∧ ∀ z ∈ c.pointsIn (π.unionSites X),
    ∀ w : Site n → Matˣ, (∀ x, w x ∈ G.carrier) → E X (q.gauge w) z = E X q z}

/-- **A family which is regular along classes of pairs is invariant on the pairs over the gauge
field `1`** (Core `def:derived-terms`(v), (vi)) at which it is gauge invariant. -/
theorem RegularFamily.IsRegularAlong.isInvariant (hE : E.IsRegularAlong G 𝔒 E₀ κ) :
    E.IsInvariant G (invariantPairs G E 𝔒) where
  gauge_invariant X hX z hz q hq _ := (hq hX).2 z hz
  translationCovariant X hX hXs u z hz z' hz' q hq hq' := by
    have hu : u +ᵥ X ∈ Cubes.domains π.num :=
      LatticeSymm.image_translation_site u X ▸ Cubes.image_site_mem_domains (.translation u) hX
    exact hE.translationCovariant X hX hXs u z hz z' hz' q 1 (hq hX).1
      (by rw [LatticeSymm.moveConfig_one]; exact (hq' hu).1)
  permutationCovariant σ X hX z hz z' hz' q hq hqr hq' :=
    hE.permutationCovariant σ X hX z hz z' hz' q 1 (hq hX).1 hqr
      (by
        rw [LatticeSymm.moveConfig_one]
        exact (hq' (Cubes.image_site_mem_domains _ hX)).1)

end Invariant

/-- **The pairs of the small fields lie in a set which contains the pairs near the trivial one**:
the current of `e^{iaA}` tends to `0` with `A`. -/
theorem eventually_ofCurrent_expMul_mem {n : ℕ} [NeZero n] (hG : G.LieInput) (a : ℂ)
    {X : Finset (Site n)} {D : Set (PairOn N X)}
    (hD : ∀ᶠ v in 𝓝 (0 : NearForms n hG), nearChart hG a X v ∈ D) :
    ∀ᶠ A in 𝓝 (0 : Form1 N n), (∀ μ x, A μ x ∈ G.lieC) →
      PairOn.ofCurrent a hG X (expMul a A 1) ∈ D := by
  have hW : ∀ μ x, AnalyticAt ℂ (fun A : Form1 N n ↦ (expMul a A 1 μ x : Mat)) 0 :=
    expMul_family_analyticAt a (fun _ ↦ 1) (fun A ↦ A) (fun _ _ ↦ analyticAt_const) fun μ x ↦
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) μ)).analyticAt _
  have hJ := (analyticAt_current a hG hW).continuousAt
  have h0 : current a hG (expMul a (0 : Form1 N n) 1) = 0 := by
    have h1 : expMul a (0 : Form1 N n) 1 = 1 := by
      funext μ x
      refine Units.ext ?_
      simp [expMul]
    rw [h1]
    simp
  have ht : Tendsto (fun A : Form1 N n ↦ toNearForms hG (A, current a hG (expMul a A 1)))
      (𝓝 0) (𝓝 0) := by
    have h := ((toNearForms hG).continuous.continuousAt (x := ((0 : Form1 N n), (0 : Form1 N n))))
    have h2 : Tendsto (fun A : Form1 N n ↦ (A, current a hG (expMul a A 1))) (𝓝 0)
        (𝓝 ((0 : Form1 N n), (0 : Form1 N n))) := tendsto_id.prodMk_nhds (by
      have := hJ.tendsto
      rwa [h0] at this)
    have h3 := h.tendsto.comp h2
    rwa [← Prod.zero_eq_mk, map_zero] at h3
  filter_upwards [ht.eventually hD] with A hA hAl
  have hm := PairOn.memComplexified_ofCurrent (a := a) (X := X) hG
    (expMul_mem_complexified (a := a) hG (W := 1) (fun _ _ ↦ G.complexified.one_mem) hAl)
  rw [nearChart_toNearForms hG a (fun b _ ↦ hAl b.1 b.2) (fun b hb ↦ (hm ⟨b, hb⟩).2)] at hA
  refine (congrArg (· ∈ D) ?_).mp hA
  unfold nearPair PairOn.ofCurrent PairOn.ofConfig
  congr 1
  funext b
  simp [expMul]

/-! ### The old terms at the small fields -/

variable [NeZero N]

/-- **A family of old terms is regular at the small fields** (Core `prop:near-derivatives`, the
function of the field; `prop:space-stability`(ii)): there are numbers `a, c > 0`, which depend on
`P₀` only, such that the terms of a family with any constants `α₀, α₁ > 0` and `E₀, κ` are
holomorphic and bounded by `E₀ e^{−κ d(X)}` at the fields with `‖𝐀‖_X ≤ c min{α₀, α₁, a}`, and take
at the transforms of the pair of such a field with values in `𝔤` by the gauge transformations with
values in `G` the value at the pair. -/
theorem exists_hasRealFieldBounds_oldFamily (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ →
    ∀ T : OldFamily Q j α₀ α₁ E₀ κ,
      HasRealFieldBounds Q hj T.E (c * min (min α₀ α₁) a) E₀ κ ∧
      ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y),
        ∀ A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG,
        (∀ μ x, (A μ x : Mat) ∈ G.lie) → xNorm hG X j Q.βd A ≤ c * min (min α₀ α₁) a →
        ∀ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) →
          T.E X (gaugePair S w (fieldPair hG X (liftForm hG A))) (levelPoint S j y) =
            fieldTerm hG T.E X (levelPoint S j y) A := by
  obtain ⟨a, c, ha, hc, H⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a, c, ha, hc, fun S Q hSL hSame hϱ hM j hj α₀ α₁ E₀ κ hα₀ hα₁ T ↦ ?_⟩
  have h₀ : min α₀ a ≤ α₀ := min_le_left _ _
  have h₁ : min α₁ a ≤ α₁ := min_le_left _ _
  have hmin : min (min α₀ a) (min α₁ a) = min (min α₀ α₁) a := (inf_inf_distrib_right α₀ α₁ a).symm
  have key := fun y (X : Set (Tor (ellT S.L S.mT))) (hX : X ∈ polDomains S hj (levelPoint S j y))
      (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)
      (hA : xNorm hG X j Q.βd A ≤ c * min (min α₀ α₁) a) ↦
    have hX := (mem_polDomains S hj _ X).1 hX
    H S Q hSL hSame hϱ hM hj (lt_min hα₀ ha) (lt_min hα₁ ha) (min_le_right _ _) (min_le_right _ _)
      (T.mono h₀ h₁) X hX.1 (levelPoint S j y) ⟨levelPoint_mem_lattice S hj y, hX.2⟩ A
      (fieldBounds_of_xNormF S (hA.trans_eq (by rw [hmin])))
  have hgauge : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y),
      ∀ A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG,
      (∀ μ x, (A μ x : Mat) ∈ G.lie) → xNorm hG X j Q.βd A ≤ c * min (min α₀ α₁) a →
      ∀ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) →
        T.E X (gaugePair S w (fieldPair hG X (liftForm hG A))) (levelPoint S j y) =
          fieldTerm hG T.E X (levelPoint S j y) A := fun y X hX A hAl hA w hw ↦ by
    have hX' := (mem_polDomains S hj _ X).1 hX
    have hr := currentPair_real hG X
      (expMul_mem_carrier' (U := fun _ _ ↦ 1) (fun _ _ ↦ G.carrier.one_mem) (H := liftForm hG A)
        hAl)
    exact T.gauge_inv X hX'.1 _ ⟨levelPoint_mem_lattice S hj y, hX'.2⟩ _ (key y X hX A hA).1.1
      hr.1 hr.2 w hw
  exact ⟨⟨fun y X hX A hA ↦ (key y X hX A hA).2.1, fun y X hX A hA ↦ (key y X hX A hA).2.2.1,
    fun y X hX A A' hAl hA _ w hw hp ↦ (congrArg (T.E X · (levelPoint S j y)) hp).trans
      (hgauge y X hX A hAl hA w hw)⟩, hgauge⟩

/-! ### The second family of a frame -/

omit [NeZero N] in
/-- Every field on the fine lattice of a cube system with values in `𝔤^c` is that of a field of
upstream, which depends on it continuously and vanishes with it. -/
theorem CubeSystem.exists_ofLiftForm_eq (C : CubeSystem) (hG : G.LieInput) :
    ∃ L : Form1 N C.size → Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG,
      Tendsto L (𝓝 0) (𝓝 0) ∧
      (∀ A : Form1 N C.size, (∀ μ x, A μ x ∈ G.lieC) → C.ofLiftForm (L A) = A) ∧
      ∀ A : Form1 N C.size, (∀ μ x, A μ x ∈ G.lie) → ∀ μ y, (L A μ y : Mat) ∈ G.lie := by
  refine ⟨fun A μ y ↦ lieCProj hG (A μ (y.cast C.size_eq_N0.symm)),
    Continuous.tendsto' (by fun_prop) _ _ (by funext μ y; simp), fun A hA ↦ ?_,
    fun A hA μ y ↦ (lieCProj_coe hG (G.lie_subset_lieC (hA μ _))).symm ▸ hA μ _⟩
  funext μ x
  rw [CubeSystem.ofLiftForm, Form1.cast_apply_eq]
  refine (lieCProj_coe hG (hA μ _)).trans ?_
  rw [Site.cast_cast_symm]

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **A family of the second kind of a frame is regular at the small fields** (Core
`def:derived-terms`, `lem:cell-energy`): there are numbers `a, c > 0`, which depend on `P₀` only,
such that a family `E` of a frame with a reference coefficient (`def:reference-coefficient`) which
is regular along classes `𝔒` of pairs with their gauge fields has the radius `c min{ᾱ₀, ᾱ₁, a}`, if
the classes contain the pairs near the trivial one over the gauge field `1`.  The holomorphy, the
bound and the gauge invariance at the small fields are those of the family of old terms of the
coefficient; the covariance under the translations and permutations is that of the classes. -/
theorem StepFrame.exists_isSmallRegular_of_isCoefficient (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (Φ : StepFrame C G), C.L = R₀.L →
      Φ.Pd.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} {hj : j + 1 ≤ C.k}
      {E : (i : ℕ) → (hi : i ≤ C.k) → RegularFamily N (C.pi i hi) (C.cells i hi)}
      {𝔒 : PairSetsOver N (C.pi (j + 1) hj)} {E₀ E₀' κ β : ℝ},
      0 < Φ.c.ᾱ₀ → 0 < Φ.c.ᾱ₁ → Φ.IsCoefficient E E₀ β (j + 1) hj →
      (E (j + 1) hj).IsRegularAlong G 𝔒 E₀' κ →
      (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num, ∀ᶠ v in 𝓝 (0 : NearForms C.size hG),
        (nearChart hG (C.spacing 0 : ℂ) ((C.pi (j + 1) hj).unionSites X) v, 1) ∈ 𝔒 X) →
      (E (j + 1) hj).IsSmallRegular Φ.Pd (c * min (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) a) E₀ Φ.c.κ := by
  obtain ⟨a, c, ha, hc, H⟩ := exists_hasRealFieldBounds_oldFamily hG G.isClosed_mats
    G.isConnected_carrier R₀ P₀ hP₀
  refine ⟨a, c, ha, hc, fun {C} Φ hCL hP hL j hj E 𝔒 E₀ E₀' κ β hα₀ hα₁ hc' hE hD ↦ ?_⟩
  obtain ⟨T, hT, -⟩ := hc'
  obtain ⟨⟨han, hle, heq⟩, hg⟩ := H Φ.D₀.toSeqDom Φ.Q₀ hCL hP Φ.Pd.setting.layer_ϱb.ge
    (Φ.Pd.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) hj hα₀ hα₁ T
  rw [hT] at han hle heq hg
  have hlev := fun X q y ↦ toTermFamily_levelPoint Φ.D₀ E hj X q y
  have hf := fun X y ↦ funext fun A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) →
    G.lieCSubmodule hG ↦ hlev X (fieldPair (S := C.seqDom) hG X (liftForm hG A)) y
  refine ⟨⟨fun y X hX A hA ↦ ?_, fun y X hX A hA ↦ ?_, fun y X hX A A' hAl hA hA' w hw hp ↦ ?_⟩,
    _, hE.isInvariant, ?_⟩
  · exact (han y X hX A hA).congr (.of_forall fun A ↦ (congrFun (hf X y) A).symm)
  · exact (congrArg norm (congrFun (hf X y) A)).trans_le (hle y X hX A hA)
  · exact (congrFun (hf X y) A').trans ((heq y X hX A A' hAl hA hA' w hw hp).trans
      (congrFun (hf X y) A).symm)
  -- the small fields
  obtain ⟨L, hL₀, hL₁, hL₂⟩ := C.exists_ofLiftForm_eq hG
  have hr : 0 < c * min (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) a := mul_pos hc (lt_min (lt_min hα₀ hα₁) ha)
  have hx : ∀ X : Finset (C.pi (j + 1) hj).Idx, ∀ᶠ A in 𝓝 (0 : Form1 N C.size),
      xNorm (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites X)) (j + 1) Φ.Pd.βd (L A) <
        c * min (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) a := fun X ↦ hL₀.eventually <|
    eventually_xNorm_lt Φ.Pd.βd_pos.le Φ.Pd.βd_lt_one.le
      (((xNorm_isSupOf hG _ _ _).2 0 0 le_rfl fun _ ↦ by simp).trans_lt hr)
  have hmem : ∀ X : Finset (C.pi (j + 1) hj).Idx, ∀ᶠ A in 𝓝 (0 : Form1 N C.size),
      (∀ μ x, A μ x ∈ G.lieC) → X ∈ Cubes.domains (C.pi (j + 1) hj).num →
        (PairOn.ofCurrent (C.spacing 0 : ℂ) hG ((C.pi (j + 1) hj).unionSites X)
          (expMul (C.spacing 0 : ℂ) A 1), 1) ∈ 𝔒 X := fun X ↦ by
    by_cases hX : X ∈ Cubes.domains (C.pi (j + 1) hj).num
    · exact (eventually_ofCurrent_expMul_mem (D := {q | (q, 1) ∈ 𝔒 X}) hG _ (hD X hX)).mono
        fun A hA hAl _ ↦ hA hAl
    · exact .of_forall fun _ _ h ↦ absurd h hX
  filter_upwards [eventually_all.2 hx, eventually_all.2 hmem] with A hAx hAm hAl X hX
  have hAc := fun μ x ↦ G.lie_subset_lieC (hAl μ x)
  refine ⟨hAm X hAc hX, fun z hz w hw ↦ ?_⟩
  have hy := C.toTorus_unionSites_mem_polDomains (y := (C.levelCellEquiv hj).symm z) hX
    (by rwa [Equiv.apply_symm_apply])
  have hq : (pairOnEquiv (C.fineSet_toTorus _)).symm
      (fieldPair (S := C.seqDom) hG (C.toTorus ((C.pi (j + 1) hj).unionSites X))
        (liftForm hG (L A))) =
      PairOn.ofCurrent (C.spacing 0 : ℂ) hG ((C.pi (j + 1) hj).unionSites X)
        (expMul (C.spacing 0 : ℂ) A 1) :=
    (C.pairOnEquiv_symm_fieldPair _ _).trans (by rw [hL₁ A hAc])
  have hterm := fun q ↦ (congrArg ((E (j + 1) hj).toTermFamily _ q)
    ((C.levelPoint_eq_emb_centre (hj := hj) _).trans (by rw [Equiv.apply_symm_apply]))).trans
      ((E (j + 1) hj).toTermFamily_apply hX z q)
  have h := hg _ _ hy (L A) (fun μ x ↦ ?_) (hAx X).le (fun x ↦ w (x.cast C.size_eq_N0.symm))
    fun x ↦ hw _
  · refine Eq.trans ?_ ((hterm _).symm.trans ((hlev _ _ _).trans (h.trans
      ((congrFun (hf _ _) (L A)).symm.trans ((hterm _).trans
        (congrArg (E (j + 1) hj X · z) hq))))))
    refine congrArg (E (j + 1) hj X · z) ?_
    refine Eq.trans ?_ (pairOnEquiv_symm_gaugePair _ _ _).symm
    exact congrArg₂ PairOn.gauge (funext fun x ↦ by rw [Site.cast_cast_symm]) hq.symm
  · exact hL₂ A hAl μ x

end CoreLean.WilsonLoop

end
