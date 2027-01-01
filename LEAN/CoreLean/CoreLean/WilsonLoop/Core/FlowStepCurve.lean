module

public import CoreLean.WilsonLoop.Core.FlowStepDatum
public import CoreLean.WilsonLoop.Core.FlowStepLift
public import CoreLean.WilsonLoop.Core.FlowSteps
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeInputs

/-!
# The datum of a step of the collar flow

Core, `lem:collar-flow`, `eq:flow-datum`.  The data `𝖣_{s+σ}`, transformed at the points of the blocks
by `e^{-iσν'}` and by `g`, are the curve whose constraint field was differentiated in
`exists_hasDerivAt_constraintField_step`.  The derivative of the constraint field of this curve at
`σ = 0` is therefore the datum of the form `δ_s`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.layerData_cast`: the averages on the two lattices.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasDerivAt_dataConstraint_step`: the derivative of the
  constraint field of the data of a step.

## References

* Core `lem:collar-flow`, `eq:flow-datum`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  RetainedVariational RetainedGauge Blocks SmallFieldBlocks BlockFormDirichlet

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- The averages of a configuration on the lattice of the operators are the averages on the lattice of
the scales. -/
theorem layerData_cast (D : DomainSeq S e he R) (U : Config N S.size) (c : LBond D.toSeqDom) :
    layerData D.toSeqDom (U.cast D.size_eq_N0) c = (S.complexAverages U).toLayer D c := by
  have h₁ : (S.complexAverages U).toLayer D c = S.complexAverage c.scale c.2.1 U c.1.2.2
      (D.lbondSite c) :=
    congrFun (congrFun (Scales.complexAverages_of_le U c.2.1) c.1.2.2) (D.lbondSite c)
  have h₂ : (D.lbondSite c).cast (Scales.cellNum_eq_nn c.2.1) = crd D.toSeqDom c.scale c.1.2.1 :=
    Site.cast_cast_symm (Scales.cellNum_eq_nn c.2.1) _
  rw [h₁]
  exact (congrArg (averaged D.toSeqDom (U.cast D.size_eq_N0) c.scale c.1.2.2) h₂).symm

/-- The value at the first end of a bond of a layer of a function which is constant on the blocks. -/
theorem cellGauge_bondStart {α : Type*} (D : DomainSeq S e he R) (w : Site S.size → α)
    (c : LBond D.toSeqDom) :
    D.cellGauge w ((bondStart c).cast D.size_eq_N0.symm) =
      w ((bondStart c).cast D.size_eq_N0.symm) := by
  have h : (bondStart c).cast D.size_eq_N0.symm =
      (S.cells c.scale c.2.1).centre (D.lbondSite c) := by
    have h₁ : bondStart c =
        ((S.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0 := by
      have h₂ := D.ef_eq_emb (((S.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0)
      rw [Site.cast_cast, Site.cast_rfl] at h₂
      have h₃ : bondStart c = crd D.toSeqDom 0
          (S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c))) :=
        (congrArg (crd D.toSeqDom 0) (D.emb_centre_lbondSite c)).symm
      rw [h₃, ← h₂]
      exact GridMaps.crd_ef0 _
    rw [h₁, Site.cast_cast, Site.cast_rfl]
  rw [h]
  exact D.cellGauge_centre_of_notMem w c.2.1 (D.mem_layerBonds.1 (D.mem_layerBonds_lbondSite c)).2.1

/-- The value at the second end of a bond of a layer of a function which is constant on the blocks. -/
theorem cellGauge_bondEnd {α : Type*} (D : DomainSeq S e he R) (w : Site S.size → α)
    (c : LBond D.toSeqDom) :
    D.cellGauge w ((bondEnd c).cast D.size_eq_N0.symm) = w ((bondEnd c).cast D.size_eq_N0.symm) := by
  have h : (bondEnd c).cast D.size_eq_N0.symm =
      (S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2) := by
    have h₁ : bondEnd c = ((S.cells c.scale c.2.1).centre
        (D.lbondSite c + unit _ c.1.2.2)).cast D.size_eq_N0 := by
      have h₂ := D.ef_eq_emb (((S.cells c.scale c.2.1).centre
        (D.lbondSite c + unit _ c.1.2.2)).cast D.size_eq_N0)
      have h₃ : S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
          D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 :=
        (Scales.emb_centre_add_unit c.2.1 _ _).trans (congrArg (· + _) (D.emb_centre_lbondSite c))
      rw [Site.cast_cast, Site.cast_rfl] at h₂
      have h₄ : bondEnd c = crd D.toSeqDom 0
          (S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2))) :=
        (congrArg (crd D.toSeqDom 0) h₃).symm
      rw [h₄, ← h₂]
      exact GridMaps.crd_ef0 _
    rw [h₁, Site.cast_cast, Site.cast_rfl]
  rw [h]
  exact D.cellGauge_centre_of_notMem w c.2.1 (D.mem_layerBonds.1 (D.mem_layerBonds_lbondSite c)).2.2

/-- **The transform of data by a function which is constant on the blocks**, at a bond of a layer, is the
transform by the values of the function at the ends of the bond. -/
theorem toLayer_gauge_cellGauge_eq (D : DomainSeq S e he R) (V : ComplexData N S)
    (g : Site S.size → (Mat)ˣ) (c : LBond D.toSeqDom) :
    (V.gauge (D.cellGauge g)).toLayer D c = g ((bondStart c).cast D.size_eq_N0.symm) *
      V.toLayer D c * (g ((bondEnd c).cast D.size_eq_N0.symm))⁻¹ := by
  rw [ComplexData.toLayer_gauge_apply, ← D.cellGauge_bondStart g c, ← D.cellGauge_bondEnd g c]
  rfl

/-- The averages at a bond of a layer in `W` read the configuration on the bonds of `W`. -/
theorem toLayer_complexAverages_congr (D : DomainSeq S e he R) {W : Finset (Site S.size)}
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.HasCollar W) {U U' : Config N S.size}
    (h : EqOnBondsIn W U U') {c : LBond D.toSeqDom}
    (hc : c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W)) :
    (S.complexAverages U).toLayer D c = (S.complexAverages U').toLayer D c := by
  have hcW := Scales.mem_bondsWithin.1 (mem_retainedLayerBonds_toTorus_iff.1 hc)
  have hcells : S.bondCells c.2.1 (c.1.2.2, D.lbondSite c) ⊆ W :=
    hW.containsLayerBlocks hRM c.scale c.2.1 (c.1.2.2, D.lbondSite c) (D.mem_layerBonds_lbondSite c)
      hcW.1 hcW.2
  have h₁ (U : Config N S.size) : (S.complexAverages U).toLayer D c =
      S.complexAverage c.scale c.2.1 U c.1.2.2 (D.lbondSite c) :=
    congrFun (congrFun (Scales.complexAverages_of_le U c.2.1) c.1.2.2) (D.lbondSite c)
  rw [h₁ U, h₁ U']
  exact Scales.complexAverage_congr (b := (c.1.2.2, D.lbondSite c))
    fun d hd ↦ h d (bondsIn_mono hcells hd)

end DomainSeq

/-- `e^{i(s+σ)a₀A}W₀` is the move of `e^{isa₀A}W₀` by `σa₀A`. -/
theorem expMul_add_smul {n : ℕ} (a : ℂ) (s σ : ℂ) (A : Form1 N n) (W : Config N n) (μ : Fin 4)
    (x : Site n) : expMul a ((s + σ) • A) W μ x =
      expU (Complex.I • (a • (σ • A μ x))) * expMul a (s • A) W μ x := by
  have h : (Complex.I * a) • ((s + σ) • A) μ x =
      Complex.I • (a • (σ • A μ x)) + (Complex.I * a) • (s • A) μ x := by
    simp only [Pi.smul_apply]
    module
  have hc : Commute (Complex.I • (a • (σ • A μ x))) ((Complex.I * a) • (s • A) μ x) := by
    simp only [Pi.smul_apply]
    exact (((((Commute.refl (A μ x)).smul_left σ).smul_left a).smul_left Complex.I).smul_right
      s).smul_right (Complex.I * a)
  change expU ((Complex.I * a) • ((s + σ) • A) μ x) * W μ x =
    expU (Complex.I • (a • (σ • A μ x))) * (expU ((Complex.I * a) • (s • A) μ x) * W μ x)
  rw [h, expU_add_of_commute hc, mul_assoc]

namespace LocalisedSetting

variable [NeZero N]

/-- **The datum of a step for the actual data** (Core, `eq:flow-datum`): there is a number `c₀ > 0`, which
depends on the block size and `G` only, with the following property.  Let `U` be a reference field with
a constant `t ≤ c₀`, let `W = e^{ia₀A}U` and `e^{isa₀𝒜}W₀ = e^{ia₀A₂}U` on the bonds of `Y'` with forms
which are at most `c₀` in the unit of the spacing, and let the averages of `W` be the data `𝖣_s`
transformed by `g`.  Let `V` be data at which the constraint field is holomorphic and which are the
averages of `W` on the bonds of the layers in `Y'`.  Transform the data `𝖣_{s+σ}` at the points of the
blocks by `e^{-iσν'}` with `ν' = Ad_g⁻¹ν`, `ν = -∂Λ_W𝒜`.  Then the constraint field of `g`-transforms of
these data has the derivative `Q(W)𝒜 + 𝔏_V(E + R)` at `σ = 0`. -/
theorem exists_hasDerivAt_dataConstraint_step (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 2 ≤ S.mT →
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e'),
      (𝔖.D'.reblock e₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ c₀ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {A A₂ : Form1 N S.size} {W : Config N S.size} {I : FlowArgument N S} {s : ℂ}
        {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC ∧ A₂ b.1 b.2 ∈ G.lieC) →
      (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ c₀ ∧ 𝔖.D'.spacingAt x * ‖A₂ μ x‖ ≤ c₀) →
      EqOnBondsIn 𝔖.Y (𝔖.cutConfig (U.extend 1).toConfig A) W →
      EqOnBondsIn 𝔖.Y (𝔖.cutConfig (U.extend 1).toConfig A₂)
        (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        S.complexAverages W i b.1 b.2 = ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) i b.1 b.2) →
      ∀ {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      AnalyticAt ℂ (constraintPair V) (0, 0) →
      (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        V c = (S.complexAverages W).toLayer (𝔖.D'.reblock e₁ he₁) c) →
      ∀ {υ : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ σ x, υ σ x = expU (σ • (-Complex.I) • Ad (g x)⁻¹
        (-moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          (I.move.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)))) →
      ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        HasDerivAt (fun σ : ℂ ↦ 𝔖.dataConstraint he₁
            (((I.dataAt (s + σ)).gauge (𝔖.D'.cellGauge (υ σ))).gauge (𝔖.D'.cellGauge g))
            ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) c)
          (Qseq (𝔖.D'.reblock e₁ he₁).toSeqDom (fun _ ↦ True)
              (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
              ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
              (I.move.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) c +
            dataDeriv V (fun b ↦ 𝔖.layerExponent he₁ I b +
              flowRemainder (𝔖.D'.reblock e₁ he₁).toSeqDom
                ((𝔖.cutConfig (U.extend 1).toConfig A₂).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
                ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
                (fun z ↦ g (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm))
                (I.move.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
                (I.move.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (𝔖.layerExponent he₁ I) s b) 0 c) 0 := by
  obtain ⟨c₁, hc₁, hstep⟩ := exists_hasDerivAt_constraintField_step (N := N) G hG hL
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨c₁ / (L : ℝ) ^ 2, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hmT hRM hcol e₁ he₁ hwide t ht htc U hU A A₂ W I s g hlie hsize hAW
    hA₂W hav V hpair hV υ hυ c hc
  subst hSL
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hc₁L : c₁ / (S.L : ℝ) ^ 2 ≤ c₁ := div_le_self hc₁.le (one_le_pow₀ hL₁)
  have hc₂ : (S.L : ℝ) ^ 2 * (c₁ / (S.L : ℝ) ^ 2) = c₁ := by field_simp
  have hn := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  have hRM₁ : 2 * S.L ≤ (R' * S.L ^ (e' - e₁)) * S.L ^ e₁ :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hcol₁ : (𝔖.D'.reblock e₁ he₁).HasCollar 𝔖.Y := hcol
  -- the truncated forms
  obtain ⟨T, hT⟩ : ∃ T : Form1 N S.size → Form1 N (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom),
    T = fun B ↦ Form1.cast hn (fun (μ : Fin 4) (z : Site S.size) ↦
      if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then B μ z else 0) := ⟨_, rfl⟩
  have hcut (B : Form1 N S.size) : (𝔖.cutConfig (U.extend 1).toConfig B).cast hn =
      AverageHolo.moveC ((U.extend 1).toConfig.cast hn)
        (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T B) := by
    rw [hT]; exact 𝔖.cutConfig_cast_eq (he₁ := he₁) rfl hn (U.extend 1).toConfig B
  have hTval (B : Form1 N S.size) (μ : Fin 4) (x : Site S.size) :
      T B μ (x.cast hn) = if x ∈ 𝔖.Y ∧ x + unit S.size μ ∈ 𝔖.Y then B μ x else 0 := by
    rw [hT]; exact Form1.cast_apply_cast hn _ μ x
  have hTl (B : Form1 N S.size) (hB : ∀ b ∈ bondsIn 𝔖.Y, B b.1 b.2 ∈ G.lieC) (μ : Fin 4)
      (x : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) : T B μ x ∈ G.lieC := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = x := ⟨x.cast hn.symm, Site.cast_cast_symm hn x⟩
    rw [hTval]
    split_ifs with h
    · exact hB (μ, y) (mem_bondsIn.2 h)
    · exact (G.lieCSubmodule hG).zero_mem
  have hTs (B : Form1 N S.size)
      (hB : ∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖B μ x‖ ≤ c₁ / (S.L : ℝ) ^ 2) (μ : Fin 4)
      (x : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) :
      vectorBlockSpacing (𝔖.D'.reblock e₁ he₁).toSeqDom x * ‖T B μ x‖ ≤ c₁ / (S.L : ℝ) ^ 2 := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = x := ⟨x.cast hn.symm, Site.cast_cast_symm hn x⟩
    rw [hTval, ← DomainSeq.spacingAt_eq_vectorBlockSpacing (D := 𝔖.D'.reblock e₁ he₁) y]
    split_ifs with h
    · exact hB y h.1 μ
    · rw [norm_zero, mul_zero]; positivity
  have hretained (b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom) (hb : criticalRegularConstraintUses _ c b) :
      b ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y) :=
    retained_support_constraint_reads_inside (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) (S.toTorus 𝔖.Y)
      hwide hRM₁ c b hc hb
  -- the averages of the two configurations
  have hdataA {b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom}
      (hb : b ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
      layerData (𝔖.D'.reblock e₁ he₁).toSeqDom ((𝔖.cutConfig (U.extend 1).toConfig A).cast hn) b =
        (S.complexAverages W).toLayer (𝔖.D'.reblock e₁ he₁) b :=
    ((𝔖.D'.reblock e₁ he₁).layerData_cast _ b).trans
      ((𝔖.D'.reblock e₁ he₁).toLayer_complexAverages_congr hRM₁ hcol₁ hAW hb)
  have hdataA₂ {b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom}
      (hb : b ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) (σ : ℂ) :
      layerData (𝔖.D'.reblock e₁ he₁).toSeqDom
          (AverageHolo.moveC ((𝔖.cutConfig (U.extend 1).toConfig A₂).cast hn)
            (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • (σ • I.move.cast hn))) b =
        (S.complexAverages (expMul (S.spacing 0 : ℂ) ((s + σ) • I.move) I.config)).toLayer
          (𝔖.D'.reblock e₁ he₁) b := by
    have h₁ : AverageHolo.moveC ((𝔖.cutConfig (U.extend 1).toConfig A₂).cast hn)
          (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • (σ • I.move.cast hn)) =
        (AverageHolo.moveC (𝔖.cutConfig (U.extend 1).toConfig A₂)
          ((S.spacing 0 : ℂ) • (σ • I.move))).cast hn := by
      have haC : aC (𝔖.D'.reblock e₁ he₁).toSeqDom = (S.spacing 0 : ℂ) := aC_eq (𝔖 := 𝔖) rfl
      rw [haC]
      funext μ x
      obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = x :=
        ⟨x.cast hn.symm, Site.cast_cast_symm hn x⟩
      rw [Config.cast_apply_cast]
      change expU (Complex.I • ((S.spacing 0 : ℂ) • (σ • I.move.cast hn μ (y.cast hn)))) *
        (𝔖.cutConfig (U.extend 1).toConfig A₂).cast hn μ (y.cast hn) = _
      rw [Config.cast_apply_cast, Form1.cast_apply_cast]
      rfl
    rw [h₁, (𝔖.D'.reblock e₁ he₁).layerData_cast]
    refine (𝔖.D'.reblock e₁ he₁).toLayer_complexAverages_congr hRM₁ hcol₁ (fun d hd ↦ ?_) hb
    rw [expMul_add_smul, ← hA₂W d hd]
    rfl
  have hdat (σ : ℂ) (b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom) :
      (I.dataAt (s + σ)).toLayer (𝔖.D'.reblock e₁ he₁) b =
        expU ((s + σ) • Complex.I • 𝔖.layerExponent he₁ I b) *
          (S.complexAverages (expMul (S.spacing 0 : ℂ) ((s + σ) • I.move) I.config)).toLayer
            (𝔖.D'.reblock e₁ he₁) b := rfl
  have hgauge (V : ComplexData N S) (u : Site S.size → (Mat)ˣ)
      (b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom) :
      (V.gauge (𝔖.D'.cellGauge u)).toLayer (𝔖.D'.reblock e₁ he₁) b =
        u ((bondStart b).cast hn.symm) * V.toLayer (𝔖.D'.reblock e₁ he₁) b *
          (u ((bondEnd b).cast hn.symm))⁻¹ :=
    (𝔖.D'.reblock e₁ he₁).toLayer_gauge_cellGauge_eq V u b
  have hbase {b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom}
      (hb : b ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
      ((I.dataAt s).gauge (𝔖.D'.cellGauge g)).toLayer (𝔖.D'.reblock e₁ he₁) b =
        (S.complexAverages W).toLayer (𝔖.D'.reblock e₁ he₁) b :=
    (hav b.scale b.2.1 (b.1.2.2, (𝔖.D'.reblock e₁ he₁).lbondSite b)
      ((𝔖.D'.reblock e₁ he₁).mem_layerBonds_lbondSite b)
      (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hb)).symm
  -- the datum on the lattice of the operators
  have hc₀ : 0 < c₁ / (S.L : ℝ) ^ 2 := by positivity
  have hmain := hstep (𝔖.D'.reblock e₁ he₁).toSeqDom rfl hmT hRM₁
    (Site.cast hn '' (𝔖.Y : Set (Site S.size))) (Site.cast hn '' (𝔖.X : Set (Site S.size)))
    ((𝔖.D'.reblock e₁ he₁).supportCollar_iff.2 hcol₁)
    (Set.image_mono (Finset.coe_subset.2 𝔖.Y_subset_X)) ((U.extend 1).toConfig.cast hn)
    ((LatticeKappa.isGField_cast hn).2 (U.extend 1).isGField_toConfig) t (c₁ / (S.L : ℝ) ^ 2) ht hc₀
    ((mul_le_mul_of_nonneg_left htc (by positivity)).trans_eq hc₂)
    ((mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ two_ne_zero) hc₀.le).trans_eq hc₂)
    (hU.retainedBaseFieldBounds ht he₁) (T A) (T A₂) (hTl A fun b hb ↦ (hlie b hb).1)
    (hTl A₂ fun b hb ↦ (hlie b hb).2) (hTs A fun x hx μ ↦ (hsize x hx μ).1)
    (hTs A₂ fun x hx μ ↦ (hsize x hx μ).2) (fun z ↦ g (z.cast hn.symm)) (I.move.cast hn)
    (𝔖.layerExponent he₁ I) s c V hpair
  rw [← hcut A, ← hcut A₂] at hmain
  have hfinal := hmain
    (fun b hb ↦ (hV b (hretained b hb)).trans (hdataA (hretained b hb)).symm)
    (fun b hb ↦ by
      have h₁ := hdataA₂ (hretained b hb) 0
      rw [zero_smul, smul_zero, RelativeAverage.moveC_zero] at h₁
      have h₂ := hdat 0 b
      rw [add_zero] at h₁ h₂
      rw [hdataA (hretained b hb), ← hbase (hretained b hb), hgauge, h₂, h₁])
  refine hfinal.congr_of_eventuallyEq (.of_forall fun σ ↦ ?_)
  refine (constraintField_congr_of_uses _ fun b hb ↦ ?_).trans
    (constraintField_congr_right_of_uses _ fun b hb ↦
      (hbase (hretained b hb)).trans (hV b (hretained b hb)).symm)
  rw [hgauge, hgauge, hdat, ← hdataA₂ (hretained b hb) σ, flowCurve, hυ, hυ, Site.cast_cast_symm,
    Site.cast_cast_symm]
  have hconj (u : (Mat)ˣ) (X : Mat) : u * expU (σ • (-Complex.I) • Ad u⁻¹ X) =
      expU (σ • (-Complex.I) • X) * u := by
    have h : σ • (-Complex.I) • Ad u⁻¹ X = Ad u⁻¹ (σ • (-Complex.I) • X) := by
      rw [Ad_smul, Ad_smul]
    rw [h, RelativeAverage.expU_Ad, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have h₁ := hconj (g ((bondStart b).cast hn.symm))
    (-moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
      ((𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (I.move.cast hn) (bondStart b))
  have h₂ := hconj (g ((bondEnd b).cast hn.symm))
    (-moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
      ((𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (I.move.cast hn) (bondEnd b))
  rw [← h₁, ← h₂, mul_inv_rev]
  simp only [mul_assoc]

end LocalisedSetting

end CoreLean.WilsonLoop
