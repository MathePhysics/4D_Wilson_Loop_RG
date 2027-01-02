module

public import CoreLean.WilsonLoop.Core.ChainOnDomains
public import CoreLean.WilsonLoop.Core.ComparisonMap
public import CoreLean.WilsonLoop.Core.GaugedMoveAverage
public import CoreLean.WilsonLoop.Core.StageBondRow
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance
public import CoreLean.WilsonLoop.Core.SmoothMoveExcess

/-!
# The plain chain and decay in a link

Core, `def:plain-chain`, `lem:chain-far`. Dropping the component data leaves
the three localised sequences unchanged. The comparison uses the weighted
distance of the new sequence, even for a link of a finer sequence.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkFamilies SequenceIndex RetainedVariational AverageHolo GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R']

namespace DomainSeq

variable (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')
  {r : ℝ} [CompactSpace G.carrier]

/-- The regular data of a plain link, with outer averages taken at the preceding
real configuration (Core, `def:plain-chain`). -/
def plainCentre (hr : G.IsLogRadius r) (U V W : GField G S.size) (ρ B : ℝ) :
    MinimiserCentre G S where
  data := D.realLinkData hr (Data.averages hr U) V
  field := W
  radius := ρ
  bound := B

/-- A link with the averages of the argument on the inner bonds and no chain field. -/
def plainLink (hG : G.LieInput) (Y : Finset (Site S.size)) (Z : MinimiserCentre G S)
    (U V : Config N S.size) : Config N S.size :=
  D.linkMinimiser D' hG Y Z (S.complexAverages U) 0 V

/-- At the real centre the plain link gives its regular minimiser. -/
theorem plainLink_centre {hr : G.IsLogRadius r} {hG : G.LieInput} {Y : Finset (Site S.size)}
    {U V W : GField G S.size} {ρ B a₀ a₁ : ℝ}
    (hZ : D'.IsRegularCentre hr hG Y a₀ a₁ (D.plainCentre hr U V W ρ B))
    (hU : D'.AveragesAgree hr Y U) (hV : D'.AveragesAgree hr Y V) :
    D.plainLink D' hG Y (D.plainCentre hr U V W ρ B) U.toConfig V.toConfig = W.toConfig := by
  refine linkMinimiser_zero (W := Data.averages hr U) hZ.isBase rfl hV.outer ?_
  intro i hi b hb hbY _
  exact Scales.complexAverages_toConfig_apply (hU i hi b hb hbY)

end DomainSeq

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} [CompactSpace G.carrier]
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
  (Y : ℓ.ChainDomains) (Z : ℓ.ChainCentre G) (U : Config N C.size)

/-- The first plain configuration. The sequence is the new sequence of this operation. -/
def plainFirst : Config N C.size :=
  let D := h𝒳.chainNewSeq hL
  let W := (C.pi n ℓ.ord_le).unionSites Y.Y₃
  D.plainLink (h𝒳.newSeqOn 𝔟 hL W) 𝔟.hG (W ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
    (D.plainCentre 𝔟.hr Z.base Z.base Z.field₃ Z.radius Z.bound) U U

/-- The second plain configuration on the outer part of the cut sequence. -/
def plainSecond : Config N C.size :=
  let D := outerSeq[h𝒳, hL, 𝔟]
  let W := (C.pi n ℓ.ord_le).unionSites Y.Y₂
  D.plainLink (h𝒳.outerSeqOn 𝔟 hL W) 𝔟.hG (W ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))
    (D.plainCentre 𝔟.hr Z.base Z.field₃ Z.field₂ Z.radius Z.bound) U
    (h𝒳.plainFirst hL 𝔟 Y Z U)

/-- The third plain configuration on the localised sequence of the label. -/
def plainThird : Config N C.size :=
  ℓ.toDomainSeq.plainLink (ℓ.labelSeqOn 𝔟 Y.Y₁) 𝔟.hG (Y.Y₁ ∩ ℓ.linkSupport)
    (ℓ.toDomainSeq.plainCentre 𝔟.hr Z.base Z.field₂ Z.field₁ Z.radius Z.bound) U
    (h𝒳.plainSecond hL 𝔟 Y Z U)

end Label.AreSmallOld

namespace IsComparisonMap

variable {D : DomainSeq S e he R} {D₀ : DomainSeq S e' he' R'}
  {W : Finset (Site S.size)} {V : GField G S.size} {δ C C' s : ℝ}
  {U : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size}
  {H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size}
  {w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
    Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The recursion of `lem:chain-far` for one link. The rows at the inner bonds
agree off the treated set. At the remaining bonds the rate is that of the
incoming data. Any lower bound for the distance to the set may be used. -/
theorem relative_of_row_decay (hG : G.LieInput) (h : IsComparisonMap D W V δ C C' s U H w)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hs₀ : 0 ≤ s) (hs : (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256)
    {b₁ b₂ : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hD : ∀ i, D.Ω i ⊆ D₀.Ω i) {T : Finset (Site S.size)}
    {γ A : ℝ} (hγ : 0 ≤ γ) (hγδ : γ ≤ δ) (hA : 0 ≤ A)
    (hrow : ∀ c : LBond D.toSeqDom, ∀ t : ℝ,
      (∀ v ∈ T, t ≤ D₀.siteDist ((S.cells c.scale c.2.1).centre (D.lbondSite c)) v) →
        ‖b₂ c - b₁ c‖ ≤ A * Real.exp (-(γ * t)))
    {d : Site S.size → ℝ} (hd : ∀ x ∈ W, ∀ v ∈ T, d x ≤ D₀.siteDist x v) :
    D.IsSmoothLayerMove G W (U b₁)
      (fun x ↦ 20 * ((1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
        (A * Real.exp γ * Real.exp (-(γ / 2 * d x)))))))
      (DomainSeq.relativeForm S W (H b₁) (H b₂) (w b₁))
      (fun x ↦ w b₂ x * (w b₁ x)⁻¹) (U b₂) := by
  refine h.relative hG hδ hC hC' hRM hr1 hs₀ hs hb₁ hb₂
    (κ := fun x ↦ A * Real.exp γ * Real.exp (-(γ / 2 * d x))) (fun _ _ ↦ by positivity) ?_
  intro x hx c
  let y := SmallFieldBlocks.bc D.toDomSeq x
  let z := (S.cells c.scale c.2.1).centre (D.lbondSite c)
  have he : ∀ v ∈ T, d x - 2 - D.siteDist y z ≤ D₀.siteDist z v := by
    intro v hv
    have e := (hd x hx v hv).trans (D₀.siteDist_triangle x z v)
    have e' := (DomainSeq.siteDist_le_of_Ω_subset hD x z).trans (D.siteDist_triangle x y z)
    have hy : D.siteDist x y ≤ 2 := D.siteDist_bc_le x
    linarith only [e, e', hy]
  refine (hrow c (max ((d x - 2 - D.siteDist y z) / 2) 0) ?_).trans ?_
  · intro v hv
    have e := he v hv
    have e₀ := D₀.siteDist_nonneg z v
    exact max_le (by linarith only [e, e₀]) e₀
  · rw [mul_assoc A, ← Real.exp_add, mul_assoc A, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    have e := mul_le_mul_of_nonneg_left
      (le_max_left ((d x - 2 - D.siteDist y z) / 2) 0) hγ
    have e' := mul_le_mul_of_nonneg_right hγδ (D.siteDist_nonneg y z)
    change _ ≤ γ + -(γ / 2 * d x) + δ / 2 * D.siteDist y z
    linarith only [e, e']

omit [NeZero N] in
/-- Holomorphy of the relative move on the common chart of the two links. -/
theorem relative_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : IsComparisonMap D W V δ C C' s U H w)
    {b₁ b₂ : E → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {p : E}
    (ha₁ : AnalyticAt ℂ b₁ p) (ha₂ : AnalyticAt ℂ b₂ p)
    (hb₁ : b₁ p ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ p ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hs : ∀ μ, ∀ x ∈ W, S.spacing 0 * ‖H (b₂ p) μ x‖ + S.spacing 0 * ‖H (b₁ p) μ x‖ ≤ 1 / 16)
    (x : Site S.size) :
    (∀ μ, AnalyticAt ℂ (fun q ↦ DomainSeq.relativeForm S W (H (b₁ q)) (H (b₂ q))
      (w (b₁ q)) μ x) p) ∧ AnalyticAt ℂ (fun q ↦
      ((w (b₂ q) x * (w (b₁ q) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) p := by
  have hw₁ (z) := (h.analyticAt_gauge _ hb₁ z).comp ha₁
  refine ⟨fun μ ↦ DomainSeq.analyticAt_relativeForm (H₁ := H ∘ b₁) (H₂ := H ∘ b₂)
    (w₁ := w ∘ b₁) (fun i y ↦ (h.analyticAt_form _ hb₁ i y).comp ha₁)
    (fun i y ↦ (h.analyticAt_form _ hb₂ i y).comp ha₂) hw₁ hs μ x, ?_⟩
  have hw : AnalyticAt ℂ (fun q ↦ (w (b₁ q) x : Matrix (Fin N) (Fin N) ℂ)) p := hw₁ x
  exact ((h.analyticAt_gauge _ hb₂ x).comp ha₂).mul hw.val_units_inv

omit [NeZero N] in
/-- The relative field and transformation are real at real data. -/
theorem relative_real (hG : G.LieInput) (h : IsComparisonMap D W V δ C C' s U H w)
    {b₁ b₂ : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hb₁ : b₁ ∈ rowPolydisc G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydisc G (LBond D.toSeqDom) s)
    (hs : ∀ μ, ∀ x ∈ W, S.spacing 0 * ‖H b₂ μ x‖ + S.spacing 0 * ‖H b₁ μ x‖ ≤ 1 / 16) :
    (∀ μ x, DomainSeq.relativeForm S W (H b₁) (H b₂) (w b₁) μ x ∈ G.lie) ∧
    ∀ x, w b₂ x * (w b₁ x)⁻¹ ∈ G.carrier :=
  ⟨DomainSeq.relativeForm_mem_lie hG (h.form_mem _ hb₁) (h.form_mem _ hb₂)
    (h.gauge_mem _ hb₁) hs, fun x ↦ G.carrier.mul_mem (h.gauge_mem _ hb₂ x)
      (G.carrier.inv_mem (h.gauge_mem _ hb₁ x))⟩

end IsComparisonMap

open LatticePaths

omit [NeZero R] [NeZero N] in
/-- Passing from the plain configuration to its frame in `eq:chain-far`.
The first differences are taken at the plain frame. -/
theorem DomainSeq.IsSmoothLayerMove.relative_to_plain {D : DomainSeq S e he R}
    {Y : Finset (Site S.size)} {V W U : Config N S.size} {H : Form1 N S.size}
    {k w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : Site S.size → ℝ}
    (h : D.IsSmoothLayerMove G Y V t H w U) (hv : EqOnBondsIn Y V (W.gauge k))
    {M : ℝ} (hM : 0 ≤ M) (hk : ∀ x ∈ Y, ∀ A, ‖Ad (k x)⁻¹ A‖ ≤ M * ‖A‖) :
    EqOnBondsIn Y U ((expMul (S.spacing 0 : ℂ) (AdF1 (fun x ↦ (k x)⁻¹) H) W).gauge (w * k)) ∧
    ∀ x, (∀ ν, (ν, x) ∈ bondsIn Y) →
      unitNorm W (AdF1 (fun z ↦ (k z)⁻¹) H) (D.spacingAt x) x ≤ 2 * (M * t x) := by
  constructor
  · have e : ∀ A : Form1 N S.size, expMul (S.spacing 0 : ℂ) A W =
        moveC W ((S.spacing 0 : ℂ) • A) := by
      intro A
      funext μ x
      rw [expMul, moveC, Pi.smul_apply, Pi.smul_apply, smul_smul]
    rw [e, ← Config.gauge_gauge, ← DomainSeq.moveC_gauge_smul_adF1, adF1_adF1_inv]
    exact fun b hb ↦ (h.toIsFormMove.congr hv (fun _ _ ↦ rfl)).eq_gauge_moveC b hb
  · exact fun x hx ↦ h.unitNorm_AdF1_inv_le hx (fun ν ↦ hv _ (hx ν)) hM
      (hk _ (mem_bondsIn.1 (hx 0)).1)

/-- Outer row of a link. The two exponentials arise from the field of this
link and the relative move of its predecessor. The factors at the two ends
include both transformations. -/
theorem norm_outerRow {ι : Type*} {V W W' : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {c : ι} {X Y : Matrix (Fin N) (Fin N) ℂ}
    {v w : (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : ℝ}
    (h₁ : ‖((W c * (V c)⁻¹).val) - 1‖ ≤ 1 / 2)
    (h₂ : ‖((W' c * (V c)⁻¹).val) - 1‖ ≤ 1 / 2)
    (hW : ‖(W c).val‖ * ‖((W c)⁻¹).val‖ ≤ 2)
    (hX : ‖X‖ ≤ t) (hY : ‖Y‖ ≤ t) (hv : ‖v.val - 1‖ ≤ t) (hw : ‖w.val - 1‖ ≤ t)
    (ht : t ≤ 1 / 4)
    (he : W' c = expU (Complex.I • X) * expU (Complex.I • Y) * (v * W c * w⁻¹)) :
    ‖layerRows W' V c - layerRows W V c‖ ≤ 576 * t := by
  have ht₀ := (norm_nonneg _).trans hX
  have ha := Units.norm_mul_mul_inv_mul_inv_sub_one_le (by norm_num : (1 : ℝ) ≤ 2) hW hv hw ht
  have hsub : ‖(W' c * (W c)⁻¹).val - 1‖ ≤ 24 * t := by
    rw [he, mul_assoc (_ * _), Units.val_mul, Units.val_mul]
    refine (norm_mul_mul_sub_one_le
      (norm_expU_I_smul_sub_one_le_two_mul (hX.trans (by linarith only [ht])))
      (norm_expU_I_smul_sub_one_le_two_mul (hY.trans (by linarith only [ht]))) ha).trans ?_
    have e : (1 + 2 * t) * (1 + 2 * t) * (1 + 4 * 2 * t) - 1 ≤ 24 * t := by
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht),
        mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht), ht₀]
    exact le_trans (by gcongr) e
  have hnorm : ‖(W c * (V c)⁻¹).val‖ ≤ 2 :=
    (norm_le_one_add_of_norm_sub_one_le norm_one.le h₁).trans (by norm_num)
  have e : (W' c * (V c)⁻¹).val - (W c * (V c)⁻¹).val =
      ((W' c * (W c)⁻¹).val - 1) * (W c * (V c)⁻¹).val := by
    rw [sub_mul, one_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel_left]
  rw [layerRows, layerRows, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (RelativeAverage.LogM_lip h₂ h₁).trans ?_
  rw [e]
  exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hsub hnorm (norm_nonneg _) (by positivity))) (by norm_num : (0 : ℝ) ≤ 12)).trans_eq
    (by ring)

/-- The outer bonds in the recursion of `lem:chain-far`. The two block
hypotheses concern respectively the change from the preceding plain
configuration and the chain field over the preceding configuration.
The constants are independent of the layer and the two configurations. -/
theorem exists_norm_outerRow_sub [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ₁ ρ₂ K : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) {i : ℕ} {hi : i ≤ S.k}
      {b : Fin 4 × Site (S.cellNum i)} {U₁ U₂ : GField G S.size}
      {A₁ A₂ H F : Form1 N S.size} {P W : Config N S.size}
      {k₁ k₂ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : ℝ},
      0 ≤ t → t ≤ ρ₁ → t ≤ ρ₂ → t ≤ 1 / 16 →
      IsComplexMoveOn G ρ₁ t (S.spacing i) (S.bondCells hi b) U₁ A₁ F k₁ P →
      EqOnBondsIn (S.bondCells hi b) W ((moveC P ((S.spacing 0 : ℂ) • F)).gauge w) →
      IsComplexMoveOn G ρ₂ t (S.spacing i) (S.bondCells hi b) U₂ A₂ H k₂ W →
      let x := (S.cells i hi).centre b.2
      let y := (S.cells i hi).centre (b.2 + unit _ b.1)
      let g := D.moveGauge H W
      (∀ u ∈ ({g, w} : Set (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)),
        u x ∈ G.complexified ⊔ G.carrier ∧ (∀ Z, ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) ∧
        ‖(u x).val - 1‖ ≤ t ∧ ‖(u y).val - 1‖ ≤ t) →
      ∀ {ι : Type*} {V B B' : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c : ι},
      B c = S.complexAverage i hi P b.1 b.2 →
      B' c = S.complexAverage i hi (D.gaugedMove H W) b.1 b.2 →
      ‖(B c).val‖ * ‖((B c)⁻¹).val‖ ≤ 2 →
      ‖(B c * (V c)⁻¹).val - 1‖ ≤ 1 / 2 → ‖(B' c * (V c)⁻¹).val - 1‖ ≤ 1 / 2 →
      ‖layerRows B' V c - layerRows B V c‖ ≤ K * t := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, hp⟩ := exists_complexAverage_formMove_eq hG L
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, hw⟩ := DomainSeq.exists_complexAverage_gaugedMove_eq hG L
  let M := 4 + 2 * C₁ + C₂
  have hM : 0 < M := by unfold M; positivity
  refine ⟨ρ₁, ρ₂, 576 * M, hρ₁, hρ₂, by positivity, ?_⟩
  intro S hL hm e he R _ D i hi b U₁ U₂ A₁ A₂ H F P W k₁ k₂ w t ht ht₁ ht₂ ht₃ hP heq hW
    x y g hu ι V B B' c hB hB' hnorm h₁ h₂
  by_cases hmt : M * t ≤ 1 / 4
  swap
  · rw [layerRows, layerRows, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (RelativeAverage.LogM_lip h₂ h₁).trans ?_
    have hn := norm_sub_le_norm_sub_add_norm_sub (B' c * (V c)⁻¹).val 1 (B c * (V c)⁻¹).val
    rw [norm_sub_rev (1 : Matrix (Fin N) (Fin N) ℂ)] at hn
    linarith only [hn, h₁, h₂, hmt]
  obtain ⟨hg, hgA, hgx, hgy⟩ := hu g (by simp)
  obtain ⟨hw', hwA, hwx, hwy⟩ := hu w (by simp)
  obtain ⟨X, -, hX, eqX⟩ := hw hL hm D ht ht₂ hW hg hgA
  obtain ⟨Y, -, hY, eqY⟩ := hp hL hm ht ht₁ hP heq hw' hwA
  have hmul {a b : (Matrix (Fin N) (Fin N) ℂ)ˣ} (ha : ‖a.val - 1‖ ≤ t)
      (hb : ‖b.val - 1‖ ≤ t) : ‖(a * b).val - 1‖ ≤ M * t := by
    have h₀ := norm_mul_mul_sub_one_le ha hb (show ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 by simp)
    rw [mul_one] at h₀
    refine h₀.trans ?_
    unfold M
    nlinarith only [ht, mul_nonneg ht (sub_nonneg.mpr ht₃), mul_nonneg hC₁.le ht,
      mul_nonneg hC₂.le ht]
  rw [mul_assoc]
  refine norm_outerRow (X := X) (Y := Ad (g x) Y) h₁ h₂ hnorm
    (hX.trans (mul_le_mul_of_nonneg_right (by unfold M; linarith only [hC₁]) ht))
    ((hgA Y).trans ?_) (hmul hgx hwx) (hmul hgy hwy) hmt ?_
  · unfold M
    linarith only [hY, mul_nonneg hC₂.le ht, ht]
  · rw [hB', eqX, hB, ← Ad_smul, ← expU_conj]
    simp only [Config.gauge, eqY, x, y, g]
    group
    rfl

end CoreLean.WilsonLoop

end
