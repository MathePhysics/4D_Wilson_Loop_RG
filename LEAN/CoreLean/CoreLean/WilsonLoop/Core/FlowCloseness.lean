module

public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.FlowFormRotation
public import CoreLean.WilsonLoop.Core.FlowQuotient
public import CoreLean.WilsonLoop.Core.FlowRotatedMove
public import CoreLean.WilsonLoop.Core.FlowStateStep
public import CoreLean.WilsonLoop.Core.LinkCharts

/-!
# The form of a step of the flow is close to the move

In a step of the flow, let `δ_s = 𝓡𝒜 + H₁𝔏(E + R)` be the form of the step for a base with the form `A`, and let `A₂`
be the form of the path of the data.  If `a‖A - A₂‖ ≤ u e^{δd'(x, ·)}` and `‖E‖ ≤ m e^{δd'(x, ·)}`, then at `x ∈ Y'`

  `N(δ_s - 𝒜; x) ≤ C₀(u + (b/a)^β(x)(n^β_𝒜(x) + m))`,

and the first differences of `δ_s - 𝒜` satisfy the Hölder condition at `x` with the same number.  This is the step
inequality which bounds the distance between the form of the flow and that of the path by the factor `(b/a)^β`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_flowForm_sub_bounds`

## References

* Core `lem:collar-flow`, "(ii), the closeness", `eq:flow-majorant`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages
  MultiscaleAverages PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedGauge
  RetainedVariational RetainedUnit RetainedSmallField SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

omit [NeZero N] in
/-- The increment of the first differences reads the form within the distance `1` of the two sites. -/
theorem gradIncrement_congr_form {U : Config N S.size} {c c' : Form1 N S.size} {x z : Site S.size}
    {γ : List (Bond S.size)} (hx : ∀ μ w, dinf x w ≤ 1 → c μ w = c' μ w)
    (hz : ∀ μ w, dinf z w ≤ 1 → c μ w = c' μ w) : gradIncrement U c x z γ = gradIncrement U c' x z γ := by
  have key (y : Site S.size) (hy : ∀ μ w, dinf y w ≤ 1 → c μ w = c' μ w) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U c i y = gradU (S.spacing 0 : ℂ) U c' i y := by
    have h₀ : c i.2 y = c' i.2 y := hy i.2 y ((dinf_self y).trans_le zero_le_one)
    have h₁ : c i.2 (y + unit _ i.1) = c' i.2 (y + unit _ i.1) :=
      hy i.2 _ (by rw [dinf_comm]; exact dinf_add_unit y i.1)
    simp only [gradU, Dfw, h₀, h₁]
  simp only [gradIncrement, key x hx, key z hz]

omit [NeZero N] in
/-- The norm of a sum of two forms in the unit `a`. -/
theorem unitNorm_add_le {U : Config N S.size} {c c' : Form1 N S.size} {a : ℝ} {x : Site S.size} (ha : 0 ≤ a) :
    unitNorm U (c + c') a x ≤ unitNorm U c a x + unitNorm U c' a x := by
  rw [← sub_neg_eq_add, ← unitNorm_neg (c := c')]
  exact unitNorm_sub_le ha

omit [NeZero N] in
/-- The increment of the first differences of a sum of two forms. -/
theorem gradIncrement_add_le {U : Config N S.size} {c c' : Form1 N S.size} {x z : Site S.size}
    {γ : List (Bond S.size)} :
    gradIncrement U (c + c') x z γ ≤ gradIncrement U c x z γ + gradIncrement U c' x z γ := by
  rw [← sub_neg_eq_add, ← gradIncrement_neg (c := c')]
  exact gradIncrement_sub_le

/-- The response to a form is the form on the bonds outside `Y'` (Core, `eq:response-operator`). -/
theorem LocalisedSetting.response_apply_of_notMem [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput}
    {e₁ : ℕ} {he₁ : e₁ ≤ e'} {U W : Config N S.size} {A H : Form1 N S.size} {μ : Fin 4} {x : Site S.size}
    (hx : (μ, x) ∉ bondsIn 𝔖.Y) : 𝔖.response hG he₁ U A W H μ x = H μ x := by
  have hx' : x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 ∉
      bondsOf ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ :=
    fun h ↦ hx (LocalisedSetting.cast_mem_bondsOf_toTorus_iff.1 h)
  rw [LocalisedSetting.response, Form1.cast_apply_eq]
  refine (continuedResponseOperator_apply_of_notMem _ hx').trans ?_
  exact Form1.cast_apply_cast _ _ _ _

/-- The second end of a bond of a layer lies in the block of radius `2` about the first. -/
theorem DomainSeq.dist_ef_bondEnd_le [NeZero R] {D : DomainSeq S e he R} {S₁ : SeqDom} (hS₁ : S₁ = D.toSeqDom)
    (c : LBond S₁) : dist (S₁.ef (bondEnd c)) c.val.2.1 ≤ 2 * sp S₁.L S₁.k c.scale := by
  subst hS₁
  have h₂ : D.toSeqDom.ef (bondEnd c) = D.toSeqDom.bend c.scale c.1.2.1 c.1.2.2 := by
    rw [D.bondEnd_eq c, D.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
    exact (Scales.emb_centre_add_unit c.2.1 _ _).trans (congrArg (· + _) (D.emb_centre_lbondSite c))
  have h₃ := SeqDom.dist_bend (S := D.toSeqDom) c.scale c.1.2.1 c.1.2.2
  have h₄ : 0 < sp D.toSeqDom.L D.toSeqDom.k c.scale := c.ac_pos
  rw [h₂, dist_comm]
  linarith only [h₃, h₄]

/-- **The sites near a site of `Ω'₁`** lie in every set with the collar. -/
theorem DomainSeq.HasCollar.mem_of_dinf_le {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e) {x w : Site S.size} (hx : 1 ≤ D.toDomSeq.sc x)
    (hw : dinf w x ≤ S.L ^ D.toDomSeq.sc x + 2) : w ∈ W := by
  have hL := S.three_le_L
  obtain ⟨j, hj⟩ : ∃ j, D.toDomSeq.sc x = j + 1 := ⟨D.toDomSeq.sc x - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with h₀ | h₀
  · have hxΩ : x ∈ D.Ω 1 := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x 1).2 hx)
    rw [hj, h₀, zero_add, pow_one] at hw
    exact hW w x hxΩ (by omega)
  · have h₁ : 3 ≤ S.L ^ j := hL.trans (Nat.le_self_pow (by omega) S.L)
    have h₂ : dinf w x ≤ (R * S.L ^ e) * S.L ^ j := by
      have h₃ := Nat.mul_le_mul_right (S.L ^ j) hRM
      have h₄ : S.L ^ (j + 1) = S.L * S.L ^ j := pow_succ' _ _
      have h₅ := Nat.mul_le_mul_right (S.L ^ j) hL
      rw [hj, h₄] at hw
      have h₆ : 2 * S.L * S.L ^ j = S.L * S.L ^ j + S.L * S.L ^ j := by ring
      omega
    have h₃ := D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred (x := w) (y := x) (by
      rw [D.toDomSeq_RM, hj, Nat.add_sub_cancel]
      exact_mod_cast h₂)
    exact hW.Ω_one_subset (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff w 1).2 (by omega)))

omit [NeZero N] in
/-- **The datum of the lift from its bounds on the bonds of the layers** (Core, `lem:collar-flow`): the derivative `𝔏`
of the constraint field keeps the bound `m(b/a)²e^{κd'(x, ·)}` up to a constant. -/
theorem LocalisedSetting.ac_mul_norm_dataDeriv_le [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
    {δ κ CD m : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hRM : 4 * S.L ≤ R' * S.L ^ e')
    (hRM₂ : 3 * S.L ^ 2 ≤ R' * S.L ^ e') (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) {e₁ : ℕ} {he₁ : e₁ ≤ e'} {S₁ : SeqDom}
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    {Ω : Set (Tor (ellT S₁.L S₁.mT))} (hwide : S₁.IsWide Ω) {V : LBond S₁ → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {d : LBond S₁ → Matrix (Fin N) (Fin N) ℂ} {x : Site S.size}
    (hdL : ∀ c ∈ retainedLayerBonds S₁ Ω, ∀ (d : LBond S₁ → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
      (∀ b, criticalRegularConstraintUses S₁ c b → ‖d b‖ ≤ m) → ‖dataDeriv V d 0 c‖ ≤ CD * (c.ac⁻¹ * m))
    (hd : ∀ b ∈ retainedLayerBonds S₁ Ω, ∀ v : Site S.size, v.cast hn = initialFine S₁ b →
      ‖d b‖ ≤ m * (𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) ^ 2 * Real.exp (κ * 𝔖.D'.siteDist x v)) :
    ∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
      c.ac * ‖dataDeriv V d 0 c‖ ≤ CD * ((S.L : ℝ) ^ 4 * Real.exp ((4 * δ + 8 * κ) * (S.L : ℝ) ^ 2)) * m *
        (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 * Real.exp (κ * 𝔖.D'.siteDist x z) := by
  intro c hc z hz
  have hL₁' : S₁.L = S.L := by rw [hS₁]; rfl
  have hRMeq : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
    rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
  have hRM' : 4 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by rw [hRMeq, hL₁']; exact hRM
  have hRM₂' : 3 * S₁.L ^ 2 ≤ S₁.R * S₁.L ^ S₁.mM := by rw [hRMeq, hL₁']; exact hRM₂
  have hdF : ∀ v w : Site S.size, S₁.dF (v.cast hn) (w.cast hn) = 𝔖.D'.siteDist v w := by
    subst hS₁
    exact fun v w ↦ DomainSeq.dF_reblock_cast he₁ 𝔖.D' v w
  have hac := c.ac_pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (κ * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hX₀ : 0 < X := by rw [hX]; exact Real.exp_pos _
  have h₁ := hdL c hc d (m * ((S.L : ℝ) ^ 4 * Real.exp ((4 * δ + 8 * κ) * (S.L : ℝ) ^ 2) * (q ^ 2 * X)))
    (by positivity) fun b hb ↦ by
      have hb' : b ∈ retainedLayerBonds S₁ Ω :=
        retained_support_constraint_reads_inside (S := S₁) Ω hwide (by omega) c b hc hb
      obtain ⟨v, hv⟩ : ∃ v : Site S.size, v.cast hn = initialFine S₁ b :=
        ⟨Site.cast hn.symm (initialFine S₁ b), Site.cast_cast_symm _ _⟩
      refine (hd b hb' v hv).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm
      have j₁ : 𝔖.D'.siteDist z v ≤ 8 * (S.L : ℝ) ^ 2 := by
        have j₂ := LBond.dF_initialFine_le (c := c) (z := v.cast hn) hRM' hRM₂' (by
          rw [hv, ef_initialFine]; exact (critical_regular_constraint_use_distance S₁ c b hb).1)
        rwa [← hz, hdF, hL₁'] at j₂
      have j₂ := 𝔖.sq_spacing_ratio_le hδ hlog hlog' z v
      rw [← hq] at j₂
      have j₃ : Real.exp (δ / 2 * 𝔖.D'.siteDist z v) ≤ Real.exp (4 * δ * (S.L : ℝ) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have j₄ := mul_le_mul_of_nonneg_left j₁ (by positivity : 0 ≤ δ / 2)
        linarith only [j₄]
      have j₅ : Real.exp (κ * 𝔖.D'.siteDist x v) ≤ X * Real.exp (8 * κ * (S.L : ℝ) ^ 2) := by
        rw [hX, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have j₆ := 𝔖.D'.siteDist_triangle x z v
        have j₇ := mul_le_mul_of_nonneg_left (j₆.trans (add_le_add le_rfl j₁)) hκ
        linarith only [j₇]
      have j₈ : Real.exp ((4 * δ + 8 * κ) * (S.L : ℝ) ^ 2) =
          Real.exp (4 * δ * (S.L : ℝ) ^ 2) * Real.exp (8 * κ * (S.L : ℝ) ^ 2) := by
        rw [← Real.exp_add, add_mul]
      refine (mul_le_mul (j₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j₃ (by positivity))
        (sq_nonneg q))) j₅ (Real.exp_pos _).le (by positivity)).trans_eq ?_
      rw [j₈]; ring
  refine (mul_le_mul_of_nonneg_left h₁ hac.le).trans_eq ?_
  rw [← hq, ← hX]
  have h₃ : c.ac * (CD * (c.ac⁻¹ * (m * ((S.L : ℝ) ^ 4 * Real.exp ((4 * δ + 8 * κ) * (S.L : ℝ) ^ 2) * (q ^ 2 * X))))) =
      (c.ac * c.ac⁻¹) * (CD * (m * ((S.L : ℝ) ^ 4 * Real.exp ((4 * δ + 8 * κ) * (S.L : ℝ) ^ 2) * (q ^ 2 * X)))) := by
    ring
  rw [h₃, mul_inv_cancel₀ hac.ne']
  ring

/-- **The form of a step is close to the move** (Core, `lem:collar-flow`, "(ii), the closeness").  For the constants
`C` of the operators there is a rate `δ₀ > 0`, and for every rate `δ ≤ δ₀` and every bound `CD` of the derivative `𝔏`
there are numbers `ϱ`, `ϑ > 0`, and `C₀` with the following property.  Under the hypotheses of `exists_flowForm_bounds`,
with `a‖𝒜‖ ≤ ϑ`, with `θ` in `G^c` and equal to `1` off `Ω'₁`, and with the averages of the base equal to
`θe^{isE}M(A₂)θ⁻¹`, let `a‖A - A₂‖ ≤ u e^{δd'(x, ·)}` and `‖E‖ ≤ m e^{δd'(x, ·)}`.  Then `N(δ - 𝒜; x)` is at most
`C₀(u + (b/a)^β(n^β_𝒜(x) + m))`, and the first differences of `δ - 𝒜` satisfy the Hölder condition with the exponent
`β` and this number, for every `β ∈ (0, β_d]`.  The constants do not depend on `β`. -/
theorem LocalisedSetting.exists_flowForm_sub_bounds [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ {CD : ℝ}, 0 ≤ CD → ∃ ϱ ϑ C₀ : ℝ, 0 < ϑ ∧ 0 ≤ C₀ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' → ϱ ≤ (S.L : ℝ) ^ e' →
        ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ n₀ : ℕ} {g : CubeGrid S.size} {Y₀ : Finset (Site S.size)}, n₀ ≤ S.k →
        𝔖.IsRefinement M₁ n₀ g Y₀ → 𝔖.D'.HasCollar 𝔖.Y →
        (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) →
        ∀ {t τ : ℝ}, 0 ≤ t → t ≤ ϑ → 0 ≤ τ → τ ≤ ϑ →
        ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + βd) / 2) τ →
        ∀ {A₂ H : Form1 N S.size} {θ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
          {V : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
          {E : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}, ‖s‖ ≤ 1 →
        (∀ b ∈ bondsIn 𝔖.X, H b.1 b.2 ∈ G.lieC) →
        (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z - A₂ μ z‖ ≤ ϑ) →
        (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖H μ z‖ ≤ ϑ) →
        (∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = z → θ z ∈ G.complexified ∧
          ‖(θ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ∧
          (𝔖.D'.toDomSeq.sc z = 0 → θ z = 1)) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y), ∀ z : Site S.size,
          z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
              initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c →
            ‖E c‖ ≤ ϑ ∧ (E c ≠ 0 → 𝔖.D.spacingAt z ≤ S.L * 𝔖.D'.spacingAt z)) →
        AnalyticAt ℂ (constraintPair V) (0, 0) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          V c = layerData (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
            ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) c) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          layerData (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
              ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) c =
            θ ((bondStart c).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm) *
              (expU (s • Complex.I • E c) * layerData (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
                ((𝔖.cutConfig (U.extend 1).toConfig A₂).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) c) *
              (θ ((bondEnd c).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm))⁻¹) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          ∀ (d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
          (∀ b, criticalRegularConstraintUses (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c b → ‖d b‖ ≤ m) →
          ‖dataDeriv V d 0 c‖ ≤ CD * (c.ac⁻¹ * m)) →
        ∀ x ∈ 𝔖.Y, ∀ β, 0 < β → β ≤ βd → ∀ u m : ℝ, 0 ≤ u → 0 ≤ m →
        (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z - A₂ μ z‖ ≤ u * Real.exp (δ * 𝔖.D'.siteDist x z)) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y), ∀ z : Site S.size,
          z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
              initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c →
            ‖E c‖ ≤ m * Real.exp (δ * 𝔖.D'.siteDist x z)) →
        unitNorm (U.extend 1).toConfig (𝔖.flowForm hG he₁ (U.extend 1).toConfig A A₂ W H V θ E s - H)
            (𝔖.D.spacingAt x) x ≤
          C₀ * (u + (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
            (𝔖.holderUnitNorm δ β (U.extend 1).toConfig H x + m)) ∧
        ∀ z γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
          𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig
              (𝔖.flowForm hG he₁ (U.extend 1).toConfig A A₂ W H V θ E s - H) x z γ ≤
            C₀ * (u + (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
              (𝔖.holderUnitNorm δ β (U.extend 1).toConfig H x + m)) *
              ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
  obtain ⟨δ₁, hδ₁, hresp⟩ := LocalisedSetting.exists_response_bounds (N := N) hG C hβ hβ₁
  have hθ := C.θ_pos
  refine ⟨min 1 (min δ₁ (C.θ / 8)), by positivity, fun δ hδ hδ' CD hCD ↦ ?_⟩
  have hδ₁' : δ ≤ 1 := hδ'.trans (min_le_left _ _)
  have hδθ : 2 * δ ≤ C.θ / 4 := by
    linarith only [hδ'.trans ((min_le_right _ _).trans (min_le_right _ _))]
  obtain ⟨ϱ₁, ϑ₁, CR, hϑ₁, hCR, hresp⟩ := hresp δ hδ (hδ'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ϱ₂, ϑ₂, CH, hϑ₂, hCH, hlift⟩ :=
    LocalisedSetting.exists_lift_bounds (N := N) C hG hβ hβ₁ (2 * δ) (by positivity) hδθ
  obtain ⟨n₁, ϑ₃, K₃, hϑ₃, hK₃, hrem⟩ :=
    LocalisedSetting.exists_norm_rotated_remainder_le (N := N) G hG G.isClosed_mats L hL hδ
  obtain ⟨c₄, C₄, hc₄, hC₄, hkap⟩ := LocalisedSetting.exists_norm_moveGaugeDeriv_rotated_le (N := N) G hL
  obtain ⟨c₅, hc₅, hident⟩ := LocalisedSetting.exists_dataDeriv_gaugedAverageDeriv (N := N) G hG hL
  obtain ⟨r₀, hr₀, hlog₀⟩ := G.exists_lieC_eq_expU_of_near
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑ₁ ϑ₂) (min (ϑ₃ / 2) (min (min c₄ c₅) (min r₀
    (1 / (158720 * (L : ℝ) ^ 2))))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have le₁ : ϑ ≤ ϑ₁ := hϑ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have le₂ : ϑ ≤ ϑ₂ := hϑ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have le₃ : ϑ ≤ ϑ₃ / 2 := hϑ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have le₄ : ϑ ≤ c₄ := hϑ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have le₅ : ϑ ≤ c₅ := hϑ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have le₆ : ϑ ≤ r₀ := hϑ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have le₇ : 158720 * (L : ℝ) ^ 2 * ϑ ≤ 1 := by
    have h₁ : ϑ ≤ 1 / (158720 * (L : ℝ) ^ 2) :=
      hϑ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀' (by positivity)] at h₁
  have le₃' : ϑ ≤ ϑ₃ := by linarith only [le₃, hϑ₃]
  have hL₂ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL₁
  have le₈ : 158720 * ϑ ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right hL₂ hϑ₀.le
    linarith only [h₁, le₇]
  -- the constants
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 535680 * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hΛ₀ : 0 < Λ := by rw [hΛ]; positivity
  obtain ⟨Y₄, hY₄⟩ : ∃ Y₄ : ℝ, Y₄ = (L : ℝ) ^ 4 * Real.exp (8 * δ * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hY₄₀ : 0 < Y₄ := by rw [hY₄]; positivity
  obtain ⟨K₅, hK₅⟩ : ∃ K₅ : ℝ, K₅ = CD * ((L : ℝ) ^ 4 * Real.exp ((4 * δ + 8 * (2 * δ)) * (L : ℝ) ^ 2)) *
      (K₃ + C₄ * (1 + 2 * Y₄)) := ⟨_, rfl⟩
  have hK₅₀ : 0 ≤ K₅ := by rw [hK₅]; positivity
  refine ⟨max (max ϱ₁ ϱ₂) (max n₁ (L ^ 2 + 32 * |Real.log L| / δ)), ϑ, 2 * CR + 2 * CR * Λ + Λ + CH * K₅, hϑ₀,
    by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hϱ he₁ M₁ n₀ g Y₀ hn₀ hr hcol hwide t τ ht htϑ hτ hτϑ U hU A W hW hop
    A₂ H θ V E s hs hHm hA₂ hHϑ hθg hE hpair hV hdata hdL x hx β hβ₀ hβd u m hu hm hun hEm
  subst hSL
  have hϱ₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₂ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₃ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ₄ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  -- the block sizes
  have hlogn : 0 ≤ 32 * |Real.log S.L| / δ := by positivity
  have hLe₂ : S.L ^ 2 ≤ S.L ^ e' := by
    have h₁ : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ e' := by linarith only [hϱ₄, hlogn]
    exact_mod_cast h₁
  have he'₂ : 2 ≤ e' := (Nat.pow_le_pow_iff_right (by omega)).1 hLe₂
  have hLe' : S.L ≤ S.L ^ e' := (Nat.le_self_pow two_ne_zero S.L).trans hLe₂
  have hLe : S.L ≤ S.L ^ e := hLe'.trans (Nat.pow_le_pow_right S.L_pos hee')
  have hRM' : 10 * S.L ≤ R' * S.L ^ e' := Nat.mul_le_mul (by omega) hLe'
  have hRM : S.L ≤ R * S.L ^ e := hLe.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hRM₃ : 3 ≤ R * S.L ^ e := hL.trans hRM
  have hRM₂ : 3 * S.L ^ 2 ≤ R' * S.L ^ e' := Nat.mul_le_mul (by omega) hLe₂
  have hn₁ : n₁ ≤ R' * S.L ^ e' := by
    have h₁ : n₁ ≤ S.L ^ e' := by exact_mod_cast hϱ₃
    exact h₁.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hlogδ : 8 * Real.log S.L ≤ δ / 4 * (S.L : ℝ) ^ e' := by
    have h₁ : 32 * |Real.log S.L| / δ ≤ (S.L : ℝ) ^ e' := by
      linarith only [hϱ₄, (by positivity : 0 ≤ (S.L : ℝ) ^ 2)]
    rw [div_le_iff₀ hδ] at h₁
    linarith only [h₁, le_abs_self (Real.log S.L)]
  have hlog' : 8 * Real.log S.L ≤ δ / 4 * (R' * (S.L : ℝ) ^ e') := by
    refine hlogδ.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ?_) (by positivity))
    exact_mod_cast (by omega : 1 ≤ R')
  have hlog : 8 * Real.log S.L ≤ δ / 4 * (R * (S.L : ℝ) ^ e) := by
    refine hlogδ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ hL₁ hee').trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ R)))
  have hsize : 4 * S.L ^ S.k ≤ S.size := by
    have h₁ : 2 ≤ S.L ^ S.mT := by
      have h₃ : S.L ^ e' ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.L_pos he'
      omega
    calc 4 * S.L ^ S.k = 2 * (2 * S.L ^ S.k) := by ring
      _ ≤ 2 * (S.L ^ S.mT * S.L ^ S.k) := by gcongr
      _ = S.size := by rw [← pow_add]; rfl
  have hGF := (U.extend 1).isGField_toConfig
  have hΩ (z : Site S.size) : (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.ef
      (z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) ∈ S.toTorus 𝔖.Y ↔ z ∈ 𝔖.Y :=
    DomainSeq.ef_cast_mem_toTorus_iff _
  -- the ratio `b/a` and the sources at `x`
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hp₀ : 0 < p := by rw [hp]; positivity
  have hp₁ : p ≤ 1 := by rw [hp]; exact (div_le_one ha).2 (𝔖.spacingAt_le x)
  have hβ1 : β ≤ 1 := hβd.trans hβ₁.le
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p ^ β := ⟨_, rfl⟩
  have hP₀ : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos hp₀ β
  have hP₁ : P ≤ 1 := by rw [hP]; exact Real.rpow_le_one hp₀.le hp₁ hβ₀.le
  have hpP : p ≤ P := by
    have h₁ := Real.rpow_le_rpow_of_exponent_ge' hp₀.le hp₁ hβ₀.le hβ1
    rwa [Real.rpow_one, ← hP] at h₁
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 𝔖.holderUnitNorm δ β (U.extend 1).toConfig H x := ⟨_, rfl⟩
  have hn₀' : 0 ≤ n := hn ▸ LocalisedSetting.holderUnitNorm_nonneg
  have hHy {y : Site S.size} (hy : y ∈ 𝔖.plusSites) :
      unitNorm (U.extend 1).toConfig H (𝔖.D.spacingAt y) y + 𝔖.unitHolder β (U.extend 1).toConfig H y ≤
        n * Real.exp (δ / 2 * 𝔖.D'.siteDist x y) := hn ▸ LocalisedSetting.add_unitHolder_le_holderUnitNorm hy
  have hHn : ∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖H μ z‖ ≤ n * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) := fun z hz μ ↦
    (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans ((le_add_of_nonneg_right
      LocalisedSetting.unitHolder_nonneg).trans (hHy (𝔖.Y_subset_plusSites hz)))
  have hHx : unitNorm (U.extend 1).toConfig H (𝔖.D.spacingAt x) x + 𝔖.unitHolder β (U.extend 1).toConfig H x ≤ n := by
    have h₁ := hHy (𝔖.Y_subset_plusSites hx)
    rwa [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, mul_one] at h₁
  -- the logarithm of `θ` at the point of the block of `x`
  have hyY : bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y := hcol.bc_mem hx
  obtain ⟨g₁, g₂, g₃⟩ := hθg _ hyY (bc_bc _ x)
  obtain ⟨l₀, hl₀c, hl₀p, hθl, hl₀z⟩ : ∃ l₀ ∈ G.lieC, ‖l₀‖ ≤ 2 * ϑ * p ∧
      θ (bc 𝔖.D'.toDomSeq x) = expU (Complex.I • l₀) ∧ (𝔖.D'.toDomSeq.sc x = 0 → l₀ = 0) := by
    by_cases h₀ : 𝔖.D'.toDomSeq.sc x = 0
    · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; positivity, ?_, fun _ ↦ rfl⟩
      rw [g₃ ((sc_bc _ x).trans h₀), smul_zero, expU_zero]
    · have h₁ : ϑ * p ≤ ϑ := mul_le_of_le_one_right hϑ₀.le hp₁
      obtain ⟨y₁, y₂, -⟩ := 𝔖.spacingAt_bc x
      rw [y₁, y₂, ← hp] at g₂
      obtain ⟨l₀, h₂, h₃, h₄⟩ := hlog₀ (ϑ := ϑ * p) (by positivity) (h₁.trans le₆) (Subgroup.mem_sup_left g₁) g₂
      exact ⟨l₀, h₂, h₃.trans_eq (mul_assoc _ _ _).symm, h₄, fun h ↦ absurd h h₀⟩
  have hl₀n := norm_nonneg l₀
  have hl₀P : ‖l₀‖ ≤ p := hl₀p.trans (mul_le_of_le_one_left hp₀.le (by linarith only [le₈, hϑ₀]))
  have hl₀s : 620 * (S.L : ℝ) ^ 2 * ‖l₀‖ ≤ 1 / 128 := by
    have h₁ : ‖l₀‖ ≤ 2 * ϑ := hl₀p.trans (mul_le_of_le_one_right (by positivity) hp₁)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 620 * (S.L : ℝ) ^ 2)
    linarith only [h₂, le₇]
  obtain ⟨l, hl⟩ := hU.exists_interpolation (by linarith only [htϑ, le₈, hϑ₀]) hsize hyY hl₀c
  obtain ⟨K, hK⟩ : ∃ K : Form1 N S.size, K = AdF1 (fun w ↦ expU (Complex.I • l w)) H := ⟨_, rfl⟩
  have hKH : K - H = rotatedSub l H := by rw [hK]; rfl
  -- the datum of the lift
  have hA : ∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z‖ ≤ ϑ := fun z hz μ ↦
    ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans (hW.unitNorm_le z hz)).trans hτϑ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = u + P * (n + m) := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; positivity
  have hPM : P * n ≤ M := by
    have h₁ : 0 ≤ u + P * m := by positivity
    rw [hM]; linarith only [h₁]
  have hpM : u + p * (n + m) ≤ M := by
    have h₁ := mul_le_mul_of_nonneg_right hpP (by positivity : 0 ≤ n + m)
    rw [hM]; linarith only [h₁]
  have hlnM : ‖l₀‖ * n ≤ M := (mul_le_mul_of_nonneg_right (hl₀P.trans hpP) hn₀').trans hPM
  have hlog₁ : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e) :=
    hlog.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity))
  have hlog₁' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e') :=
    hlog'.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity))
  obtain ⟨f, hf⟩ : ∃ f : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ, f = fun b ↦
      E b + flowRemainder (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
        ((𝔖.cutConfig (U.extend 1).toConfig A₂).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
        ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
        (fun z ↦ θ (z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm))
        (H.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (K.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) E s b -
      (moveGaugeDeriv (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((K - H).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (bondStart b) -
        Ad (layerData (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
            ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) b)
          (moveGaugeDeriv (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
            ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
            ((K - H).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (bondEnd b))) := ⟨_, rfl⟩
  have hfb : ∀ b ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y), ∀ v : Site S.size,
      v.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
          initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom b →
        ‖f b‖ ≤ (K₃ + C₄ * (1 + 2 * Y₄)) * M * (𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) ^ 2 *
          Real.exp (2 * δ * 𝔖.D'.siteDist x v) := by
    intro b hb' v hv
    obtain ⟨i, hi, c, hc, hc₁, hc₂⟩ := DomainSeq.exists_layerBonds_eq (D := 𝔖.D'.reblock C.P.size.m₁ he₁) rfl
      (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 b
    have hbc : bc 𝔖.D'.toDomSeq ((S.cells i hi).centre c.2) = (S.cells i hi).centre c.2 ∧
        bc 𝔖.D'.toDomSeq ((S.cells i hi).centre (c.2 + unit _ c.1)) = (S.cells i hi).centre (c.2 + unit _ c.1) :=
      ⟨DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) hi ((DomainSeq.mem_layerBonds 𝔖.D').1 hc).2.1,
        DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) hi ((DomainSeq.mem_layerBonds 𝔖.D').1 hc).2.2⟩
    obtain ⟨b₁, b₂⟩ := hbc
    obtain ⟨v', hv'⟩ : ∃ v' : Site S.size, v' = (S.cells i hi).centre (c.2 + unit _ c.1) := ⟨_, rfl⟩
    have hvc : v = (S.cells i hi).centre c.2 :=
      Site.cast_injective (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 (hv.trans hc₁)
    rw [← hvc] at b₁ hc₁
    rw [← hv'] at b₂ hc₂
    obtain ⟨hvΩ, hv'Ω⟩ := (DomainSeq.mem_retainedLayerBonds_iff_ends (D := 𝔖.D'.reblock C.P.size.m₁ he₁) rfl b).1 hb'
    rw [hc₁] at hvΩ
    rw [hc₂] at hv'Ω
    have hvY := (hΩ v).1 hvΩ
    have hv'Y := (hΩ v').1 hv'Ω
    have hdv : 𝔖.D'.siteDist v v' ≤ 8 * (S.L : ℝ) ^ 2 := by
      have h₁ := DomainSeq.dist_ef_bondEnd_le (D := 𝔖.D'.reblock C.P.size.m₁ he₁) rfl b
      have h₂ := LBond.dF_initialFine_le (T := (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom) (c := b)
        (((by omega : 4 * S.L ≤ R' * S.L ^ e')).trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm)
        (hRM₂.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm) h₁
      rw [← hv, hc₂, DomainSeq.dF_reblock_cast he₁ 𝔖.D' v v'] at h₂
      exact h₂
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt v / 𝔖.D.spacingAt v := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (δ / 2 * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hX₀ : 0 < X := by rw [hX]; exact Real.exp_pos _
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.exp (2 * δ * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hT₀ : 0 < T := by rw [hT]; exact Real.exp_pos _
    have hXT : X ≤ T := by
      rw [hX, hT]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (𝔖.D'.siteDist_nonneg x v))
    have k₀ := hrem 𝔖 rfl (he'₂.trans he') hRM₃ hn₁ (by omega) hRM₂ hlog hlog' hcol (he₁ := he₁) rfl
      (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 hwide hΩ ht (htϑ.trans le₃') hGF
      (Z := Site.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 '' (𝔖.X : Set (Site S.size)))
      (fun w hw ↦ by
        obtain ⟨z, rfl⟩ : ∃ z : Site S.size, z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 = w :=
          ⟨Site.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm w, Site.cast_cast_symm _ _⟩
        exact ⟨z, 𝔖.Y_subset_X ((hΩ z).1 hw), rfl⟩)
      (hU.retainedBaseFieldBounds ht he₁) (A := A) (A₂ := A₂) (H := H) (l := l) (θ := θ) (E := E) (s := s) hs
      (fun z hz μ ↦ (hA z hz μ).trans le₃') (fun z hz μ ↦ (hA₂ z hz μ).trans le₃')
      (fun z hz μ ↦ (hHϑ z hz μ).trans le₃')
      (fun z hz hzb ↦ ⟨(hθg z hz hzb).2.1.trans (mul_le_mul_of_nonneg_right le₃'
        (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)), (hθg z hz hzb).2.2⟩)
      (fun c hc z hz ↦ ⟨(hE c hc z hz).1.trans le₃', (hE c hc z hz).2⟩) hdata hx hl hθl
      (by rw [← hp]; exact hl₀p.trans (mul_le_mul_of_nonneg_right (by linarith only [le₃]) hp₀.le))
      hu hm hn₀' hun hEm hHn b hb' v hv
    obtain ⟨k₁, k₂⟩ := k₀
    have k₃ (w : Site S.size) (hw : w ∈ 𝔖.Y) (hwb : bc 𝔖.D'.toDomSeq w = w) :=
      hkap 𝔖 rfl hRM₃ hRM (by omega) hcol he₁ ht (htϑ.trans le₄) hU (A := A) (H := H)
        (fun z hz μ ↦ (hA z hz μ).trans le₄) hl hl₀s (δ := δ) (β := β) hδ.le hδ₁' x w hw hwb
    have k₄ := k₃ v hvY b₁
    have k₅ := k₃ v' hv'Y b₂
    rw [← hc₁, ← hKH, ← hn, ← hq, ← hX] at k₄
    rw [← hc₂, ← hKH, ← hn] at k₅
    have hKc : AdF1 (fun w ↦ expU (Complex.I • l (w.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm)))
        (H.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) = K.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 := by
      rw [hK]
      funext μ w
      rw [Form1.cast_apply_eq, AdF1, AdF1, Form1.cast_apply_eq]
    rw [hKc, ← hp, ← hq, ← hT] at k₁
    -- the ratio at the second end
    have k₆ : (𝔖.D'.spacingAt v' / 𝔖.D.spacingAt v') ^ 2 * Real.exp (δ / 2 * 𝔖.D'.siteDist x v') ≤
        Y₄ * (q ^ 2 * X) := by
      have j₂ := 𝔖.sq_spacing_ratio_le hδ.le hlog₁ hlog₁' v v'
      rw [← hq] at j₂
      have j₃ : Real.exp (δ / 2 * 𝔖.D'.siteDist v v') ≤ Real.exp (4 * δ * (S.L : ℝ) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have j₄ := mul_le_mul_of_nonneg_left hdv (by positivity : 0 ≤ δ / 2)
        linarith only [j₄]
      have j₅ : Real.exp (δ / 2 * 𝔖.D'.siteDist x v') ≤ X * Real.exp (4 * δ * (S.L : ℝ) ^ 2) := by
        rw [hX, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have j₆ := 𝔖.D'.siteDist_triangle x v v'
        have j₇ := mul_le_mul_of_nonneg_left (j₆.trans (add_le_add le_rfl hdv)) (by positivity : 0 ≤ δ / 2)
        linarith only [j₇]
      have j₈ : Real.exp (8 * δ * (S.L : ℝ) ^ 2) =
          Real.exp (4 * δ * (S.L : ℝ) ^ 2) * Real.exp (4 * δ * (S.L : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      refine (mul_le_mul (j₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j₃ (by positivity))
        (sq_nonneg q))) j₅ (Real.exp_pos _).le (by positivity)).trans_eq ?_
      rw [hY₄, j₈]; ring
    have hq₀ : 0 ≤ q ^ 2 := sq_nonneg q
    have j₁ := mul_le_mul_of_nonneg_left k₆ (by positivity : 0 ≤ C₄ * (‖l₀‖ * n))
    have j₂ := (k₂ _).trans (mul_le_mul_of_nonneg_left k₅ (by norm_num : (0 : ℝ) ≤ 2))
    have j₃ := mul_le_mul_of_nonneg_right hpM (by positivity : 0 ≤ K₃ * (q ^ 2 * T))
    have j₄ := mul_le_mul hlnM hXT hX₀.le hM₀
    have j₅ := mul_le_mul_of_nonneg_left j₄ (by positivity : 0 ≤ C₄ * (1 + 2 * Y₄) * q ^ 2)
    rw [hf, ← hq, ← hT]
    refine (norm_sub_le _ _).trans ((add_le_add k₁ ((norm_sub_le _ _).trans (add_le_add k₄ j₂))).trans ?_)
    linarith only [j₁, j₃, j₅]
  have hCDf := 𝔖.ac_mul_norm_dataDeriv_le (δ := δ) (κ := 2 * δ) hδ.le (by positivity)
    (m := (K₃ + C₄ * (1 + 2 * Y₄)) * M) (by positivity) (by omega) hRM₂ hlog₁ hlog₁' (he₁ := he₁) rfl
    (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 hwide (V := V) (d := f) (x := x) hdL hfb
  obtain ⟨L₁, L₂⟩ := hlift 𝔖 rfl hee' hR' hϱ₂ he₁ hcol hτ (hτϑ.trans le₂) hGF hW hop (fun c ↦ dataDeriv V f 0 c)
    x hx (K₅ * M) (by positivity) (fun c hc z hz ↦ (hCDf c hc z hz).trans_eq (by rw [hK₅]; ring))
  clear hfb hCDf hrem hkap
  -- the Hölder factor in the two units
  have hconv (z : Site S.size) : ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β =
      P * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
    rw [hP, ← Real.mul_rpow hp₀.le (by positivity)]
    congr 1
    have h₁ : 𝔖.D.spacingAt x = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
    have h₂ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
    have h₃ := (S.spacing_pos 0).ne'
    rw [hp, h₁, h₂]
    field_simp
  have hexp₁ (z : Site S.size) : 1 ≤ Real.exp (δ * 𝔖.D'.siteDist x z) :=
    Real.one_le_exp (mul_nonneg hδ.le (𝔖.D'.siteDist_nonneg x z))
  have hscale : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
  -- a field with a modulus at `x`
  have hmod (F : Form1 N S.size) (T : ℝ) (hT : 0 ≤ T) (hF : ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ →
      d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig F x z γ ≤
        T * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β) :
      ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
        𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig F x z γ ≤
          P * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * Real.exp (δ * 𝔖.D'.siteDist x z) * T := by
    intro z hz γ hγ hd
    have h₁ := hF z hz γ hγ hd
    rw [hconv] at h₁
    have h₂ : 0 ≤ P * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by positivity
    have h₃ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₂ (hexp₁ z)) hT
    linarith only [h₁, h₃]
  -- the response to `𝒜`
  have hresp' := hresp 𝔖 rfl hee' hR hR' hϱ₁ he₁ hn₀ hr hcol ht (htϑ.trans le₁) hτ (hτϑ.trans le₁) hU hW hop
  have hwH : 𝔖.weightedUnitNorm δ (U.extend 1).toConfig H x ≤ n :=
    hn ▸ LocalisedSetting.weightedUnitNorm_le_holderUnitNorm hδ.le
  obtain ⟨p₁, p₂⟩ := (hresp' H hHm x hx).2 β P n hβ₀ hβd hP₀ (by linarith only [hP₁]) hwH
    (hmod H n hn₀' fun z hz γ hγ hd ↦ by
      rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
      · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
      · refine (LocalisedSetting.gradIncrement_le_unitHolder (𝔖 := 𝔖) (β := β) hz (fun hxz ↦ by
          rw [← hxz, d1_self] at h0; exact absurd h0 (lt_irrefl 0)) hd hγ).trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have h₁ := unitNorm_nonneg (U := (U.extend 1).toConfig) (c := H) (x := x) ha.le
        linarith only [hHx, h₁])
  -- the response to `ρ`
  have hρm : ∀ b ∈ bondsIn 𝔖.X, rotatedSub l H b.1 b.2 ∈ G.lieC := fun b hb' ↦
    (G.lieCSubmodule hG).sub_mem (G.Ad_mem_lieC hG (expU_mem_complexified hG (hl.mem_lieC b.2)) (hHm b hb'))
      (hHm b hb')
  have hΛl : 3840 * S.L * ‖l₀‖ ≤ Λ * ‖l₀‖ := by
    refine mul_le_mul_of_nonneg_right ?_ hl₀n
    have h₁ : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL₁ two_ne_zero
    rw [hΛ]
    linarith only [h₁, hL₀]
  have hρw : 𝔖.weightedUnitNorm δ (U.extend 1).toConfig (rotatedSub l H) x ≤ Λ * ‖l₀‖ * n := by
    refine (LocalisedSetting.weightedUnitNorm_le_iff (by positivity)).2 fun y hy ↦ ?_
    have h₁ := hl.unitNorm_rotatedSub_le (δ := δ) (β := β) (H := H) (x := x) hRM₃ hl₀s hy
    rw [← hn] at h₁
    have h₂ : Real.exp (-δ * 𝔖.D'.siteDist x y) * Real.exp (δ / 2 * 𝔖.D'.siteDist x y) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have h₃ := mul_nonneg hδ.le (𝔖.D'.siteDist_nonneg x y)
      linarith only [h₃]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-δ * 𝔖.D'.siteDist x y)).le
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3840 * S.L * ‖l₀‖ * n)
    have h₅ := mul_le_mul_of_nonneg_right hΛl hn₀'
    linarith only [h₃, h₄, h₅]
  have hρg : ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig (rotatedSub l H) x z γ ≤
        Λ * ‖l₀‖ * n * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β := fun z _ γ hγ hd ↦ by
    have h₁ := hl.sq_mul_gradIncrement_rotatedSub_le (δ := δ) (H := H) hGF hRM hl₀s hβ₀ hβ1 hx hγ hd
    rwa [← hn, ← hΛ] at h₁
  obtain ⟨q₁, q₂⟩ := (hresp' (rotatedSub l H) hρm x hx).2 β P (Λ * ‖l₀‖ * n) hβ₀ hβd hP₀ (by linarith only [hP₁])
    hρw (hmod (rotatedSub l H) (Λ * ‖l₀‖ * n) (by positivity) hρg)
  have hρx : unitNorm (U.extend 1).toConfig (rotatedSub l H) (𝔖.D.spacingAt x) x ≤ Λ * ‖l₀‖ * n := by
    have h₁ := hl.unitNorm_rotatedSub_le (δ := δ) (β := β) (H := H) (x := x) hRM₃ hl₀s (𝔖.Y_subset_plusSites hx)
    rw [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, mul_one, ← hn] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hΛl hn₀')
  -- the form of the step near `x`
  obtain ⟨Q, hQ⟩ : ∃ Q : Form1 N S.size, Q = (𝔖.response hG he₁ (U.extend 1).toConfig A W H - H) +
      (𝔖.response hG he₁ (U.extend 1).toConfig A W (rotatedSub l H) - rotatedSub l H) + rotatedSub l H +
      𝔖.lift hG he₁ (U.extend 1).toConfig A W (fun c ↦ dataDeriv V f 0 c) := ⟨_, rfl⟩
  have hnear (μ : Fin 4) (w : Site S.size) (hw : dinf w x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 1) :
      (𝔖.flowForm hG he₁ (U.extend 1).toConfig A A₂ W H V θ E s - H) μ w = Q μ w := by
    rw [hQ]
    simp only [Pi.add_apply, Pi.sub_apply]
    by_cases hwY : (μ, w) ∈ bondsIn 𝔖.Y
    · have h₁ := LocalisedSetting.flowForm_apply_eq_rotated (𝔖 := 𝔖) (hG := hG) (he₁ := he₁)
        (((by omega : 2 * S.L ≤ R' * S.L ^ e')).trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm)
        (retainedFluctuation_wideDom_of_isWide hwide) (U := (U.extend 1).toConfig) (W := W) (A := A) (A₂ := A₂)
        (H := H) (K := K) (V := V) (θ := θ) (E := E) (s := s)
        (fun c hc ↦ hident 𝔖 rfl (he'₂.trans he') (by omega) hcol he₁ hwide ht (htϑ.trans le₅) hU (A := A)
          (fun b hb' ↦ hW.form_mem b (mem_bondsIn.2 ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb').1,
            𝔖.Y_subset_X (mem_bondsIn.1 hb').2⟩))
          (fun z hz μ ↦ (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le z) (norm_nonneg _)).trans
            ((hA z hz μ).trans le₅)) hpair hV ((K - H).cast _) c hc) hwY
      rw [← hf, hKH] at h₁
      rw [h₁]
      abel
    · have h₁ : rotatedSub l H μ w = 0 := by
        rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc x) with h0 | h0
        · have h₂ : l w = 0 := by
            have h₃ := hl.norm_le w
            rw [hl₀z h0, norm_zero, mul_zero] at h₃
            exact norm_le_zero_iff.1 h₃
          change Ad (expU (Complex.I • l w)) (H μ w) - H μ w = 0
          rw [h₂, smul_zero, expU_zero, Ad_one, sub_self]
        · have h₂ := dinf_triangle (w + unit S.size μ) w x
          have h₃ := dinf_add_unit w μ
          have h₄ : w ∈ 𝔖.Y := hcol.mem_of_dinf_le (by omega) h0 (by omega)
          have h₅ : w + unit S.size μ ∈ 𝔖.Y := hcol.mem_of_dinf_le (by omega) h0 (by omega)
          exact absurd (mem_bondsIn.2 ⟨h₄, h₅⟩) hwY
      rw [LocalisedSetting.flowForm_apply_of_notMem hwY, LocalisedSetting.response_apply_of_notMem hwY,
        LocalisedSetting.response_apply_of_notMem hwY, LocalisedSetting.lift_apply_of_notMem _ hwY, h₁]
      abel
  have hx₁ (μ : Fin 4) (w : Site S.size) (hw : dinf x w ≤ 1) := hnear μ w (by rw [dinf_comm]; omega)
  have hlP : Λ * ‖l₀‖ * n ≤ Λ * M := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlnM hΛ₀.le
  have hlP₀ : 0 ≤ Λ * ‖l₀‖ * n := by positivity
  have r₁ : CR * (P + p) * n ≤ 2 * CR * M := by
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add (le_refl P) hpP) (by positivity : 0 ≤ CR * n)
    have h₂ := mul_le_mul_of_nonneg_left hPM hCR
    linarith only [h₁, h₂]
  have r₂ : CR * (P + p) * (Λ * ‖l₀‖ * n) ≤ 2 * CR * Λ * M := by
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add hP₁ hp₁) (by positivity : 0 ≤ CR * (Λ * ‖l₀‖ * n))
    have h₂ := mul_le_mul_of_nonneg_left hlP hCR
    linarith only [h₁, h₂]
  rw [← hp] at p₁ p₂ q₁ q₂ ⊢
  rw [← hP, ← hn, ← hM]
  refine ⟨?_, fun z γ hγ hd ↦ ?_⟩
  · rw [unitNorm_congr_form hx₁, hQ]
    refine (unitNorm_add_le ha.le).trans ((add_le_add ((unitNorm_add_le ha.le).trans
      (add_le_add (unitNorm_add_le ha.le) le_rfl)) le_rfl).trans ?_)
    linarith only [p₁, q₁, hρx, L₁, r₁, r₂, hlP]
  · have hz₁ (μ : Fin 4) (w : Site S.size) (hw : dinf z w ≤ 1) := hnear μ w (by
      have h₁ := dinf_triangle w z x
      have h₂ := dinf_le_d1 x z
      rw [dinf_comm w z, dinf_comm z x] at h₁
      omega)
    obtain ⟨r, hr'⟩ : ∃ r : ℝ, r = (d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
    have hr₀' : 0 ≤ r := by rw [hr']; positivity
    have hr₁ : r ≤ 1 := by
      rw [hr', div_le_one (by positivity)]
      exact_mod_cast hd
    have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr₀' β
    have s₁ := p₂ z γ hγ hd
    have s₂ := q₂ z γ hγ hd
    have s₃ := hρg z (𝔖.mem_X_of_d1_le hx (hd.trans hscale)) γ hγ (hd.trans hscale)
    have s₄ := L₂ z γ hγ hd
    rw [hconv] at s₃
    rw [← hr'] at s₁ s₂ s₃ s₄ ⊢
    have s₅ : r ^ ((1 + βd) / 2) ≤ r ^ β :=
      Real.rpow_le_rpow_of_exponent_ge' hr₀' hr₁ hβ₀.le (by linarith only [hβd, hβ₁])
    have s₆ := mul_le_mul_of_nonneg_left s₅ (by positivity : 0 ≤ CH * (K₅ * M))
    have s₇ := mul_le_mul_of_nonneg_right r₁ hrβ
    have s₈ := mul_le_mul_of_nonneg_right r₂ hrβ
    have s₉ : Λ * ‖l₀‖ * n * (P * r ^ β) ≤ Λ * M * r ^ β := by
      have h₁ := mul_le_mul_of_nonneg_right hP₁ hrβ
      have h₂ := mul_le_mul_of_nonneg_left h₁ hlP₀
      have h₃ := mul_le_mul_of_nonneg_right hlP hrβ
      linarith only [h₂, h₃]
    rw [gradIncrement_congr_form hx₁ hz₁, hQ]
    have s₀ := mul_le_mul_of_nonneg_left (gradIncrement_add_le.trans (add_le_add (gradIncrement_add_le.trans
      (add_le_add (gradIncrement_add_le (U := (U.extend 1).toConfig)
        (c := 𝔖.response hG he₁ (U.extend 1).toConfig A W H - H)
        (c' := 𝔖.response hG he₁ (U.extend 1).toConfig A W (rotatedSub l H) - rotatedSub l H) (x := x) (z := z)
        (γ := γ)) (le_refl (gradIncrement (U.extend 1).toConfig (rotatedSub l H) x z γ))))
      (le_refl (gradIncrement (U.extend 1).toConfig (𝔖.lift hG he₁ (U.extend 1).toConfig A W
        (fun c ↦ dataDeriv V f 0 c)) x z γ)))) (sq_nonneg (𝔖.D.spacingAt x))
    refine s₀.trans ?_
    linarith only [s₁, s₂, s₃, s₄, s₆, s₇, s₈, s₉]

end CoreLean.WilsonLoop

end

end
