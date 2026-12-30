module

public import CoreLean.WilsonLoop.Core.PlainChainFar
public import CoreLean.WilsonLoop.Core.CentredMinimiserFamily
public import CoreLean.WilsonLoop.Core.ExcessAtSite
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# Propagation of decay through the data of a link

Core, `lem:chain-far`, the differences of the data and the recursion.
The incoming move and the chain field enter on the blocks of the outer bonds
only. The two configurations at the output are read in one comparison chart.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
  {D : DomainSeq S e he R} {W : Finset (Site S.size)} {Z : MinimiserCentre G S}

/-- The configuration in the comparison chart, at the logarithms of its data. -/
theorem centredMinimiser_eq_rows_of_move (hG : G.LieInput) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 4) {V : ComplexData N S}
    (hv : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W)
      (Z.data.toComplex i) s (V i)) :
    D.centredMinimiser hG W Z V = D.complexAxialMinimiser hG W Z.data Z.field
      Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) (D.centredRows W Z V)) := by
  refine congrArg (D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound)
    (funext fun c ↦ (expU_I_smul_layerRows_mul ?_).symm)
  have h := (isMoveOn_piecewise_centre hG hs hv _ c.2.1).norm_mul_inv_sub_one_le
    (by linarith only [hs']) (D.mem_layerBonds_lbondSite c)
  exact h.trans_lt (by linarith only [hs'])

/-- The local inputs to the estimate at an outer bond. The first move is
that of the preceding link over the plain one. The second is the chain field.
Both are measured on the two blocks of the bond. -/
def PlainOuterPatch (G : GaugeGroup N) (D : DomainSeq S e he R)
    (P U : Config N S.size) (H : Form1 N S.size) {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) (ρ₁ ρ₂ t : ℝ) : Prop :=
  ∃ (U₁ U₂ : GField G S.size) (A₁ A₂ F : Form1 N S.size)
    (k₁ k₂ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    IsComplexMoveOn G ρ₁ t (S.spacing i) (S.bondCells hi b) U₁ A₁ F k₁ P ∧
    EqOnBondsIn (S.bondCells hi b) U ((moveC P ((S.spacing 0 : ℂ) • F)).gauge w) ∧
    IsComplexMoveOn G ρ₂ t (S.spacing i) (S.bondCells hi b) U₂ A₂ H k₂ U ∧
    let x := (S.cells i hi).centre b.2
    let y := (S.cells i hi).centre (b.2 + unit _ b.1)
    (∀ u ∈ ({D.moveGauge H U, w} : Set (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)),
      u x ∈ G.complexified ⊔ G.carrier ∧ (∀ X, ‖Ad (u x) X‖ ≤ 2 * ‖X‖) ∧
      ‖(u x).val - 1‖ ≤ t ∧ ‖(u y).val - 1‖ ≤ t) ∧
    let M := S.complexAverage i hi P b.1 b.2
    ‖M.val‖ * ‖(M⁻¹).val‖ ≤ 2

omit [NeZero N] in
/-- The incoming move in an outer patch is the output of the preceding
link. A change of spacing costs at most `M`. The exponentials at the two
ends are those of `exists_moveGauge_eq_expU` for the new chain field. -/
theorem IsLayerMove.plainOuterPatch {e' R' : ℕ} {he' : e' ≤ S.mT}
    {D' : DomainSeq S e' he' R'} (hG : G.LieInput)
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    {P U : Config N S.size} {H F : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {p : Site S.size → ℝ} {ρ₁ ρ₂ M t : ℝ}
    (h : D'.IsLayerMove G W P p F w U) (hW : S.bondCells hi b ⊆ W)
    (hM : 1 ≤ M) (ht : t ≤ 1 / 16)
    (hsize : ∀ x ∈ S.bondCells hi b, S.spacing i ≤ M * D'.spacingAt x ∧ M * p x ≤ t)
    {U₁ U₂ : GField G S.size} {A₁ A₂ : Form1 N S.size}
    {k₁ k₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hP : IsComplexMoveOn G ρ₁ 0 (S.spacing i) (S.bondCells hi b) U₁ A₁ 0 k₁ P)
    (hU : IsComplexMoveOn G ρ₂ t (S.spacing i) (S.bondCells hi b) U₂ A₂ H k₂ U)
    (hg : ∀ x, x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1) →
      ∃ l ∈ G.lieC, ‖l‖ ≤ t / 2 ∧ D.moveGauge H U x = expU (Complex.I • l))
    (hn : let V := S.complexAverage i hi P b.1 b.2
      ‖V.val‖ * ‖(V⁻¹).val‖ ≤ 2) : D.PlainOuterPatch G P U H hi b ρ₁ ρ₂ t := by
  have hM₀ := zero_le_one.trans hM
  have hw (x) (hx : x ∈ S.bondCells hi b) : ‖(w x).val - 1‖ ≤ t :=
    (h.norm_gauge_sub_one_le (hW hx)).trans ((le_mul_of_one_le_left
      (h.bound_nonneg (hW hx)) hM).trans (hsize x hx).2)
  have hF : IsComplexMoveOn G ρ₁ t (S.spacing i) (S.bondCells hi b) U₁ A₁ F k₁ P := by
    refine ⟨hP.plaq_le, hP.eqOn, hP.base_le, ?_, hP.gauge_mem, hP.gauge_le⟩
    intro d hd
    have hx := (mem_bondsIn.mp hd).1
    refine ⟨h.mem_lieC _ _, ?_⟩
    have h₁ := (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun μ ↦ F μ d.2) d.1) (D'.spacingAt_pos d.2).le).trans
      (h.mul_norm_form_le (hW hx))
    refine (mul_le_mul_of_nonneg_right (hsize _ hx).1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hM₀).trans (hsize _ hx).2
  refine ⟨U₁, U₂, A₁, A₂, F, k₁, k₂, w, hF, fun d hd ↦
    h.eq_gauge_moveC d (bondsIn_mono hW hd), hU, ?_, hn⟩
  intro u hu
  have hnear {v : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ‖v.val - 1‖ ≤ t) (X) :=
    (norm_Ad_le_two_of_near (hv.trans (by linarith only [ht])) X).1
  have hle : G.complexified ≤ G.complexified ⊔ G.carrier := le_sup_left
  rcases hu with rfl | hu
  · have hval {x} (hx : x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1)) :
        D.moveGauge H U x ∈ G.complexified ∧ ‖(D.moveGauge H U x).val - 1‖ ≤ t := by
      obtain ⟨l, hl, hn, he⟩ := hg _ hx
      rw [he]
      exact ⟨expU_mem_complexified hG hl, (norm_expU_I_smul_sub_one_le_two_mul
        (hn.trans (by linarith only [ht]))).trans (by linarith only [hn])⟩
    have hx := hval (Or.inl rfl)
    exact ⟨hle hx.1, hnear hx.2, hx.2, (hval (Or.inr rfl)).2⟩
  · obtain rfl := Set.mem_singleton_iff.mp hu
    have hx := hw _ (S.centre_mem_bondCells_left hi b)
    exact ⟨hle (h.gauge_mem_complexified _), hnear hx, hx,
      hw _ (S.centre_mem_bondCells_right hi b)⟩

end DomainSeq

/-- The link step of `lem:chain-far` in a common chart. Taking `γ` successively
equal to `δ'' / 2`, `δ'' / 4` and `δ'' / 8` gives the rate `δ'' / 16`.
The set `T` contains the exceptional inner bonds by their first ends.
At every other inner bond only equality of the two data is required. -/
theorem exists_plainLink_decay [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ₁ ρ₂ K : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e e' e₀ R R' R₀ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₀ : e₀ ≤ S.mT}
      [NeZero R] [NeZero R'] [NeZero R₀] (D : DomainSeq S e he R)
      (D' : DomainSeq S e' he' R') (D₀ : DomainSeq S e₀ he₀ R₀),
      (∀ i, D'.Ω i ⊆ D₀.Ω i) →
    ∀ {W T : Finset (Site S.size)} {Z : MinimiserCentre G S} {V : GField G S.size}
      {δ C C' s γ A : ℝ} {F : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size}
      {w : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
        Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    IsComparisonMap D' W V δ C C' s (fun b ↦ D'.complexAxialMinimiser hG W Z.data Z.field
      Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D') b)) F w →
    0 < δ → 0 ≤ C → 0 ≤ C' → S.L ≤ R' * S.L ^ e' →
    summationR1 S.L (1 / 2) (δ / 2) ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
    0 ≤ s → s ≤ 1 / 4 → (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256 →
    0 ≤ γ → γ ≤ δ → 0 ≤ A →
    ∀ {U P V₀ : Config N S.size} {H : Form1 N S.size} {B : ComplexData N S},
    let V₁ := D.linkData (S.complexAverages V₀) 0 P
    let V₂ := D.linkData B H U
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W)
      (Z.data.toComplex i) s (V₁ i)) →
    (∀ i (hi : i ≤ S.k), G.IsMoveOn (D'.layerBonds i hi ∩ S.bondsWithin i hi W)
      (Z.data.toComplex i) s (V₂ i)) →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W,
      (S.cells i hi).centre b.2 ∉ T → b ∈ D.layerBonds i hi →
      B i b.1 b.2 = S.complexAverages V₀ i b.1 b.2) →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W,
      (S.cells i hi).centre b.2 ∉ T → b ∉ D.layerBonds i hi →
      ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist ((S.cells i hi).centre b.2) v) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ ρ₁ ∧ t ≤ ρ₂ ∧ t ≤ 1 / 16 ∧ t ≤ A * Real.exp (-(γ * r)) ∧
        D.PlainOuterPatch G P U H hi b ρ₁ ρ₂ t) →
    ∀ {d : Site S.size → ℝ}, (∀ x ∈ W, ∀ v ∈ T, d x ≤ D₀.siteDist x v) →
    let b₁ := D'.centredRows W Z V₁
    let b₂ := D'.centredRows W Z V₂
    D'.IsSmoothLayerMove G W (D.plainLink D' hG W Z V₀ P)
      (fun x ↦ 20 * ((1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
        ((2 * s + K * A) * Real.exp γ * Real.exp (-(γ / 2 * d x)))))))
      (DomainSeq.relativeForm S W (F b₁) (F b₂) (w b₁)) (fun x ↦ w b₂ x * (w b₁ x)⁻¹)
      (D.linkMinimiser D' hG W Z B H U) := by
  obtain ⟨ρ₁, ρ₂, K, hρ₁, hρ₂, hK, houter⟩ := exists_norm_outerRow_sub hG L
  refine ⟨ρ₁, ρ₂, K, hρ₁, hρ₂, hK, ?_⟩
  intro S hL hm e e' e₀ R R' R₀ he he' he₀ _ _ _ D D' D₀ hD W T Z V δ C C' s γ A F w
    hmap hδ hC hC' hRM hsum hs hs' hsmall hγ hγδ hA U P V₀ H B V₁ V₂ h₁ h₂ hinner
    hout d hd b₁ b₂
  have hlog : s < Real.log 2 := by linarith only [hs', Real.log_two_gt_d9]
  have hm₁ := DomainSeq.centredRows_mem_rowPolydiscC hG hs hlog h₁
  have hm₂ := DomainSeq.centredRows_mem_rowPolydiscC hG hs hlog h₂
  change D'.IsSmoothLayerMove G W (D'.centredMinimiser hG W Z V₁) _ _ _
    (D'.centredMinimiser hG W Z V₂)
  rw [DomainSeq.centredMinimiser_eq_rows_of_move hG hs hs' h₁,
    DomainSeq.centredMinimiser_eq_rows_of_move hG hs hs' h₂]
  refine hmap.relative_of_row_decay hG hδ hC hC' hRM hsum hs hsmall hm₁ hm₂ hD
    hγ hγδ (by positivity : 0 ≤ 2 * s + K * A) ?_ hd
  intro c r hr
  let b := (c.1.2.2, D'.lbondSite c)
  let x := (S.cells c.scale c.2.1).centre b.2
  by_cases hx : x ∈ T
  · have hr₀ : r ≤ 0 := (hr x hx).trans_eq (D₀.siteDist_self x)
    have e := Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hγ hr₀))
    refine (norm_sub_le _ _).trans (le_trans (b := 2 * s + K * A) ?_
      (le_mul_of_one_le_right (by positivity) e))
    have h₃ := (norm_le_pi_norm b₁ c).trans hm₁.2
    have h₄ := (norm_le_pi_norm b₂ c).trans hm₂.2
    change ‖b₂ c‖ + ‖b₁ c‖ ≤ _
    linarith only [h₃, h₄, mul_nonneg hK.le hA]
  let data := fun V : ComplexData N S ↦
    (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D'
  have hz (heq : data V₂ c = data V₁ c) : b₂ c - b₁ c = 0 := by
    change layerRows (data V₂) _ c - layerRows (data V₁) _ c = 0
    rw [layerRows, layerRows, heq, sub_self]
  change ‖b₂ c - b₁ c‖ ≤ _
  by_cases hb : b ∈ S.bondsWithin c.scale c.2.1 W
  swap
  · have hp (V : ComplexData N S) : data V c = Z.data.toComplex c.scale b.1 b.2 :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hb
    rw [hz ((hp _).trans (hp _).symm), norm_zero]
    positivity
  have hp (V : ComplexData N S) : data V c = V c.scale b.1 b.2 :=
    ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) c.2.1 hb
  have hc := mem_inter.mpr ⟨D'.mem_layerBonds_lbondSite c, hb⟩
  by_cases hi : b ∈ D.layerBonds c.scale c.2.1
  · have eq : data V₂ c = data V₁ c := by
      rw [hp, hp]
      unfold V₂ V₁
      rw [D.linkData_of_mem (i := c.scale) c.2.1 hi, D.linkData_of_mem (i := c.scale) c.2.1 hi]
      exact hinner _ _ b hc hx hi
    rw [hz eq, norm_zero]
    positivity
  obtain ⟨t, ht, ht₁, ht₂, ht₃, htr, U₁, U₂, A₁, A₂, H', k₁, k₂, k, hP,
    heq, hU, hg, hn⟩ := hout _ _ b hc hx hi r hr
  have hp₁ : data V₁ c = S.complexAverage c.scale c.2.1 P b.1 b.2 := by
    rw [hp]
    unfold V₁
    rw [D.linkData_of_notMem (i := c.scale) c.2.1 hi, DomainSeq.gaugedMove_zero]
  have hp₂ : data V₂ c = S.complexAverage c.scale c.2.1 (D.gaugedMove H U) b.1 b.2 :=
    (hp V₂).trans (D.linkData_of_notMem (i := c.scale) c.2.1 hi)
  have hbound (V : ComplexData N S) (hV : G.IsMoveOn
      (D'.layerBonds c.scale c.2.1 ∩ S.bondsWithin c.scale c.2.1 W)
      (Z.data.toComplex c.scale) s (V c.scale)) :
      ‖(data V c * (Z.data.toLayer D' c)⁻¹).val - 1‖ ≤ 1 / 2 := by
    rw [hp]
    exact (hV.norm_mul_inv_sub_one_le (by linarith only [hs']) hc).trans
      (by linarith only [hs'])
  have hn' : ‖(data V₁ c).val‖ * ‖((data V₁ c)⁻¹).val‖ ≤ 2 := hp₁.symm ▸ hn
  refine (houter hL hm D ht ht₁ ht₂ ht₃ hP heq hU hg hp₁ hp₂ hn'
    (hbound V₁ (h₁ _ _)) (hbound V₂ (h₂ _ _))).trans ?_
  refine (mul_le_mul_of_nonneg_left htr hK.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le

end CoreLean.WilsonLoop

end
