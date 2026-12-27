module

public import CoreLean.WilsonLoop.Core.ComplexComparisonAction

/-!
# The action at two complex data of one comparison family — `prop:wilson-local-complex`, (B1)

In Step B of the proof of `prop:wilson-local-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) the action of the minimiser is differentiated in the
data at complex data.  Here the actions at two complex data near the same real data are compared:
both minimisers are moves of the minimiser at the real data by the forms of one family of
`prop:comparison`, and the difference of the forms is bounded by the difference of the rows
(`eq:two-moves-comparison`).  All the bounds may depend on the site, so that the plaquettes far from
the bonds where the data differ, or with small curvature, contribute little.

## Main statements

* `CoreLean.WilsonLoop.norm_layerRows_sub_le`: the rows of two data with `W₂ = e^{iY}W₁`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_pair_sub_le`:
  the change of a weighted action between two complex data.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(iii)–(iv)), `prop:comparison`,
  `eq:two-moves-comparison`, `lem:weighted-action`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MovedPlaquette LatticePaths Lattices WalkFamilies SequenceIndex RetainedVariational
  _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The rows of two data which differ by a small move**: if `W₁` and `W₂ = e^{iY}W₁` are within
`¼` of `V` on a bond, `‖Y‖ ≤ 1/16`, then their rows against `V` differ by at most `48 ‖Y‖`. -/
theorem norm_layerRows_sub_le [NeZero N] {ι : Type*} {V W₁ W₂ : ι → GLN} {c : ι} {Y : Mat}
    (h₁ : ‖((W₁ c * (V c)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 4) (hY : ‖Y‖ ≤ 1 / 16)
    (h : W₂ c = expU (Complex.I • Y) * W₁ c) :
    ‖layerRows W₂ V c - layerRows W₁ V c‖ ≤ 48 * ‖Y‖ := by
  set E : GLN := W₁ c * (V c)⁻¹ with hE
  have hE₁ : ‖(E : Mat)‖ ≤ 2 := by
    calc ‖(E : Mat)‖ = ‖((E : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ 1 / 4 + 1 := (norm_add_le _ _).trans (add_le_add h₁ norm_one.le)
      _ ≤ 2 := by norm_num
  have hY₁ := norm_expU_I_smul_sub_one_le_two_mul (hY.trans (by norm_num))
  have hsub : ((expU (Complex.I • Y) * E : GLN) : Mat) - E =
      (((expU (Complex.I • Y) : GLN) : Mat) - 1) * E := by
    rw [Units.val_mul, sub_mul, one_mul]
  have hd : ‖((expU (Complex.I • Y) * E : GLN) : Mat) - E‖ ≤ 4 * ‖Y‖ := by
    rw [hsub]
    calc _ ≤ 2 * ‖Y‖ * 2 := (norm_mul_le _ _).trans
          (mul_le_mul hY₁ hE₁ (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have h₂ : W₂ c * (V c)⁻¹ = expU (Complex.I • Y) * E := by rw [h, hE, mul_assoc]
  have hE₂ : ‖((expU (Complex.I • Y) * E : GLN) : Mat) - 1‖ ≤ 1 / 2 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub
      ((expU (Complex.I • Y) * E : GLN) : Mat) (E : Mat) 1]
  have key := RelativeAverage.LogM_lip hE₂ (h₁.trans (by norm_num) : ‖(E : Mat) - 1‖ ≤ 1 / 2)
  rw [layerRows, layerRows, h₂, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact key.trans (by linarith)

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The weighted action at two complex data near the same real data** (Core,
`prop:wilson-local-complex`, Step B, (B1), by `prop:comparison`(ii), `eq:two-moves-comparison` and
`lem:weighted-action`): there are numbers `δ > 0`, `C ≥ 0`, `ϱ` and `c₀ > 0`, depending on the
numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only, with the following property.
Let `D`, `W`, `a₁ ≤ a ≤ c₀`, `2t + 9s ≤ a₁`, the regular centre `Z`, the data `V'` and its minimiser
`U'` be as in `exists_comparisonFamily`.  Let `|ζ| ≤ ω_x` be a weight on the plaquettes in `Y ⊆ W`
based at `x` which vanishes unless `x` lies in `Q`, and let the plaquettes `p` of nonzero weight
have `|U'(∂p) - 1| ≤ α_x (a₀/a_i)²`, `i` the layer of `x`.  Let `b₁`, `b₂` be rows of `𝔤^c`,
`‖b_i‖_∞ ≤ s`, which seen from the points `x` of `Q` have the growth `δ` with the number `β_x`,
`C β_x < 1/4096`, and let `b₂ - b₁` have there the growth `δ` with the number `κ_x`.  Then

`|A(ζ, U^{ax}(e^{ib₂}V')) - A(ζ, U^{ax}(e^{ib₁}V'))| ≤
  252 ∑_{x ∈ Q} ω_x C κ_x (√𝗇 α_x + 80 C β_x)(a₀/a_i)⁴`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_pair_sub_le
    [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (Kd : BackgroundFieldNumbers) :
    ∃ δ C ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a a₁ t s : ℝ⦄, a ≤ c₀ →
      a₁ ≤ a → 0 ≤ t → 0 ≤ s → 2 * t + 9 * s ≤ a₁ → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.radius = Kd.Cd * a₁ → Z.bound = Kd.B₆ →
      ∀ ⦃V' : Data G S⦄, IsRegularData hr D W.sites V' a →
      (∀ c, ‖((V'.toLayer D c * (Z.data.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ t) →
      ∀ {U' : SupportField G W.sites},
      U' = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' →
      ∀ {Y : Finset (Site S.size)}, Y ⊆ W.sites → ∀ {ζ : Site S.size × Fin 4 × Fin 4 → ℝ}
        {w₀ : Site S.size → ℝ}, (∀ x, 0 ≤ w₀ x) → (∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1) →
      ∀ {Q : Finset (Site S.size)}, (∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) →
      ∀ {α β κ : Site S.size → ℝ}, (∀ x ∈ Q, 0 ≤ α x) →
      (∀ x ∈ Q, Real.sqrt N * α x ≤ 1 / 512) →
      (∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → (plaqDev (U'.extend 1) p : ℝ) ≤
        α p.1 * (S.spacing 0 / S.spacing (D.toDomSeq.sc p.1)) ^ 2) →
      (∀ x ∈ Q, 0 ≤ β x) → (∀ x ∈ Q, C * β x < 1 / 4096) → (∀ x ∈ Q, 0 ≤ κ x) →
      ∀ {b₁ b₂ : LBond D.toSeqDom → Mat}, b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s →
      b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s →
      (∀ x ∈ Q, D.RowGrowthLE b₁ δ (β x) (SmallFieldBlocks.bc D.toDomSeq x)) →
      (∀ x ∈ Q, D.RowGrowthLE b₂ δ (β x) (SmallFieldBlocks.bc D.toDomSeq x)) →
      (∀ x ∈ Q, D.RowGrowthLE (b₂ - b₁) δ (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) →
      ‖plaquetteActionOn Y ζ (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (V'.toLayer D) b₂)) -
          plaquetteActionOn Y ζ (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (V'.toLayer D) b₁))‖ ≤
        252 * ∑ x ∈ Q, w₀ x * (C * κ x * (Real.sqrt N * α x + 80 * (C * β x)) *
          (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4) := by
  obtain ⟨Qc, ϱ, c₀, hc₀, hc₀Q, hfam⟩ := hK.exists_comparisonFamily Kd
  have hB₆ := Qc.B₆_nonneg
  have hδ₂ := Qc.δ₂_pos
  have hc := summationC1_nonneg L (1 / 2) (Qc.δ₂ / 2)
  refine ⟨Qc.δ₂ / 2, 16 * Qc.B₆ * summationC1 L (1 / 2) (Qc.δ₂ / 2),
    max ϱ (summationR1 L (1 / 2) (Qc.δ₂ / 2)), min c₀ K.a₁v, by positivity, by positivity,
    lt_min hc₀ K.a₁v_pos, ?_⟩
  intro S e he R _ D hD hϱ heM₁ W a a₁ t s hac ha₁a ht hs hts Z hZ hZa hrad hbd V' hV' hdev U' hU' Y
    hYW ζ w₀ hw₀ hζ Q hQ α β κ hα hαs hP hβ hβs hκ b₁ b₂ hb₁ hb₂ hg₁ hg₂ hg
  obtain rfl := hD.L_eq
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  have hM := hK.minimiserHyp hD W
  obtain ⟨Ω, φ, w, hφ, hmove⟩ := hfam hD hϱ₁ W (hac.trans (min_le_left _ _)) ha₁a ht hs hts hZ hZa
    hrad hbd hV' hdev
  rw [← hU'] at hφ hmove
  set C := 16 * Qc.B₆ * summationC1 S.L (1 / 2) (Qc.δ₂ / 2) with hC
  have hC' : C = 16 * Qc.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) (Qc.δ₂ / 2) := hC
  have hsρ : s ≤ Qc.ρ := by linarith [hac.trans (min_le_left c₀ K.a₁v)]
  have hd := D.size_eq_N0
  have hsp (x : Site S.size) := S.spacing_pos (D.toDomSeq.sc x)
  have hle (x : Site S.size) : S.spacing 0 ≤ S.spacing (D.toDomSeq.sc x) :=
    S.spacing_monotone (Nat.zero_le _)
  have hC₀ : 0 ≤ C := by rw [hC]; positivity
  have hact {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
      plaquetteActionOn Y ζ (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (V'.toLayer D) b)) =
        plaquetteActionOn Y ζ (expMul (S.spacing 0 : ℂ) (Form1.cast hd.symm (φ b))
          (U'.extend 1).toConfig) :=
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge fun c hc ↦ by
      rw [(hmove b hb).eq_gauge_moveC c (bondsIn_mono hYW hc),
        RetainedSmallField.SignedPerm.expMul_eq_moveC]
  have hmom {b : LBond D.toSeqDom → Mat} {x : Site S.size} {β' : ℝ} (hβ' : 0 ≤ β')
      (hx : D.RowGrowthLE b (Qc.δ₂ / 2) β' (SmallFieldBlocks.bc D.toDomSeq x)) :
      2 * Qc.B₆ * retainedComparisonMoment D.toSeqDom Qc.δ₂ univ b (blockPoint (x.cast hd)) ≤
        C * β' :=
    (mul_le_mul_of_nonneg_left (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE Qc.δ₂_pos
      (by have := hM.two_mul_L_le; omega) hϱ₂ hβ' hx) (by positivity)).trans_eq (by rw [hC']; ring)
  have hsize {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s)
      (x : Site S.size) (hx : x ∈ Q)
      (hg : D.RowGrowthLE b (Qc.δ₂ / 2) (β x) (SmallFieldBlocks.bc D.toDomSeq x)) (μ ν : Fin 4) :
      IsPlaquetteFormBound (U'.extend 1).toConfig (Form1.cast hd.symm (φ b)) (S.spacing 0)
        (S.spacing (D.toDomSeq.sc x)) (C * β x) μ ν x := by
    refine .of_norm_add_le (GField.isGField_toConfig _) (S.spacing_pos 0) (hle _) ?_ _ _
    refine le_trans ?_ (((hmove b hb).size_le x).trans (hmom (hβ x hx) hg))
    have := hsp x
    exact le_add_of_nonneg_right (by positivity)
  -- the difference of the two forms
  obtain ⟨H, hH⟩ : ∃ H, H = Form1.cast hd.symm (φ b₂ - φ b₁) := ⟨_, rfl⟩
  have hadd : Form1.cast hd.symm (φ b₂) = Form1.cast hd.symm (φ b₁) + H := by
    funext μ x
    rw [hH, Pi.add_apply, Pi.add_apply]
    simp only [Form1.cast_apply_eq, Pi.sub_apply, add_sub_cancel]
  have hgΔ (x) (hx : x ∈ Q) :
      D.RowGrowthLE (b₂ - b₁) (Qc.δ₂ / 2) (2 * β x) (SmallFieldBlocks.bc D.toDomSeq x) :=
    fun c ↦ ((norm_sub_le _ _).trans (add_le_add (hg₂ x hx c) (hg₁ x hx c))).trans_eq (by ring)
  have hdiff (x : Site S.size) (hx : x ∈ Q) (μ ν : Fin 4) :
      IsPlaquetteFormBound (U'.extend 1).toConfig H (S.spacing 0)
        (S.spacing (D.toDomSeq.sc x)) (min (C * κ x) (2 * (C * β x))) μ ν x := by
    refine .of_norm_add_le (GField.isGField_toConfig _) (S.spacing_pos 0) (hle _) ?_ _ _
    refine le_trans (le_of_eq ?_) ((hφ.sub_size_le b₁ (rowPolydiscC_mono hsρ hb₁) b₂
      (rowPolydiscC_mono hsρ hb₂) (x.cast hd)).trans (le_min (hmom (hκ x hx) (hg x hx))
        ((hmom (by linarith [hβ x hx]) (hgΔ x hx)).trans_eq (by ring))))
    have hHc : φ b₂ - φ b₁ = Form1.cast hd H := by rw [hH, Form1.cast_cast, Form1.cast_rfl]
    rw [D.sc_toSeqDom_cast, D.sp_toSeqDom, hHc]
    simp only [retainedBackgroundGradient, PairConcrete.aC, D.a0_toSeqDom, Dfw_cast,
      Form1.cast_apply_cast]
  rw [hact hb₂, hact hb₁, hadd]
  refine (norm_plaquetteActionOn_expMul_add_sub_le (GField.isGField_toConfig _) hw₀ hζ hQ
    (S.spacing_pos 0) (a := fun x ↦ S.spacing (D.toDomSeq.sc x)) (ρ := fun x ↦ C * β x)
    (d := fun x ↦ min (C * κ x) (2 * (C * β x))) (fun x _ ↦ hle x) hα hαs hP
    (fun x hx ↦ mul_nonneg hC₀ (hβ x hx)) hβs
    (fun x hx ↦ le_min (mul_nonneg hC₀ (hκ x hx))
      (mul_nonneg zero_le_two (mul_nonneg hC₀ (hβ x hx)))) (fun x _ ↦ min_le_right _ _)
    (fun p hp h0 ↦ hsize hb₁ _ (hQ p hp h0) (hg₁ _ (hQ p hp h0)) _ _)
    fun p hp h0 ↦ hdiff _ (hQ p hp h0) _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦ ?_) (by norm_num)
  have h₁ := mul_nonneg hC₀ (hβ x hx)
  have h₂ := hα x hx
  have h₃ := hw₀ x
  gcongr
  exact min_le_left _ _

end CoreLean.WilsonLoop
