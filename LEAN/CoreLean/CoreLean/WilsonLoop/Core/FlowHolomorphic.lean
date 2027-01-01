module

public import CoreLean.WilsonLoop.Core.BlockGaugePaths
public import CoreLean.WilsonLoop.Core.FlowHolomorphicStep
public import CoreLean.WilsonLoop.Core.FlowStates

/-!
# The flow is holomorphic in the parameters

Core, `lem:collar-flow`: the field `𝔶` and the gauge transformation `g` are holomorphic in the parameters on
which `W₀`, `𝒜`, and `E` depend holomorphically.  The transformation `g₀` at the start is determined by `W₀` along
the paths of the blocks, since `W₀` is the minimiser at its averages transformed by `g₀` and `g₀ = 1` at the
points of the blocks.  Every step of the flow is holomorphic, hence the transformation after `k` steps is, and
with it the configuration `W_s` and its form over `W₀`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_analyticAt_flowGauge`.

## References

* Core `lem:collar-flow`, `lem:complex-minimisers`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks SequenceAverages SequenceIndex RetainedVariational WalkLocal
  BlockFormDirichlet Filter

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The flow is holomorphic in the parameters** (Core, `lem:collar-flow`): there are `ϑ > 0` and `ϱ`, which
depend on the numbers of the centre, on the bound `ϑ_k` of the gauge function, and on the constants `C_y` and `c`
of the bounds of a state, with the following property.  Let the arguments `I_q` be holomorphic in `q` at `p`, and let
the bounds of a state hold after each of the `n` steps for `q` near `p`.  Then the transformation after `k ≤ n` steps
is holomorphic at `p` on `Y'`, and the form of `W_{k/n}` over `W₀` on the bonds of `X`. -/
theorem exists_analyticAt_flowGauge [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v)
    (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate)
    (hβ₁ : ν.βd < 1) {ϑk Cy c : ℝ} (hϑk : 0 < ϑk) (hCy : 0 ≤ Cy) (hc : 0 ≤ c) :
    ∃ ϑ ϱ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
        ϱ ≤ (S.L : ℝ) ^ e' → S.L ≤ R * S.L ^ e → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      (∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (3 * τ) ((1 + ν.βd) / 2) τ) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {Cm : ℝ} {𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∀ {ϑ' : ℝ}, 0 ≤ ϑ' → ϑ' ≤ ϑ → ∀ {n : ℕ}, 0 < n →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {I : 𝓔 → FlowArgument N S} {p : 𝓔},
        (∀ᶠ q in 𝓝 p, (∃ τ₀, 𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ (I q)) ∧ ∀ k ≤ n,
          𝔖.IsFlowState hG ν.rate ν.βd Cy c (U.extend 1).toConfig Z (I q) ((k : ℝ) / n)
            (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k)) →
        𝔖.IsHolomorphicAt I p → ∀ k ≤ n,
        (∀ x ∈ 𝔖.Y, AnalyticAt ℂ
          (fun q ↦ (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k x : Mat)) p) ∧
        ∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ logForm (I q).config
          (𝔖.flowConfig hG Z (I q) ((k : ℝ) / n : ℝ)
            (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k)) b.1 b.2) p := by
  obtain ⟨ϑB, Cτ, ϱ, hϑB, hCτ, hbase⟩ := exists_isBaseRep_of_isFlowState (N := N) hr hG hL hK hS
    hν₀ hν₁ hνr hνb hδ hβ₁ hCy hc
  obtain ⟨ϑ₁, hϑ₁, hlift⟩ :=
    exists_stepForm_eq_lift (N := N) hr hG hL hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  obtain ⟨ϑ₂, hϑ₂, hstep⟩ :=
    exists_analyticAt_stepGauge (N := N) hr hG hL C hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  -- the threshold
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = min (min ϑk (1 / 8)) (min ϑ₁ ϑ₂) := ⟨_, rfl⟩
  have hpp : 0 < p₀ := by rw [hp₀]; positivity
  have hpl := hp₀.le
  simp only [le_min_iff] at hpl
  obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := hpl
  have hCτ₀ : 0 < Cτ := zero_lt_one.trans_le hCτ
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min ϑB (p₀ / (2 * Cτ + 2 * (Cy + 1))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑB' : ϑ ≤ ϑB := by rw [hϑ]; exact min_le_left _ _
  have hϑQ : (2 * Cτ + 2 * (Cy + 1)) * ϑ ≤ p₀ := by
    rw [← le_div_iff₀' (by positivity), hϑ]; exact min_le_right _ _
  have r₁ : Cτ * (ϑ + ϑ) ≤ p₀ := by
    have h₁ : 0 ≤ 2 * (Cy + 1) * ϑ := by positivity
    linarith only [hϑQ, h₁]
  have r₂ : 2 * (Cy + 1) * ϑ ≤ p₀ := by
    have h₁ : 0 ≤ 2 * Cτ * ϑ := by positivity
    linarith only [hϑQ, h₁]
  have r₃ : ϑ ≤ p₀ := by
    have h₁ : 0 ≤ Cy * ϑ := by positivity
    linarith only [r₂, h₁, hϑ₀]
  refine ⟨ϑ, ϱ, hϑ₀, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hR' hsize hϱ hRM₁ hX he₁ heM₁ hsupp t ht htϑ U hU hops Z hZ Cm 𝔨 h𝔨 ϑ'
    hϑ'₀ hϑ' n hn 𝓔 _ _ I p hev hhol
  obtain rfl := hSL
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  -- the numbers of a step
  have hsk {k : ℕ} (hk : k ≤ n) : 0 ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 :=
    ⟨by positivity, by rw [div_le_one hnR]; exact_mod_cast hk⟩
  have hsn {k : ℕ} (hk : k ≤ n) : ‖(((k : ℝ) / n : ℝ) : ℂ)‖ * ϑ' ≤ p₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hsk hk).1]
    exact ((mul_le_mul_of_nonneg_right (hsk hk).2 hϑ'₀).trans_eq (one_mul ϑ')).trans (hϑ'.trans r₃)
  have hτ : Cτ * (t + ϑ') ≤ p₀ :=
    (mul_le_mul_of_nonneg_left (add_le_add htϑ hϑ') hCτ₀.le).trans r₁
  have hτ₀ : 0 ≤ Cτ * (t + ϑ') := by positivity
  -- the conditions of a step near `p`
  have hstate {k : ℕ} (hk : k ≤ n) : ∀ᶠ q in 𝓝 p,
      (∃ τ₀ ≤ p₀, IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig (I q).form (I q).config) ∧
        𝔖.IsFlowSource ν.rate ϑ' U (I q).move (I q).exponent ∧
        IsBaseRep 𝔖 hG ν.βd (Cτ * (t + ϑ')) (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z (I q) ((k : ℝ) / n : ℝ)
            (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k)))
          (𝔖.flowConfig hG Z (I q) ((k : ℝ) / n : ℝ)
            (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k)) :=
    hev.mono fun q ⟨⟨τ₀, hI⟩, hst⟩ ↦
      ⟨⟨τ₀, hI.le.trans (hϑ'.trans r₃), hI.isFlowBase.isBaseRep⟩, hI.isFlowSource,
        (hbase 𝔖 rfl hR' hsize hϱ hRM₁ hX hsupp ht (htϑ.trans hϑB') hU hZ hϑ'₀ (hϑ'.trans hϑB') hI
          (hsk hk).1 (hsk hk).2 (hst k hk)).1⟩
  have hone {k : ℕ} (hk : k ≤ n) (h : ℂ) (hg : ∀ x ∈ 𝔖.Y, AnalyticAt ℂ
      (fun q ↦ (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k x : Mat)) p) :=
    hstep 𝔖 rfl hR' hsize he₁ hsupp ht (htϑ.trans (r₃.trans p₄)) hU hZ h𝔨 (q₀ := p) (I := I)
      (g := fun q ↦ 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k)
      (s := (((k : ℝ) / n : ℝ) : ℂ)) (h := h) (δ := ν.rate) ((hsn hk).trans p₄) (hτ.trans p₄) hhol hg
      ((hstate hk).mono fun q ⟨⟨τ₀, h₁, h₂⟩, h₃⟩ ↦ ⟨⟨τ₀, h₁.trans p₄, h₂⟩, h₃⟩)
      (hops hτ₀ (hτ.trans p₁) (hstate hk).self_of_nhds.2.2)
  -- the transformation after `k` steps
  have hgauge : ∀ k ≤ n, ∀ x ∈ 𝔖.Y, AnalyticAt ℂ
      (fun q ↦ (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n k x : Mat)) p := by
    intro k
    induction k with
    | zero =>
      intro hk x hx
      have hz : (((0 : ℕ) : ℝ) / n : ℝ) = 0 := by rw [Nat.cast_zero, zero_div]
      obtain ⟨⟨τ₀, h₁, h₂⟩, h₃, h₄⟩ := (hstate hk).self_of_nhds
      obtain ⟨hdef, -, hdefM, -⟩ := hlift 𝔖 rfl hR' hsize he₁ hsupp ht (htϑ.trans (r₃.trans p₃)) hU hZ h₂
        (h₁.trans p₃) h₃ ((hsn hk).trans p₃) (hτ.trans p₃) h₄
      have hz' : ((((0 : ℕ) : ℝ) / n : ℝ) : ℂ) = 0 := by rw [hz, Complex.ofReal_zero]
      rw [hz'] at hdef hdefM
      have hdata (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
          (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
          AnalyticAt ℂ (fun q ↦ ((I q).dataAt 0 i b.1 b.2 : Mat)) p := by
        have h₅ : bondsIn (S.bondCells hi b) ⊆ bondsIn 𝔖.X :=
          (bondsIn_mono (H.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbY).1
            (Scales.mem_bondsWithin.1 hbY).2)).trans hYX
        exact FlowArgument.analyticAt_dataAt (s := fun _ ↦ (0 : ℂ)) hi (hhol.exponent i hi b hb hbY)
          analyticAt_const (hdef i hi b hb hbY) (fun b' hb' ↦ hhol.move b' (h₅ hb'))
          fun b' hb' ↦ hhol.config b' (h₅ hb')
      refine hcol.analyticAt_gauge (V := fun q ↦ (I q).config)
        (M := fun q ↦ 𝔖.D'.minimiserAt hG 𝔖.Y Z ((I q).dataAt 0))
        (g := fun q ↦ 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I q) n 0)
        (fun b hb ↦ hhol.config b (hYX hb))
        (fun b hb ↦ DomainSeq.analyticAt_minimiserAt (V := fun q ↦ (I q).dataAt 0) hcol hdefM hdata hb)
        (hev.mono fun q ⟨⟨τ₀, hI⟩, _⟩ b hb ↦ ?_) (fun x hx ↦ hev.mono fun q ⟨⟨τ₀, hI⟩, _⟩ ↦
          hI.isFlowBase.gauge_bc x hx) hx
      have h₅ := congrFun (congrFun (flowConfig_zero hG hI.isFlowBase) b.1) b.2
      rw [← h₅]
      exact ite_eq_left hb
    | succ k ih =>
      intro hk x hx
      have hk' : k ≤ n := by omega
      have h₁ := (hone hk' ((n : ℂ)⁻¹) (ih hk')).2 x hx
      have e₃ : (((k : ℝ) / n : ℝ) : ℂ) = (k : ℂ) / n := by push_cast; rfl
      rw [e₃] at h₁
      exact h₁
  refine fun k hk ↦ ⟨hgauge k hk, fun b hb ↦ ?_⟩
  -- the form over the base
  have hW := (hone hk 0 (hgauge k hk)).1 b hb
  refine analyticAt_logForm (U := fun q ↦ (I q).config) (hhol.config b hb) hW ?_
  obtain ⟨⟨τ₀, hI⟩, hst⟩ := hev.self_of_nhds
  have h₁ := (hst k hk).mul_norm_form_le hG hCy hϑ'₀ (hϑ'.trans (r₃.trans (p₂.trans (by norm_num))))
    (hsk hk).1 (hsk hk).2 hI.isFlowSource.norm_le (fun b hb ↦ by
      have h₂ := hI.norm_le b hb
      rw [mul_add] at h₂
      have h₃ : 0 ≤ S.spacing 0 * ‖(I p).form b.1 b.2‖ :=
        mul_nonneg (S.spacing_pos 0).le (norm_nonneg _)
      linarith only [h₂, h₃]) b hb
  have h₂ := (hst k hk).eq_expMul b hb
  obtain ⟨B, hB⟩ : ∃ B : Mat, B = logForm (I p).config (𝔖.flowConfig hG Z (I p) ((k : ℝ) / n : ℝ)
    (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I p) n k)) b.1 b.2 := ⟨_, rfl⟩
  rw [← hB] at h₁
  have h₃ : 𝔖.flowConfig hG Z (I p) ((k : ℝ) / n : ℝ)
      (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 (I p) n k) b.1 b.2 * ((I p).config b.1 b.2)⁻¹ =
        expU (Complex.I • ((S.spacing 0 : ℂ) • B)) := by
    rw [h₂, hB]
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • _) * (I p).config b.1 b.2 * _ = _
    rw [mul_inv_cancel_right, smul_smul]
  have h₄ : ‖(S.spacing 0 : ℂ) • B‖ ≤ 1 / 16 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    have h₅ : (Cy + 1) * ϑ' ≤ (Cy + 1) * ϑ := mul_le_mul_of_nonneg_left hϑ' (by positivity)
    linarith only [h₁, h₅, r₂, p₂]
  rw [h₃]
  exact (norm_expU_I_smul_sub_one_le_two_mul (h₄.trans (by norm_num))).trans_lt (by linarith only [h₄])

end CoreLean.WilsonLoop.LocalisedSetting
