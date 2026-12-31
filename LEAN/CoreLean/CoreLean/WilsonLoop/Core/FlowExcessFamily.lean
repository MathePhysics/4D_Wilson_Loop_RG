module

public import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.SegmentAnalytic

/-!
# The excess of the third configuration over a family

Core, `prop:chain-excess`, `prop:chain-membership`(iii): for a family of pairs which is holomorphic along the segment from `-i` to `i` and real at the real parameters near zero, the excess of the third configuration over its argument, with the forms of the second entry, is holomorphic on the segment and real at the real parameters.

## Main statements

* `DomainSeq.exists_family_isExcessOn`: **the excess over a family**.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {T X : Finset (Site S.size)} {hG : G.LieInput}

/-- **The excess over a family** (Core `prop:chain-excess`, `prop:chain-membership`(iii)): let the hypotheses of `DomainSeq.IsCurrentMove.isExcessOn_of_isCollarFlow` hold at every point of the segment from `-i` to `i`, with the bound `r(x)` for `N(𝔄(z); x)` and with the smallness `1/8192`, and let the base, the field of the flow, the argument, the last move, and the transformation `u(z)` be
holomorphic on the segment and real at the real `z` near zero.  Then the excesses `𝔡(z)` of `c₁(z)` over the arguments `e^{ia₀𝔄(z)}W₀(z)` and the forms `F(z)` of the second entries are holomorphic on the segment, real at the real `z` near zero, and have on the segment the bound of `prop:chain-excess`. -/
theorem DomainSeq.exists_family_isExcessOn {e' R' : ℕ} [NeZero R'] {he' : e' ≤ S.mT} {e'' R'' : ℕ} {he'' : e'' ≤ S.mT} {𝔖 : LocalisedSetting he'' R'' he' R'} {ν : FlowNumbers} {Cfl cg t₀ τ₀ M β : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {σ r t s : Site S.size → ℝ}
    (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R'' * S.L ^ e'') (ht₀ : 0 ≤ t₀) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t₀) (hrate : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCβ : 0 ≤ Cβ β) (hβ : 0 < β) (hβd : β ≤ ν.βd) (hβ₁ : β ≤ 1) (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T)
    (hX : ∀ x ∈ X, ∀ x', d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y) (hD : ∀ x ∈ X, D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) (hM : 0 ≤ M) (hσs : ∀ x ∈ X, 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ β) * σ x) ≤ 1)
    (hσm : ∀ x ∈ X, (Cfl + Cβ β) * σ x ≤ 1 / 8192) (hτ₀ : τ₀ ≤ 1 / 4096) (hMt : ∀ x ∈ X, M * t x ≤ 1 / 8192) (hr : ∀ x ∈ X, r x ≤ 1 / 8192) (ht₄ : ∀ x ∈ X, t x ≤ 1 / 4) (hts : ∀ x ∈ X, t x ≤ s x) (hts' : ∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, t (b.2 - unit _ μ) ≤ s b.2)
    -- the family on the segment
    {I : ℂ → FlowArgument N S} {y H 𝔄 : ℂ → Form1 N S.size} {g k u : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {V₂ c₁ : ℂ → Config N S.size}
    (h : ∀ v ∈ Set.Icc (-1 : ℝ) 1, D.IsCurrentMove hG T (V₂ (v * Complex.I)) t (H (v * Complex.I)) (k (v * Complex.I)) (c₁ (v * Complex.I))) (hfl : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t₀ τ₀ (I (v * Complex.I)) (y (v * Complex.I)) (g (v * Complex.I)))
    (hbase : ∀ v ∈ Set.Icc (-1 : ℝ) 1, IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig (I (v * Complex.I)).form (I (v * Complex.I)).config) (hV₂ : ∀ v ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn T (V₂ (v * Complex.I)) ((expMul (S.spacing 0 : ℂ) (y (v * Complex.I)) (I (v * Complex.I)).config).gauge (u (v * Complex.I))))
    (hu : ∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ x ∈ T, u (v * Complex.I) x ∈ G.lieCStabilizer) ∧ ∀ x ∈ X, ∀ Z, ‖Ad (u (v * Complex.I) x)⁻¹ Z‖ ≤ M * ‖Z‖) (h𝔄 : ∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, 𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ X, unitNorm (V.extend 1).toConfig (𝔄 (v * Complex.I)) (D.spacingAt x) x ≤ r x)
    (hσ : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate β (V.extend 1).toConfig (I (v * Complex.I)).move (I (v * Complex.I)).exponent x' ≤ σ x)
    -- holomorphic on the segment, and real at the real parameters near zero
    (hIa : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ ((I z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I)) (hya : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ y z b.1 b.2) (v * Complex.I))
    (hHa : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ H z b.1 b.2) (v * Complex.I)) (h𝔄a : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (v * Complex.I))
    (hua : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I))
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, (I x).config b.1 b.2 ∈ G.carrier ∧ y x b.1 b.2 ∈ G.lie ∧ H x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ x' ∈ X, u x x' ∈ G.carrier) :
    ∃ (𝔡 : ℂ → Form1 N S.size) (F : ℂ → SecondEntryForms N S.size),
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, D.IsExcessOn hG X β (V.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config) (I (v * Complex.I)).config
        (fun x ↦ 8 * (M * t x + (Cfl + Cβ β) * σ x + r x) + 5125 * N * ((Cfl + Cβ β) * σ x) + 2 * M * s x) (𝔡 (v * Complex.I)) (F (v * Complex.I)) ∧
        EqOnBondsIn X (c₁ (v * Complex.I)) ((expMul (S.spacing 0 : ℂ) (𝔡 (v * Complex.I)) (expMul (S.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config)).gauge fun x ↦ k (v * Complex.I) x * u (v * Complex.I) x)) ∧
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) (v * Complex.I)) ∧ SecondEntryForms.IsAnalyticOn X F (v * Complex.I)) ∧ ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, 𝔡 x b.1 b.2 ∈ G.lie) ∧ (F x).IsRealOn G X := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hXY : X ⊆ 𝔖.Y := fun x hx ↦ hX x hx x (by simp [d1, cd_zero])
  have h₀ (x : Site S.size) : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  -- the last move with the transformation, and the sizes of the three forms
  obtain ⟨H', hH'⟩ : ∃ H' : ℂ → Form1 N S.size, ∀ z μ x, H' z μ x = Ad (u z x)⁻¹ (H z μ x) := ⟨fun z μ x ↦ Ad (u z x)⁻¹ (H z μ x), fun _ _ _ ↦ rfl⟩
  have hexc (z : ℂ) (μ : Fin 4) (x : Site S.size) : excessForm S (u z) (H z) (y z) (𝔄 z) μ x = excessForm S 1 (H' z) (y z) (𝔄 z) μ x := by
    simp only [excessForm, movedForm, AdF1, Pi.one_apply, inv_one, Ad_one, hH']
  have hsize : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, S.spacing 0 * ‖H' (v * Complex.I) b.1 b.2‖ ≤ 1 / 8192 ∧ S.spacing 0 * ‖y (v * Complex.I) b.1 b.2‖ ≤ 1 / 8192 ∧ S.spacing 0 * ‖𝔄 (v * Complex.I) b.1 b.2‖ ≤ 1 / 8192 := by
    intro v hv b hb
    have hbX := (mem_bondsIn.1 hb).1
    refine ⟨?_, ?_, ?_⟩
    · have h₁ := (h v hv).size_le b.2 (mem_bondsIn.1 (hXT _ hbX 0)).1
      have h₂ := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H (v * Complex.I) μ b.2) b.1) (D.spacingAt_pos b.2).le).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans h₁)
      rw [hH']
      have h₃ := mul_le_mul_of_nonneg_left ((hu v hv).2 _ hbX (H (v * Complex.I) b.1 b.2)) (D.spacingAt_pos b.2).le
      refine ((mul_le_mul_of_nonneg_right (h₀ _) (norm_nonneg _)).trans h₃).trans (Eq.trans_le ?_ ((mul_le_mul_of_nonneg_left h₂ hM).trans (hMt _ hbX)))
      ring
    · have h₁ := (hfl v hv).unitNorm_add_unitHolder_le hrate hCfl hβ hβd (hXY hbX) (hσ v hv _ hbX)
      have h₂ := mul_norm_le_unitNorm (U := (V.extend 1).toConfig) (c := y (v * Complex.I)) (x := b.2) (𝔖.D.spacingAt_pos b.2).le b.1
      exact (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans (h₂.trans (((le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans h₁).trans (hσm _ hbX)))
    · exact (mul_le_mul_of_nonneg_right (h₀ _) (norm_nonneg _)).trans ((mul_norm_le_unitNorm (D.spacingAt_pos b.2).le b.1).trans (((h𝔄 v hv).2 _ hbX).trans (hr _ hbX)))
  have hH'a : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ H' z b.1 b.2) (v * Complex.I) := fun v hv b hb ↦ by
    simp only [hH']
    exact analyticAt_Ad_inv (hua v hv _ (mem_bondsIn.1 hb).1) (hHa v hv b hb)
  have h𝔡a : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ excessForm S (u z) (H z) (y z) (𝔄 z) b.1 b.2) (v * Complex.I) := fun v hv b hb ↦ by
    simp only [hexc]
    obtain ⟨h₁, h₂, h₃⟩ := hsize v hv b hb
    exact analyticAt_excessForm (hH'a v hv b hb) (hya v hv b hb) (h𝔄a v hv b hb) (h₁.trans (by norm_num)) (h₂.trans (by norm_num)) (h₃.trans (by norm_num))
  have hUa : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ (expMul (S.spacing 0 : ℂ) (𝔄 z) (I z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I) := fun v hv b hb ↦ analyticAt_expMul (h𝔄a v hv b hb) (hIa v hv b hb)
  refine ⟨fun z ↦ excessForm S (u z) (H z) (y z) (𝔄 z), fun z ↦ .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig (I z).config (y z) + moveEntryForms S hG (excessForm S (u z) (H z) (y z) (𝔄 z)) (expMul (S.spacing 0 : ℂ) (𝔄 z) (I z).config) (y z) (I z).config, fun v hv ↦ ?_, fun v hv ↦ ⟨h𝔡a v hv, ?_⟩, ?_⟩
  · have key := (h v hv).isExcessOn_of_isCollarFlow (hfl v hv) (hbase v hv) hGc hRM ht₀ hV hrate hCfl hCβ hβ hβd hβ₁ hXT hX hD (hV₂ v hv) (hu v hv).1 hM (hu v hv).2 (h𝔄 v hv).1 (fun x hx ↦ (((h𝔄 v hv).2 x hx).trans (hr x hx)).trans (by norm_num)) (hσ v hv) hσs (fun x hx ↦ (hσm x hx).trans (by norm_num)) hτ₀
      (fun x hx ↦ (hMt x hx).trans (by norm_num)) ht₄ hts hts'
    exact ⟨key.1.mono fun x hx ↦ by linarith only [(h𝔄 v hv).2 x hx], key.2⟩
  · exact (SecondEntryForms.isAnalyticOn_ofMove _ hG _ (hIa v hv) (hya v hv)).add (SecondEntryForms.isAnalyticOn_moveEntryForms hG (h𝔡a v hv) (hUa v hv) (hya v hv) (hIa v hv))
  · -- the values at a real parameter
    have hs' : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), ∀ b ∈ bondsIn X, S.spacing 0 * ‖H' z b.1 b.2‖ < 1 / 4096 ∧ S.spacing 0 * ‖y z b.1 b.2‖ < 1 / 4096 ∧ S.spacing 0 * ‖𝔄 z b.1 b.2‖ < 1 / 4096 := by
      refine (Filter.eventually_all_finset _).2 fun b hb ↦ ?_
      obtain ⟨h₁, h₂, h₃⟩ := hsize 0 h0 b hb
      exact (((hH'a 0 h0 b hb).continuousAt.norm.const_mul _).eventually_lt_const (h₁.trans_lt (by norm_num))).and ((((hya 0 h0 b hb).continuousAt.norm.const_mul _).eventually_lt_const (h₂.trans_lt (by norm_num))).and (((h𝔄a 0 h0 b hb).continuousAt.norm.const_mul _).eventually_lt_const (h₃.trans_lt (by norm_num))))
    filter_upwards [hreal, hx.eventually hs'] with x h₁ h₂
    have h𝔡 : ∀ b ∈ bondsIn X, excessForm S (u x) (H x) (y x) (𝔄 x) b.1 b.2 ∈ G.lie := fun b hb ↦ by
      obtain ⟨a₁, a₂, a₃⟩ := h₂ b hb
      obtain ⟨b₁, b₂, b₃, b₄⟩ := h₁.1 b hb
      rw [hexc]
      refine excessForm_mem_lie hG ?_ b₂ b₄ a₁.le a₂.le a₃.le
      rw [hH']
      exact (SFBounds.Ad_mem_lie_iff (inv_mem (h₁.2 _ (mem_bondsIn.1 hb).1)) _).2 b₃
    exact ⟨h𝔡, (SecondEntryForms.isRealOn_ofMove (S.spacing 0) hG (V.extend 1).isGField_toConfig (fun b hb ↦ (h₁.1 b hb).1) fun b hb ↦ (h₁.1 b hb).2.1).add hG
      (SecondEntryForms.isRealOn_moveEntryForms hG h𝔡 (fun b hb ↦ expMul_apply_mem_carrier _ (h₁.1 b hb).2.2.2 (h₁.1 b hb).1) (fun b hb ↦ (h₁.1 b hb).2.1) fun b hb ↦ (h₁.1 b hb).1)⟩

end CoreLean.WilsonLoop

end
