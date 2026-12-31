module

public import CoreLean.WilsonLoop.Core.RPartLink
public import CoreLean.WilsonLoop.Core.SegmentFamily
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.TrivialCoordinates

/-!
# The pairs of a chain over a family of excesses

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`, `prop:membership-chain`: the configurations `e^{ia₀𝔡(z)}𝐔(z)` over a family of arguments `𝐔(z)` and of excesses `𝔡(z)`, holomorphic along the segment from `-i` to `i` and real at the real parameters near zero, have holomorphic forms, real at the real parameters, with which they satisfy the explicit conditions of a smaller scale at
every point of the segment.

## Main statements

* `exists_family_of_isExcessOn`: **the family of the pairs of a chain**.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks PairConcrete AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀] {S : Scales} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R}

/-- **The family of the pairs of a chain** (Core, `prop:chain-membership`(iii), `prop:membership-chain`): let the arguments `𝐔(z)` with the currents of their bases `W₀(z)` satisfy on the segment from `-i` to `i` the explicit conditions for the scale `n` on `Y ⊇ X` with the forms `P(z)`, and let `𝔡(z)` be excesses on `X` with the bound `ρ` and the second forms `F(z)`, in the setting of
`ExplicitConditions.of_isExcessOn`.  Let all of them be holomorphic on the segment and real at the real `z` near zero.  Then there are configurations `W(z)`, equal to `e^{ia₀𝔡(z)}𝐔(z)` on the bonds of `X`, which are holomorphic on the segment, have the holomorphic forms `P(z)` with the excess, real at the real `z` near zero, and satisfy with them and with their currents the explicit
conditions for the scale `j` on `X` at every point of the segment.  For `j < n` these hold with the factors `θc_{j,i} - ⅛θβ2^{-(n-i)}`, which leave the room of a rotation. -/
theorem exists_family_of_isExcessOn (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (hG : G.LieInput) {β βd θ CJ Cα : ℝ} {ρ₀ ρ₁ : ℕ → ℝ} {n j : ℕ} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {U : Config N C.size}
    (hL : 28 ≤ C.L) (hN : 4 < C.size) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) (hβd : 0 ≤ βd) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hgr₀ : RadiusGrowth ρ₀) (hgr₁ : RadiusGrowth ρ₁) (hα : ∀ i, ρ₀ i ≤ Cα * ρ₁ i)
    (hsm₀ : ∀ i, √N * ρ₀ i ≤ 1 / 512) (hsm₁ : ∀ i, ρ₁ i ≤ 1 / 1024) (hΩ : Ω 0 = Set.univ) {X : Finset (Site C.size)} (hXY : C.toTorus X ⊆ Y) {ρ : Site C.size → ℝ} (hρs : ∀ x ∈ X, ρ x ≤ 1 / 1024) (hjn : j ≤ n) {Ω' : ℕ → Finset (Site C.size)}
    (hlay : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω' j X i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) → i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      (i = m → 20 * CJ * Cα * ρ x ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * ρ₀ m) ∧ (i < m → 20 * CJ * Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * ρ₀ i))
    -- the family
    {Ub W₀ : ℂ → Config N C.size} {A' 𝔡 : ℂ → Form1 N C.size} {P : ℂ → BaseForms N D₀.toSeqDom} {F : ℂ → SecondEntryForms N C.size} (hPA : ∀ z, (P z).A = Form1.cast D₀.size_eq_N0 (A' z))
    (h : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G βd Ω n Y (fun m ↦ θ * layerFactor β n m) ρ₀ ρ₁ CJ ((Ub (y * Complex.I)).cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (current (C.spacing 0 : ℂ) hG (W₀ (y * Complex.I)))) (U.cast D₀.size_eq_N0)
      (P (y * Complex.I)).A (P (y * Complex.I)).K (P (y * Complex.I)).ψ (P (y * Complex.I)).p)
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, D.IsExcessOn hG X βd U (Ub (y * Complex.I)) (W₀ (y * Complex.I)) ρ (𝔡 (y * Complex.I)) (F (y * Complex.I)))
    -- holomorphic on the segment, and real at the real parameters near zero
    (hUa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ (Ub z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (h𝔡a : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) (y * Complex.I))
    (hPa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt Y P (y * Complex.I)) (hFa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, SecondEntryForms.IsAnalyticOn X F (y * Complex.I))
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, Ub x b.1 b.2 ∈ G.carrier ∧ 𝔡 x b.1 b.2 ∈ G.lie) ∧ FormsReal G Y (P x) ∧ (F x).IsRealOn G X) :
    ∃ W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom), letI E z := (P z).withExcess D₀ (A' z) (𝔡 z) (F z)
      (∀ z, ∀ b ∈ bondsIn X, W z b.1 (b.2.cast D₀.size_eq_N0) = expMul (C.spacing 0 : ℂ) (𝔡 z) (Ub z) b.1 b.2) ∧ (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) (C.toTorus X) E (y * Complex.I)) ∧ (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G (C.toTorus X) (E x)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G βd (fun l ↦ C.toTorus (Ω' l)) j (C.toTorus X) (fun i ↦ if j < n then θ * layerFactor β j i else layerFactorPlus θ β n i) ρ₀ ρ₁ CJ (W (y * Complex.I)) (current (aC D₀.toSeqDom) hG (W (y * Complex.I))) (U.cast D₀.size_eq_N0)
        (E (y * Complex.I)).A (E (y * Complex.I)).K (E (y * Complex.I)).ψ (E (y * Complex.I)).p) ∧
      (j < n → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G βd (fun l ↦ C.toTorus (Ω' l)) j (C.toTorus X) (fun i ↦ θ * layerFactor β j i - θ * β / 8 * 2⁻¹ ^ (n - i)) ρ₀ ρ₁ CJ (W (y * Complex.I)) (current (aC D₀.toSeqDom) hG (W (y * Complex.I))) (U.cast D₀.size_eq_N0)
        (E (y * Complex.I)).A (E (y * Complex.I)).K (E (y * Complex.I)).ψ (E (y * Complex.I)).p) := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : ℂ → Config N C.size, ∀ z μ x, V z μ x = if (μ, x) ∈ bondsIn X then expMul (C.spacing 0 : ℂ) (𝔡 z) (Ub z) μ x else 1 := ⟨_, fun _ _ _ ↦ rfl⟩
  have hVX (z) : EqOnBondsIn X (V z) (expMul (C.spacing 0 : ℂ) (𝔡 z) (Ub z)) := fun b hb ↦ (hV _ _ _).trans (ite_eq_left hb)
  have h₀ := C.spacing_pos 0
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbY {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn X) : b.2.cast D₀.size_eq_N0 ∈ bondsOf (fineSet D₀.toSeqDom Y) b.1 := by
    have h₁ := (cast_mem_bondsOf_fineSet_iff (D₀.ef_preimage_toTorus X)).2 hb
    exact ⟨hXY h₁.1, hXY h₁.2⟩
  -- the sizes of the two forms
  have hs : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, C.spacing 0 * ‖𝔡 (y * Complex.I) b.1 b.2‖ + C.spacing 0 * ‖A' (y * Complex.I) b.1 b.2‖ ≤ 1 / 512 := by
    intro y hy b hb
    have hbX := (mem_bondsIn.1 hb).1
    have h₁ := ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans (mul_norm_le_unitNorm (D.spacingAt_pos b.2).le b.1)).trans (((hF y hy).unitNorm_le b.2 hbX).trans (hρs _ hbX))
    obtain ⟨m, hm, -⟩ := exists_inLayer (S := D₀.toSeqDom) hΩ n (b.2.cast D₀.size_eq_N0)
    have h₂ := (h y hy).form_sup m _ hm b.1 (hbY hb)
    rw [hPA, Form1.cast_apply_cast, D₀.sp_toSeqDom] at h₂
    have h₃ : θ * layerFactor β n m * ρ₁ m ≤ 1 / 1024 := (mul_le_of_le_one_left (hρ₁ m) ((mul_le_of_le_one_left (layerFactor_nonneg (by linarith only [hβ]) n m) hθ₁).trans (layerFactor_le_one hβ₀ n m))).trans (hsm₁ m)
    have h₄ := (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le m)) (norm_nonneg (A' (y * Complex.I) b.1 b.2))).trans (h₂.trans h₃)
    linarith only [h₁, h₄]
  -- the values of the configurations
  have hVc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, V (y * Complex.I) μ x ∈ G.complexified := by
    intro y hy μ x
    rw [hV]
    split_ifs with hb
    · have h₁ := (h y hy).pair_mem μ (x.cast D₀.size_eq_N0)
      rw [Config.cast_apply_cast] at h₁
      exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _ ((hF y hy).form_mem _ hb)) h₁
    · exact one_mem _
  refine ⟨fun z ↦ (V z).cast D₀.size_eq_N0, fun z b hb ↦ ?_, fun y hy μ x ↦ ?_, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_, fun hjn' y hy ↦ ?_⟩
  · exact (Config.cast_apply_cast _ _ _ _).trans (hVX z b hb)
  · obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    simp only [Config.cast_apply_cast, hV]
    by_cases hb : (μ, x) ∈ bondsIn X
    · simp only [ite_eq_left hb]
      exact (analyticAt_expU (h𝔡a y hy _ hb) (Complex.I * (C.spacing 0 : ℂ))).fun_mul (hUa y hy _ hb)
    · simp only [ite_eq_right hb]
      exact analyticAt_const
  · exact formsAnalyticAt_withExcess D₀ hXY (hPa y hy) hPA (h𝔡a y hy) (hFa y hy) fun b hb ↦ (hs y hy b hb).trans (by norm_num)
  · -- the values at a real parameter
    have hs' : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), ∀ b ∈ bondsIn X, C.spacing 0 * ‖𝔡 z b.1 b.2‖ + C.spacing 0 * ‖A' z b.1 b.2‖ < 1 / 10 := by
      refine (Filter.eventually_all_finset _).2 fun b hb ↦ ?_
      have hA := (hPa 0 h0).A b.1 _ (hbY hb)
      simp only [hPA, Form1.cast_apply_cast] at hA
      exact (((h𝔡a 0 h0 b hb).continuousAt.norm.const_mul _).add (hA.continuousAt.norm.const_mul _)).eventually_lt_const ((hs 0 h0 b hb).trans_lt (by norm_num))
    filter_upwards [hreal, hx.eventually hs'] with x h₁ h₂
    refine ⟨fun μ y ↦ ?_, formsReal_withExcess D₀ hG hXY h₁.2.1 (hPA x) (fun b hb ↦ (h₁.1 b hb).2) h₁.2.2 h₂⟩
    obtain ⟨y, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
    rw [Config.cast_apply_cast, hV]
    split_ifs with hb
    exacts [expMul_apply_mem_carrier (C.spacing 0) (h₁.1 _ hb).2 (h₁.1 _ hb).1, one_mem _]
  · have key := ExplicitConditions.of_isExcessOn D₀ hG hL hN hθ hθ₁ hβ₀ hβ hβd hCJ hCα hρ₀ hρ₁ hgr₀ hgr₁ hα hsm₀ hsm₁ (hPA _ ▸ h y hy) hΩ hXY (hF y hy) (fun _ _ ↦ rfl) hρs hjn hlay (V := V (y * Complex.I)) (J' := current (C.spacing 0 : ℂ) hG (V (y * Complex.I))) (hVc y hy) (hVX _)
      fun b hb ↦ current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG (hVX _) hb
    rw [form1_cast_current] at key
    rw [aC, D₀.a0_toSeqDom]
    exact key
  · have key := ExplicitConditions.of_isExcessOn_room D₀ hG hL hN hθ hθ₁ hβ₀ hβ hβd hCJ hCα hρ₀ hρ₁ hgr₀ hgr₁ hα hsm₀ hsm₁ (hPA _ ▸ h y hy) hΩ hXY (hF y hy) (fun _ _ ↦ rfl) hρs hjn' hlay (V := V (y * Complex.I)) (J' := current (C.spacing 0 : ℂ) hG (V (y * Complex.I))) (hVc y hy) (hVX _)
      fun b hb ↦ current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG (hVX _) hb
    rw [form1_cast_current] at key
    rw [aC, D₀.a0_toSeqDom]
    exact key

end CoreLean.WilsonLoop

end
