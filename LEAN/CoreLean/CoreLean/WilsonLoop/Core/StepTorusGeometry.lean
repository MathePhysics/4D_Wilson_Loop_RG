module

public import CoreLean.WilsonLoop.Core.StepWorld
public import CoreLean.WilsonLoop.Core.SequenceTruncate

@[expose] public section

/-!
# The geometry of the step on the torus

Core, `def:step-setting`, `thm:small-field-step`: the step of the order `n` on the torus has the domains `Ω_1 = ⋯ = Ω_{n+1} = 𝕋`, the torus as its support, and the trivial data, for which the
background is the trivial field.

* `StepWorld.exists_torus`: this geometry exists for the reference sequence of the step.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ}

/-- The unit `a_n` of a scale below `k` is at most `1/L`. -/
theorem _root_.CoreLean.Lattices.SeqDom.L_mul_sp_le_one (S : SeqDom) (hn : n < S.k) : (S.L : ℝ) * sp S.L S.k n ≤ 1 := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rw [← sp_succ]
  show (S.L : ℝ) ^ (n + 1) * ((S.L : ℝ) ^ S.k)⁻¹ ≤ 1
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ (pow_le_pow_right₀ hL hn) (pow_nonneg (zero_le_one.trans hL) _)

/-- **The geometry of the step on the torus** (Core, `thm:small-field-step`), for the reference sequence of the step and the trivial data. -/
theorem StepWorld.exists_torus (𝒲 : StepWorld Φ) (hk : n < C.k) (hD : Φ.D₀ = .torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk) :
    ∃ 𝒯 : 𝒲.Torus n, 𝒯.geo.D.U = (fun _ _ => 1) ∧ 𝒯.geo.D.ε₁ = 0 ∧ 𝒯.ΩD = univ ∧ 𝒯.geo.IsTorus := by
  have hs := 𝒲.setting
  have hΩ : ∀ j ≤ n + 1, Φ.D₀.Ω j = Finset.univ := fun j hj => by rw [hD]; exact DomainSeq.torus_Ω_of_le hj
  have hΩ' : ∀ j ≤ n + 1, Φ.D₀.toSeqDom.Ω j = univ := fun j hj => (congrArg C.toScales.toTorus (hΩ j hj)).trans Scales.toTorus_univ
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hL1 : (1 : ℝ) < C.L := by exact_mod_cast (show 1 < C.L by omega)
  have hM1 : 1 ≤ C.L ^ C.eM := Nat.one_le_pow _ _ C.L_pos
  have hmc : C.L ^ 𝒲.ν.mc ≤ C.L ^ C.eM := (Nat.le_mul_of_pos_left _ (by omega)).trans 𝒲.block_le
  have hLM : C.L ≤ C.L ^ C.eM :=
    calc C.L ≤ 2 * (27 + C.L) * C.L ^ 𝒲.ν.mc := (by omega : C.L ≤ 2 * (27 + C.L)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ C.L_pos))
      _ ≤ C.L ^ C.eM := 𝒲.block_le
  have hRM : 2 * C.L ≤ Φ.R₁ * C.L ^ C.eM := Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans 𝒲.R27) hLM
  have hpair : Φ.D₀.toSeqDom.pairSupport = univ := eq_univ_of_forall fun x =>
    ⟨Φ.D₀.toSeqDom.ef x, by rw [hΩ' 1 (by omega)]; exact mem_univ _, by
      rw [dist_self]; exact mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos Φ.D₀.toSeqDom.Lpos 1).le⟩
  have hεa := Φ.c.minimiser.a₁v_pos.le
  let W : Φ.D₀.Support Φ.c.minimiser.eM₁ hs.eM₁_le Φ.c.minimiser.R₂ := DomainSeq.Support.univ _ _ _ _
  have hO : MinimalOrbit Φ.c.hr Φ.D₀ W.sites Φ.c.hG Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ :=
    (hs.isMinimalOrbit.minimiserHyp (hs.fits hs.eMc_le_eM (Nat.pos_of_ne_zero (NeZero.ne Φ.R₁)) Φ.D₀) W).minimalOrbit.mono le_rfl 𝒲.minB₃
  have hW : W.IsStepSupport Φ.c.hr Φ.c.hG Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc 1 0 n 𝒲.ν.mc 𝒲.ν.mw 𝒲.ν.RW univ :=
    { step := ⟨hk, fun j hj => (congrArg C.toScales.toTorus (by rw [hD]; exact DomainSeq.torus_Ω_of_lt hj)).trans Scales.toTorus_empty, hmc, 𝒲.R27⟩
      torus := by
        have h1 := Φ.D₀.toSeqDom.L_mul_sp_le_one hk
        have h2 : (49 : ℝ) ≤ C.L := by exact_mod_cast hL49
        have h3 : 49 * sp C.L C.k n ≤ 1 := (mul_le_mul_of_nonneg_right h2 (Lattices.sp_pos C.L_pos n).le).trans h1
        have h4 : (0 : ℝ) ≤ ((C.L ^ C.eM : ℕ) : ℝ) := Nat.cast_nonneg _
        have h5 : (10 : ℝ) * ((C.L ^ C.eM : ℕ) : ℝ) ≤ (C.L : ℝ) ^ C.mT := by exact_mod_cast 𝒲.wide.le
        show 32 * (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n) ≤ 2 * (C.L : ℝ) ^ C.mT
        have h6 : ((C.L ^ C.eM : ℕ) : ℝ) * (49 * sp C.L C.k n) ≤ ((C.L ^ C.eM : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 h4
        have h7 : 0 ≤ ((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n := mul_nonneg h4 (Lattices.sp_pos C.L_pos n).le
        linarith only [h4, h5, h6, h7]
      wide := 𝒲.wide
      isWide := Or.inl rfl
      cells := Or.inl rfl
      support := by rw [hpair]; exact isWalkSupport_univ _ _ _ _ _
      near := fun _ _ _ _ => Finset.mem_univ _
      one_le_eM₁ := (by norm_num : 1 ≤ 2).trans Φ.c.minimiser.two_le_eM₁
      two_le_R₂ := (by have := C.L_pos; omega : 2 ≤ 21 * C.L).trans Φ.c.minimiser.twentyOne_mul_le_R₂
      two_mul_L_le := hRM
      minimalOrbit := hO
      isRegularData := isRegularData_one Φ.c.hr _ _
      nonneg := le_rfl
      le_a₁v := hεa
      four_mul_le := (mul_zero _).trans_le hεa
      one_le_B₃ := Φ.c.minimiser.one_le_B₃.trans 𝒲.minB₃
      B₃_mul_le := (mul_zero _).trans_le (Φ.c.minimiser.a₀v_pos.le.trans Φ.c.minimiser.a₀v_le_regAvgSmallConst)
      a₀v_nonneg := Φ.c.minimiser.a₀v_pos.le
      a₀v_le := Φ.c.minimiser.a₀v_le_regAvgSmallConst
      le_εBF := 𝒲.εBF_nonneg
      B₃_mul_le_cloc := (mul_zero _).trans_le 𝒲.cloc_nonneg }
  -- the least integer `N_t`
  have hNt : {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀}.Nonempty := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt Φ.c.ᾱ₀⁻¹ hL1
    exact ⟨i, inv_le_of_inv_le₀ 𝒲.ᾱ₀_pos hi.le⟩
  let S := Φ.D₀.toSeqDom
  let OD : OldTermData S n :=
    { Λ := fun j => S.Ω j
      Λ_sub := fun j _ _ => ⟨S.Ω_succ j, subset_rfl⟩
      Zs := fun j => S.TL j ∩ S.Ω j
      Zs_sub := fun _ => subset_rfl
      Zs_contains := fun j => inter_subset_inter_right _ (S.Ω_succ j)
      φ := fun j x => if S.ef x ∈ S.Ω j then 1 else 0
      φ_mem := fun j x => by split_ifs <;> norm_num
      φ_out := fun j x hx => ite_eq_right hx
      φ_one := fun j x hx => ite_eq_left (S.Ω_succ j hx)
      Nt := sInf {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀} }
  refine ⟨⟨_, W, 1, 0, univ, hW, OD, ⟨Nat.sInf_mem hNt, fun i hi => Nat.sInf_le hi⟩, hΩ' _ le_rfl⟩, ?_, rfl, rfl, ⟨hΩ', ?_, rfl, ?_⟩⟩
  · -- the background of the trivial data
    have h1 : axialMinimiser Φ.c.hr Φ.D₀ W.sites Φ.c.hG (TransportRule.mean C.toScales Φ.c.hr Φ.c.hG) Φ.c.a₀v Φ.c.a₁v 1 = 1 :=
      axialMinimiser_one hRM DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ hO Φ.c.minimiser.a₀v_pos.le hεa (TransportRule.mean_transportsOne _ _)
    show W.stepConfig Φ.c.hr Φ.c.hG Φ.c.a₀v Φ.c.a₁v 1 = _
    rw [DomainSeq.Support.stepConfig, h1, SupportField.toConfig_extend_one_one]
    exact Config.cast_one _
  · exact hΩ' _ le_rfl
  · exact ⟨fun j _ hj => hΩ' j (by omega), fun j _ hj => (congrArg (S.TL j ∩ ·) (hΩ' j (by omega))).trans (inter_univ _), fun j _ hj x =>
      ite_eq_left ((hΩ' j (by omega)).symm ▸ mem_univ _)⟩

end CoreLean.WilsonLoop

end
