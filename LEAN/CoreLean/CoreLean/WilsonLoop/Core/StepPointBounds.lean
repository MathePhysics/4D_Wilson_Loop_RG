module

public import CoreLean.WilsonLoop.Core.FlowStepCurve
public import CoreLean.WilsonLoop.Core.DeterminingBlockSites
public import CoreLean.WilsonLoop.Core.MoveCharts
public import CoreLean.WilsonLoop.Core.GaugeFieldCones
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeInputs

/-!
# The derivative of the axial gauge at a base of the localised sequence

For a base `W = e^{ia₀A}U` over a reference field the derivative `Λ_W K` of the transformation of the
gauged moves of `W` is in `𝔤^c`, or in `𝔤` for real forms, and at `x` it is at most `C sup b‖K‖` over
the sites of the block of `x` (Core,
`lem:collar-flow`, "Three linear maps").

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_moveGaugeDeriv_bounds`.

## References

* Core `lem:collar-flow`, `lem:gauged-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SmallFieldBlocks SequenceIndex PairConcrete WalkLocal RetainedGauge RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **The bound of `Λ_W`** (Core, `lem:collar-flow`, "Three linear maps"; `lem:gauged-bound`).  There are
`c₀ > 0` and `C` which depend on `G` and `L` only, such that for a reference field `U` with a constant
`t ≤ c₀` and a form `A` with values in `𝔤^c` and `b‖A‖ ≤ c₀` on `Y'`, the derivative `Λ_W K` at `W = e^{ia₀A}U` is
in `𝔤^c` and at most `C m` at a site `x` of `Y'`, for every form `K` with values in `𝔤^c` and `b‖K‖ ≤ m`
at the sites of `Y'` in the block of `x`.  It is in `𝔤` if `A` and `K` are. -/
theorem exists_moveGaugeDeriv_bounds (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L →
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {t : ℝ}, 0 ≤ t →
      t ≤ c₀ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U → ∀ {A K : Form1 N S.size},
      (∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC) → (∀ b ∈ bondsIn 𝔖.Y, K b.1 b.2 ∈ G.lieC) →
      (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ c₀) → ∀ {m : ℝ}, 0 ≤ m → ∀ x ∈ 𝔖.Y,
      (∀ y ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq y = bc 𝔖.D'.toDomSeq x → ∀ μ,
        𝔖.D'.spacingAt y * ‖K μ y‖ ≤ m) →
      moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          (K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) ∈
        G.lieC ∧
      ‖moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          (K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)‖ ≤
        C * m ∧
      ((∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lie) → (∀ b ∈ bondsIn 𝔖.Y, K b.1 b.2 ∈ G.lie) →
        moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          (K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) ∈
        G.lie) := by
  obtain ⟨ρ, C, hρ, hC, hcharts⟩ := exists_hasMoveCharts (N := N) G ((L - 1) / 2) (by omega)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨min ρ (ρ / (L : ℝ) ^ 2), C, by positivity, hC, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hRM hcol e₁ he₁ t ht htc U hU A K hA hK hAs m hm x hx hKs
  subst hSL
  have hn := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  have hRM₁ : 2 * S.L ≤ (R' * S.L ^ (e' - e₁)) * S.L ^ e₁ :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hcol₁ : (𝔖.D'.reblock e₁ he₁).HasCollar 𝔖.Y := hcol
  have htρ : (S.L : ℝ) ^ 2 * t ≤ ρ :=
    (le_div_iff₀' (by positivity)).1 (htc.trans (min_le_right _ _))
  have hh : SequenceAverages.hS (𝔖.D'.reblock e₁ he₁).toSeqDom = (S.L - 1) / 2 := by
    have h : S.L = 2 * SequenceAverages.hS (𝔖.D'.reblock e₁ he₁).toSeqDom + 1 :=
      SequenceAverages.L_eq (𝔖.D'.reblock e₁ he₁).toSeqDom
    omega
  -- the truncated forms
  obtain ⟨T, hT⟩ : ∃ T : Form1 N S.size → Form1 N (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom),
    T = fun B ↦ Form1.cast hn (fun (μ : Fin 4) (z : Site S.size) ↦
      if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then B μ z else 0) := ⟨_, rfl⟩
  have hcut (B : Form1 N S.size) : (𝔖.cutConfig (U.extend 1).toConfig B).cast hn =
      AverageHolo.moveC ((U.extend 1).toConfig.cast hn)
        (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T B) := by
    rw [hT]; exact 𝔖.cutConfig_cast_eq (he₁ := he₁) rfl hn (U.extend 1).toConfig B
  have hTval (B : Form1 N S.size) (μ : Fin 4) (y : Site S.size) :
      T B μ (y.cast hn) = if y ∈ 𝔖.Y ∧ y + unit S.size μ ∈ 𝔖.Y then B μ y else 0 := by
    rw [hT]; exact Form1.cast_apply_cast hn _ μ y
  have hTl (B : Form1 N S.size) (hB : ∀ b ∈ bondsIn 𝔖.Y, B b.1 b.2 ∈ G.lieC) (μ : Fin 4)
      (z : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) : T B μ z ∈ G.lieC := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    rw [hTval]
    split_ifs with h
    · exact hB (μ, y) (mem_bondsIn.2 h)
    · exact (G.lieCSubmodule hG).zero_mem
  have hTr (B : Form1 N S.size) (hB : ∀ b ∈ bondsIn 𝔖.Y, B b.1 b.2 ∈ G.lie) (μ : Fin 4)
      (z : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) : T B μ z ∈ G.lie := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    rw [hTval]
    split_ifs with h
    · exact hB (μ, y) (mem_bondsIn.2 h)
    · exact G.zero_mem_lie
  have hsp (y : Site S.size) : vectorBlockSpacing (𝔖.D'.reblock e₁ he₁).toSeqDom (y.cast hn) =
      𝔖.D'.spacingAt y :=
    (DomainSeq.spacingAt_eq_vectorBlockSpacing (D := 𝔖.D'.reblock e₁ he₁) y).symm
  have hTs (B : Form1 N S.size) {q : ℝ} (hq : 0 ≤ q)
      (hB : ∀ y ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt y * ‖B μ y‖ ≤ q) (μ : Fin 4)
      (z : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) :
      vectorBlockSpacing (𝔖.D'.reblock e₁ he₁).toSeqDom z * ‖T B μ z‖ ≤ q := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    rw [hTval, hsp]
    split_ifs with h
    · exact hB y h.1 μ
    · rw [norm_zero, mul_zero]; exact hq
  -- the charts of the base
  have hchart : HasMoveCharts G (𝔖.D'.reblock e₁ he₁).toSeqDom ((U.extend 1).toConfig.cast hn)
      (T A) C :=
    hcharts (𝔖.D'.reblock e₁ he₁).toSeqDom hh ((U.extend 1).toConfig.cast hn) t ht htρ
      ((LatticeKappa.isGField_cast hn).2 (U.extend 1).isGField_toConfig)
      (fun p hp ↦ determiningBlockPlaquetteChart_of_baseFieldBounds
        (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) ((𝔖.D'.reblock e₁ he₁).supportCollar_iff.2 hcol₁) hRM₁
        (Set.image_mono (Finset.coe_subset.2 𝔖.Y_subset_X)) ht (hU.retainedBaseFieldBounds ht he₁) hp)
      (T A) (hTs A hρ.le fun y hy μ ↦ (hAs y hy μ).trans (min_le_left _ _))
  rw [hcut A]
  -- the block of the site
  obtain ⟨p, hp⟩ : ∃ p : BPt (𝔖.D'.reblock e₁ he₁).toSeqDom,
    p = determiningBlockOfFine (𝔖.D'.reblock e₁ he₁).toSeqDom (x.cast hn) := ⟨_, rfl⟩
  have hxp : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (x.cast hn) ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val := by
    rw [hp]; exact mem_determiningBlockOfFine _ _
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | h1
  · have h := hchart.deriv_eq_zero p h0 (K.cast hn) (x.cast hn) hxp
    rw [h]
    exact ⟨(G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; positivity, fun _ _ ↦ G.zero_mem_lie⟩
  have hsc {y : Site S.size} (hy : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (y.cast hn) ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val) : 𝔖.D'.toDomSeq.sc y = p.val.1 :=
    ((𝔖.D'.reblock e₁ he₁).sc_eq_and_mem_sites_of_ef_mem_Δy p hy).1
  have hY {y : Site S.size} (hy : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (y.cast hn) ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val) : y ∈ 𝔖.Y :=
    hcol.Ω_one_subset (𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff y 1).2 (by rw [hsc hy]; exact h1)))
  -- the derivative reads the form on the block
  have hread : moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        (AverageHolo.moveC ((U.extend 1).toConfig.cast hn)
          (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T A)) (K.cast hn) (x.cast hn) =
      moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        (AverageHolo.moveC ((U.extend 1).toConfig.cast hn)
          (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T A)) (T K) (x.cast hn) := by
    have h := hchart.norm_deriv_le p (K.cast hn - T K) 0 le_rfl (fun μ z h₁ h₂ ↦ ?_) (x.cast hn) hxp
    · rw [mul_zero, mul_zero, norm_le_zero_iff] at h
      unfold moveGaugeDeriv at h ⊢
      rw [map_sub, smul_sub, sub_eq_zero] at h
      exact h
    · obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z :=
        ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
      rw [← Site.cast_add_unit] at h₂
      have h₃ : (K.cast hn - T K) μ (y.cast hn) = K μ y - K μ y := by
        rw [Pi.sub_apply, Pi.sub_apply, hTval, Form1.cast_apply_cast, ite_eq_left ⟨hY h₁, hY h₂⟩]
      rw [h₃, sub_self, norm_zero]
  rw [hread]
  refine ⟨hchart.deriv_mem (hTl A hA) (T K) (hTl K hK) _, ?_, fun hAr hKr ↦
    hchart.deriv_mem_lie (hTr A hAr) (T K) (hTr K hKr) _⟩
  have hspx : Lattices.sp (𝔖.D'.reblock e₁ he₁).toSeqDom.L (𝔖.D'.reblock e₁ he₁).toSeqDom.k p.val.1 =
      𝔖.D'.spacingAt x := by
    rw [← hsc hxp]
    exact S.sp_eq_spacing (𝔖.D'.toDomSeq.sc x)
  have hbx : 0 < 𝔖.D'.spacingAt x := 𝔖.D'.spacingAt_pos x
  have key := hchart.norm_deriv_le p (T K) (m / 𝔖.D'.spacingAt x) (by positivity) (fun μ z h₁ _ ↦ ?_)
    (x.cast hn) hxp
  · rwa [hspx, mul_div_cancel₀ m hbx.ne'] at key
  · obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    have h : vectorBlockSpacing (𝔖.D'.reblock e₁ he₁).toSeqDom (y.cast hn) * ‖T K μ (y.cast hn)‖ ≤
        m := by
      rw [hTval, hsp]
      split_ifs with h₂
      · exact hKs y h₂.1 (DomainSeq.bc_eq_of_mem_Δy (𝔖.D'.reblock e₁ he₁) p hxp h₁) μ
      · rw [norm_zero, mul_zero]; exact hm
    have hxy : 𝔖.D'.spacingAt y = 𝔖.D'.spacingAt x := by
      unfold DomainSeq.spacingAt
      rw [hsc h₁, hsc hxp]
    rw [hsp, hxy] at h
    exact (le_div_iff₀' hbx).2 h

end CoreLean.WilsonLoop.LocalisedSetting
