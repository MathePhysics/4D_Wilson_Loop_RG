module

public import CoreLean.RetainedPairDisc
public import CoreLean.AverageWeighted2

@[expose] public section

/-! Relative field and plaquette bounds on the exact pair disc. -/
namespace CoreLean.WalkLocal

open Lattices LatticePaths LatticeKappa SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  PairConcrete RegularAverages BlockFormDirichlet.LayerBump Transports SequenceIndex BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- The normalization uses the same configuration as the moved-plaquette lemma. -/
theorem retained_pair_disc_move (U : Cfg) (X : Forms) (z : ℂ) :
    retainedPairDiscField S U X z = MovedPlaquette.move U (z • X) (a0 S) := rfl

/-- A bound at the preceding layer becomes the physical value and
covariant difference bounds at the current layer. -/
theorem retained_pair_disc_previous_bounds (U : Cfg) (X : Forms) (z : ℂ) {t : ℝ}
    (h : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S X z) t) (j : ℕ) :
    (∀ μ x, S.ef x ∈ S.Ω (j - 1) → S.ef (x + unit _ μ) ∈ S.Ω (j - 1) →
      sp S.L S.k j * ‖(z • X) μ x‖ ≤ (S.L : ℝ) * t) ∧
    (∀ μ ν x, PlaqIn (S.toDomSeq.Ω (j - 1)) μ ν x →
      (sp S.L S.k j)^2 * ‖MovedPlaquette.Dcov U (z • X) (a0 S) μ ν x‖ ≤ (S.L : ℝ)^2 * t) := by
  let η := a0 S
  let Z : Forms := z • X
  have hη := a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hPow : (S.L : ℝ)^j ≤ (S.L : ℝ) * (S.L : ℝ)^(j - 1) := by
    cases j with
    | zero => simpa only [Nat.zero_sub, pow_zero, mul_one] using hL
    | succ j => rw [Nat.succ_sub_one, pow_succ']
  have hηn : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hηinv : ‖(η : ℂ)⁻¹‖ = η⁻¹ := by rw [norm_inv, hηn]
  have hSp : sp S.L S.k j = η * (S.L : ℝ)^j := by unfold η sp a0; ring
  constructor
  · intro μ x hx hx'
    have H := h.value (j - 1) μ x (Set.mem_univ x) hx hx'
    change (S.L : ℝ)^(j - 1) * ‖(η : ℂ) • Z μ x‖ ≤ t at H
    rw [norm_smul, hηn] at H
    change sp S.L S.k j * ‖Z μ x‖ ≤ _
    rw [hSp]
    calc
      _ = (S.L : ℝ)^j * (η * ‖Z μ x‖) := by ring
      _ ≤ (S.L * (S.L : ℝ)^(j - 1)) * (η * ‖Z μ x‖) :=
        mul_le_mul_of_nonneg_right hPow (by positivity)
      _ = S.L * ((S.L : ℝ)^(j - 1) * (η * ‖Z μ x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
  · intro μ ν x hx
    let d := Ad (U μ x) (Z ν (x + unit _ μ)) - Z ν x
    have H := h.difference (j - 1) μ ν x (Set.mem_univ x) (Set.mem_univ _)
      (S.mem_toDomSeq_Ω.1 hx.1) (S.mem_toDomSeq_Ω.1 hx.2.1)
      (S.mem_toDomSeq_Ω.1 hx.2.2.1) (S.mem_toDomSeq_Ω.1 hx.2.2.2)
    change ((S.L : ℝ)^(j - 1))^2 * ‖Ad (U μ x) ((η : ℂ) • Z ν (x + unit _ μ)) - (η : ℂ) • Z ν x‖ ≤ t at H
    rw [Ad_smul, ← smul_sub, norm_smul, hηn] at H
    change ((S.L : ℝ)^(j - 1))^2 * (η * ‖d‖) ≤ t at H
    change (sp S.L S.k j)^2 * ‖(η : ℂ)⁻¹ • d‖ ≤ _
    rw [hSp, norm_smul, hηinv]
    calc
      _ = ((S.L : ℝ)^j)^2 * (η * ‖d‖) := by field_simp [hη.ne']
      _ ≤ ((S.L : ℝ) * (S.L : ℝ)^(j - 1))^2 * (η * ‖d‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hPow 2) (by positivity)
      _ = (S.L : ℝ)^2 * (((S.L : ℝ)^(j - 1))^2 * (η * ‖d‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (sq_nonneg _)

/-- The plaquette part of the disc estimate holds on any region
where the base plaquettes satisfy the scaled bound. -/
theorem retained_pair_disc_plaquettes_on [NeZero N] {G : GaugeGroup N}
    (U : Cfg) (hU : IsGField G U) (X : Forms) (z : ℂ) (E : Set Fine)
    {t εp : ℝ} (ht : 0 ≤ t) (hεp : 0 ≤ εp)
    (hReg : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S X z) t)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ E) (εp * (a0 S / sp S.L S.k j)^2))
    (hεsmall : Real.sqrt N * εp ≤ 1 / 512) (htsmall : (S.L : ℝ)^2 * t ≤ 1 / 512) :
    ∀ j ≤ S.k,
      PlaqBound (retainedPairDiscField S U X z) (S.toDomSeq.Ω j ∩ E)
        ((Real.sqrt N * εp + 10 * ((S.L : ℝ)^2 * t)) * (a0 S / sp S.L S.k j)^2) ∧
      PlaqBound (retainedPairDiscField S U X z) (S.toDomSeq.Ω j ∩ E)
        ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2) := by
  intro j hj
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hmono : S.toDomSeq.Ω j ⊆ S.toDomSeq.Ω (j - 1) := S.toDomSeq.Ω_anti (Nat.sub_le _ _)
  have hsp : a0 S ≤ sp S.L S.k j := by
    change a0 S ≤ (S.L : ℝ)^j * a0 S
    exact le_mul_of_one_le_left (a0_pos S).le (one_le_pow₀ hL)
  obtain ⟨hV, hD⟩ := retained_pair_disc_previous_bounds U X z hReg j
  have hBound (μ ν : Fin 4) (x : Fine) (hx : PlaqIn (S.toDomSeq.Ω j ∩ E) μ ν x) := by
    have hx' : PlaqIn (S.toDomSeq.Ω (j - 1)) μ ν x :=
      ⟨hmono hx.1.1, hmono hx.2.1.1, hmono hx.2.2.1.1, hmono hx.2.2.2.1⟩
    have hxq : PlaqIn (S.toDomSeq.Ω (j - 1)) ν μ x :=
      ⟨hx'.1, hx'.2.2.1, hx'.2.1, by simpa only [add_right_comm x (unit _ ν) (unit _ μ)] using hx'.2.2.2⟩
    exact MovedPlaquette.pair_disc_plaquette G (NeZero.pos N) U hU (z • X) μ ν x (a0_pos S) hsp hL ht hεp
      (hP j hj μ ν x hx)
      (hV μ x (S.mem_toDomSeq_Ω.1 hx'.1) (S.mem_toDomSeq_Ω.1 hx'.2.1))
      (hV ν (x + unit _ μ) (S.mem_toDomSeq_Ω.1 hx'.2.1) (S.mem_toDomSeq_Ω.1 hx'.2.2.2))
      (hV μ (x + unit _ ν) (S.mem_toDomSeq_Ω.1 hx'.2.2.1) (S.mem_toDomSeq_Ω.1 hxq.2.2.2))
      (hV ν x (S.mem_toDomSeq_Ω.1 hx'.1) (S.mem_toDomSeq_Ω.1 hx'.2.2.1))
      (hD μ ν x hx') (hD ν μ x hxq) hεsmall htsmall
  rw [retained_pair_disc_move]
  exact ⟨fun μ ν x _ hx => (hBound μ ν x hx).1,
    fun μ ν x _ hx => (hBound μ ν x hx).1.trans (hBound μ ν x hx).2⟩
/-- The actual configurations of the disc satisfy the scaled regularity,
transport, plaquette and layer-local bounds. -/
theorem retained_pair_disc_geometry [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg) (hU : IsGField G U) (X : Forms) (hXc : ∀ μ x, X μ x ∈ G.lieC)
    {α₀ α₁ εp abar c4 : ℝ} (hα₁ : 0 ≤ α₁) (hεp : 0 ≤ εp)
    (hReg : RegCovFieldOn S Set.univ U (aC S • X) α₁)
    (hα₀ : (S.L : ℝ)^S.mM * α₀ ≤ abar / 2)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2))
    (hεsmall : Real.sqrt N * εp ≤ 1 / 512) (hεlayer : (S.L : ℝ)^2 * εp ≤ c4)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (z : ℂ)
    (hz : ‖z‖ * α₁ ≤ retainedPairDiscRadius S.L abar c4) : RetainedPairDiscClauses (G := G) U X α₀ α₁ εp abar c4 z := by
  let cz := retainedPairDiscRadius S.L abar c4
  let t := ‖z‖ * α₁
  let Z := retainedPairDiscRelative S X z
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ht : 0 ≤ t := mul_nonneg (norm_nonneg _) hα₁
  have hcz : 0 ≤ cz := ht.trans hz
  have hz₀ : cz ≤ abar / 2 := min_le_left _ _
  have hz₁ : cz ≤ c4 / S.L := (min_le_right _ _).trans (min_le_left _ _)
  have hz₂ : cz ≤ 1 / (512 * (S.L : ℝ)^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hLc : (S.L : ℝ) * cz ≤ c4 := by
    have H := (le_div_iff₀ hL₀).1 hz₁
    simpa only [mul_comm] using H
  have hL₂ : (S.L : ℝ)^2 * cz ≤ 1 / 512 := by
    have H := (le_div_iff₀ (by positivity : 0 < 512 * (S.L : ℝ)^2)).1 hz₂
    nlinarith only [H]
  have hMoveReg : RegCovFieldOn S Set.univ U Z t := by
    change RegCovFieldOn S Set.univ U (aC S • (z • X)) (‖z‖ * α₁)
    rw [smul_comm]
    exact regCovFieldOn_scale hReg z
  have hPrev := retained_pair_disc_previous_bounds U X z hMoveReg
  have hRM' : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 3 * S.L ≤ 4 * S.L by omega).trans hRM
  have hRegA : RegA S.toDomSeq Z cz := by
    intro j _ μ x hx hx'
    have H := (hMoveReg.value j μ x (Set.mem_univ x) (S.mem_toDomSeq_Ω.1 hx) (S.mem_toDomSeq_Ω.1 hx')).trans hz
    apply (le_div_iff₀ (pow_pos hL₀ _)).2
    simpa only [mul_comm] using H
  have hTransport : ∀ y : Bp S, VectorBlockTransports S (retainedPairDiscField S U X z) y 2 := by
    have hm : expMul 1 Z U = retainedPairDiscField S U X z := by
      funext μ x
      simp only [expMul, retainedPairDiscField, AverageHolo.moveC, mul_one]
      rfl
    rw [← hm]
    have hLcz : 32 * (S.L : ℝ) * cz ≤ 1 := by
      have H := mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by omega) : (S.L : ℝ) ≤ (S.L : ℝ)^2) hcz
      nlinarith only [H, hL₂]
    exact vectorBlockTransports_expMul hRM' Z U (fun μ x => G.unitary _ (hU μ x)) hLcz hRegA
  constructor
  · exact ⟨fun j μ x hx h₁ h₂ => (hMoveReg.value j μ x hx h₁ h₂).trans hz,
      fun j μ ν x hx hx' h₁ h₂ h₃ h₄ => (hMoveReg.difference j μ ν x hx hx' h₁ h₂ h₃ h₄).trans hz⟩
  · intro μ x
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _ (hXc μ x))
  · exact AverageWeighted2.disc_regular hα₀ hz₀
  · exact hTransport
  · intro j hj
    have hP' : ∀ l ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω l ∩ Set.univ)
        (εp * (a0 S / sp S.L S.k l)^2) := by
      simpa only [Set.inter_univ] using hP
    have ht' := (mul_le_mul_of_nonneg_left hz (sq_nonneg (S.L : ℝ))).trans hL₂
    simpa only [Set.inter_univ] using
      retained_pair_disc_plaquettes_on U hU X z Set.univ ht hεp hMoveReg hP' hεsmall ht' j hj
  · exact ⟨hεlayer, hLc⟩
  · intro c hc
    let j := c.scale
    have hBox (x : Fine) (hx : x ∈ rowBox S c) : x ∈ S.toDomSeq.Ω (j - 1) := rowBox_mem_prev S hRM c hx
    obtain ⟨hV, hD⟩ := hPrev j
    have hSp : c.ac = (S.L : ℝ) * sp S.L S.k (j - 1) := by
      change sp S.L S.k j = _
      have he : j = j - 1 + 1 := by omega
      unfold sp
      conv_lhs => rw [he]
      rw [pow_succ']
      ring
    constructor
    · intro μ ν x hx
      have hx' : PlaqIn (S.toDomSeq.Ω (j - 1)) μ ν x :=
        ⟨hBox x hx.1, hBox _ hx.2.1, hBox _ hx.2.2.1, hBox _ hx.2.2.2⟩
      refine (hP (j - 1) ((Nat.sub_le _ _).trans c.property.1) μ ν x hx').trans_eq ?_
      rw [hSp]
      field_simp [hL₀.ne', (Lattices.sp_pos S.Lpos (j - 1)).ne']
    · intro μ x hx hx'
      exact (hV μ x (S.mem_toDomSeq_Ω.1 (hBox x hx)) (S.mem_toDomSeq_Ω.1 (hBox _ hx'))).trans
        (mul_le_mul_of_nonneg_left hz hL₀.le)
    · intro μ ν x hx
      exact (hD μ ν x ⟨hBox x hx.1, hBox _ hx.2.1, hBox _ hx.2.2.1, hBox _ hx.2.2.2⟩).trans
        (mul_le_mul_of_nonneg_left hz (sq_nonneg (S.L : ℝ)))

end

end CoreLean.WalkLocal
