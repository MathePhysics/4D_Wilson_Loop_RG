module

public import CoreLean.RetainedSupportExteriorMove
public import CoreLean.RetainedVariationalSupportedGeometry

@[expose] public section

/-! Real regularity of the exterior step on the support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge
  PairConcrete BlockFormDirichlet LatticePaths SupportCont LatticeKappa RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat

/-- On real data the exterior step preserves the positive-layer current
bounds, and its scale-zero currents are controlled by its plaquette bounds. -/
theorem retained_support_exterior_restrict_regular (hG : G.LieInput)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (U : Cfg) (hU : IsGField G U)
    (B : Rows) (hB : ∀ c, B c ∈ G.lie) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hBase : RetainedBaseFieldBounds hG W U α) :
    let Z := AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)
    let ZW := restrictSupport S W Z
    SupportedChartPlaquettes S W ZW β → SupportedRegularField S hG W ZW (α + 6 * (N : ℝ) * β) := by
  intro Z ZW hPlaq
  let U' := supportedConfigValue S W ZW
  have hLie := (retained_support_exterior_form_lie G hG W Ω hΩ B).2 hB
  have hReal : IsGField G Z := fun i x =>
    G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hLie i x) (a0 S))) (hU i x)
  have hGrp : ∀ b, ZW b ∈ G.carrier := fun b => hReal b.val.1 b.val.2
  have hReal' : IsGField G U' := supportedConfigValue_isGField S G W ZW hGrp
  let ε := α + 6 * (N : ℝ) * β
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hεβ : β ≤ ε := by
    dsimp only [ε]
    nlinarith only [hα, hβ, mul_nonneg (sub_nonneg.mpr hN) hβ]
  have hεα : α ≤ ε := le_add_of_nonneg_right (by positivity)
  have hΩ₁ : SupportCollar S (S.ef ⁻¹' Ω) :=
    fun x y hy hx => retained_nested_wide_margin Ω hΩ y hy (S.ef x) hx
  refine ⟨hGrp, ?_⟩
  change RetainedBaseFieldBounds hG W U' ε
  intro j hj
  refine ⟨?_, ?_⟩
  · intro i k x hP
    by_cases hi : i = k
    · subst k
      simp only [plaq_self, Units.val_one, sub_self, hs_zero]
      positivity
    · have hAt (y : Fine) (hy : y ∈ W ∩ S.toDomSeq.Ω j) : y ∈ W ∩ S.ef ⁻¹' S.Ω j :=
        ⟨hy.1, S.mem_toDomSeq_Ω.mp hy.2⟩
      exact (hPlaq j hj i k x hi ⟨hAt _ hP.1, hAt _ hP.2.1, hAt _ hP.2.2.1, hAt _ hP.2.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hεβ (sq_nonneg _))
  · intro i x hx hx' hStar
    by_cases hj₀ : j = 0
    · subst j
      have hFine : sp S.L S.k 0 = a0 S := by simp [sp, a0]
      have hScale (a : Fin 4) (b : Fin 4) (z : Fine) (hab : a ≠ b) (hz : PlaqIn W a b z) :
          hs ((plaq U' a b z : Mat) - 1) ≤ β := by
        have hAt (y : Fine) (hy : y ∈ W) : y ∈ W ∩ S.ef ⁻¹' S.Ω 0 := ⟨hy, by simp [S.Ω_zero]⟩
        have hb := hPlaq 0 (Nat.zero_le S.k) a b z hab
          ⟨hAt _ hz.1, hAt _ hz.2.1, hAt _ hz.2.2.1, hAt _ hz.2.2.2⟩
        rwa [hFine, div_self (a0_pos S).ne', one_pow, mul_one] at hb
      have hBound := opNorm_current_le (a0 S : ℂ) hG U' i x
        (fun k _ => G.unitary _ (hReal' k (x - unit _ k)))
        (fun k _ => ⟨G.unitary _ (hReal'.hol_mem _), G.unitary _ (hReal'.hol_mem _)⟩)
        (fun k hk => ⟨hScale k i x hk (hStar k hk).1, hScale k i (x - unit _ k) hk (hStar k hk).2⟩)
      rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le] at hBound
      rw [hFine]
      exact hBound.trans (div_le_div_of_nonneg_right (by dsimp only [ε]; linarith only [hα]) (by positivity [a0_pos S]))
    · have hActive : (i, x) ∈ supportInteriorBonds S :=
        Or.inl (S.toDomSeq.Ω_anti (Nat.pos_of_ne_zero hj₀) hx.2)
      have hLinksW := (supportCurrentLinks_inside S W i x).mpr hStar
      have hLinksΩ := (supportCurrentLinks_inside S _ i x).mpr (support_active_current_inside S hΩ₁ i x hActive)
      have hEq : current (a0 S : ℂ) hG U' i x = current (a0 S : ℂ) hG U i x :=
        support_current_local S hG U' U i x (fun b hb =>
          (support_config_value_on S W Z b.1 b.2 (hLinksW hb)).trans
            (retained_support_exterior_move_on_inner W Ω hΩ U B b.1 b.2 (hLinksΩ hb)))
      rw [hEq]
      exact ((hBase j hj).2 i x hx hx' hStar).trans
        (div_le_div_of_nonneg_right hεα (pow_nonneg (Lattices.sp_pos S.Lpos _).le _))

end

end CoreLean.RetainedVariational
