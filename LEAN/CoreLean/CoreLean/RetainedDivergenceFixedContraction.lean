module

public import CoreLean.RetainedDivergenceFixedFieldNorm

@[expose] public section

/-! Quantitative contraction on the physical Lyapunov ball. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The forced contraction in the coordinates of the physical order-star norm. -/
theorem retainedDivergence_fixed_in_coordinates {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : E → E) {F B : E} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hCap : 16 * C * a ≤ 1) (hA : AnalyticOnNhd ℂ f (closedBall 0 (4 * a)))
    (hQuad : ∀ A, ‖A‖ ≤ 4 * a → ‖f A‖ ≤ C * ‖A‖^2)
    (hF : ‖F‖ ≤ a / 2) (hB : ‖B‖ ≤ a) :
    let Φ (A : E) := F - f (A + B)
    (∀ A, ‖A‖ ≤ a → ‖Φ A‖ ≤ 3 * a / 4) ∧
    (∀ A A', ‖A‖ ≤ a → ‖A'‖ ≤ a → ‖Φ A - Φ A'‖ ≤ 1 / 2 * ‖A - A'‖) ∧
    ∃ W, ‖W‖ ≤ a ∧ Φ W = W ∧
      (∀ Z, ‖Z‖ ≤ a → Φ Z = Z → Z = W) ∧ ‖W‖ ≤ 2 * (‖F‖ + C * ‖B‖^2) := by
  intro Φ
  have hs (A : E) (hA' : ‖A‖ ≤ a) : ‖A + B‖ ≤ 2 * a :=
    (norm_add_le _ _).trans (by linarith only [hA',hB])
  have hmaps (A : E) (hA' : ‖A‖ ≤ a) : ‖Φ A‖ ≤ 3 * a / 4 := by
    have hSize := hs A hA'
    have hq := hQuad (A + B) (hSize.trans (by linarith only [ha]))
    have hq' := hq.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hSize 2) hC)
    have hc := mul_le_mul_of_nonneg_right hCap ha.le
    change ‖F - f (A + B)‖ ≤ _
    exact (norm_sub_le _ _).trans (by nlinarith only [hq',hF,hc])
  have hLip (A A' : E) (hA₁ : ‖A‖ ≤ a) (hA₂ : ‖A'‖ ≤ a) :
      ‖Φ A - Φ A'‖ ≤ 1 / 2 * ‖A - A'‖ := by
    have hA₀ : AnalyticOnNhd ℂ f (closedBall 0 (2 * (2 * a))) := by
      rw [show 2 * (2 * a) = 4 * a by ring]
      exact hA
    have hQ₀ (Z : E) (hZ : ‖Z‖ ≤ 2 * (2 * a)) : ‖f Z‖ ≤ C * ‖Z‖^2 := by
      rw [show 2 * (2 * a) = 4 * a by ring] at hZ
      exact hQuad Z hZ
    have h := retainedDivergence_quadratic_lipschitz f hC (show 0 < 2 * a by positivity)
      hA₀ hQ₀ (hs A hA₁) (hs A' hA₂)
    have hDiff : Φ A - Φ A' = -(f (A + B) - f (A' + B)) := by
      dsimp only [Φ]
      abel
    rw [hDiff,norm_neg]
    rw [show (A + B) - (A' + B) = A - A' by abel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hCap]) (norm_nonneg _))
  obtain ⟨W,⟨hW,hWfix⟩,hUnique⟩ := FixedPointBall.fixed_point_ball Φ ha.le
    (fun A hA' => (hmaps A hA').trans (by linarith only [ha])) hLip
  refine ⟨hmaps,hLip,W,hW,hWfix,fun Z hZ hZfix => hUnique Z ⟨hZ,hZfix⟩,?_⟩
  have hsmall : ‖Φ 0‖ ≤ ‖F‖ + C * ‖B‖^2 := by
    change ‖F - f (0 + B)‖ ≤ _
    rw [zero_add]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (hQuad B (hB.trans (by linarith only [ha]))))
  exact (FixedPointBall.fixed_point_bound Φ ha.le hLip hW hWfix).trans
    (mul_le_mul_of_nonneg_left hsmall (by norm_num))

/-- Apply the physical contraction argument after the exact order-star
norm identification. Both fixed-point maps use this theorem. -/
theorem retainedDivergence_fixed_on_field_ball (hG : G.LieInput) (V : Cfg)
    (f : Lie[hG] → Lie[hG]) (F B : Lie[hG]) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hCap : 16 * C * a ≤ 1)
    (hA : AnalyticOnNhd ℂ f {A | landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a})
    (hQuad : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a →
      landauFieldNorm V (fun _ => 1) (f A).val ≤ C * landauFieldNorm V (fun _ => 1) A.val^2)
    (hF : landauFieldNorm V (fun _ => 1) F.val ≤ a / 4)
    (hB : landauFieldNorm V (fun _ => 1) B.val ≤ a) :
    ∃ W : Lie[hG],
      RetainedDivergenceFixedOnBall hG V a (fun A => (F - f (A + B)).val) W.val ∧
      landauFieldNorm V (fun _ => 1) W.val ≤ 2 * (landauFieldNorm V (fun _ => 1) F.val +
        C * landauFieldNorm V (fun _ => 1) B.val^2) := by
  let E := ↥(retainedDivergenceFixedFieldGraph hG V).range
  let T := retainedDivergenceFixedFieldEquiv hG V
  let g (x : E) := T (f (T.symm x))
  have hT (x : Lie[hG]) : ‖T x‖ = landauFieldNorm V (fun _ => 1) x.val :=
    retainedDivergenceFixedFieldEquiv_norm hG V x
  have hTs (x : E) : landauFieldNorm V (fun _ => 1) (T.symm x).val = ‖x‖ := by
    rw [← hT,T.apply_symm_apply]
  have hgA : AnalyticOnNhd ℂ g (closedBall 0 (4 * a)) := by
    intro x hx
    have h := (T.symm.toContinuousLinearMap.analyticAt x)
    have hf := (hA (T.symm x) (by change landauFieldNorm V (fun _ => 1) _ ≤ _; rw [hTs]; exact mem_closedBall_zero_iff.1 hx))
    exact (T.toContinuousLinearMap.analyticAt _).comp (f := fun y : E => f (T.symm y))
      (hf.comp (f := fun y : E => T.symm y) h)
  have hg (x : E) (hx : ‖x‖ ≤ 4 * a) : ‖g x‖ ≤ C * ‖x‖^2 := by
    change ‖T (f (T.symm x))‖ ≤ C * ‖x‖^2
    rw [hT,← hTs x]
    exact hQuad _ (by rwa [hTs])
  have hF' : ‖T F‖ ≤ a / 2 := (hT F).trans_le (hF.trans (by linarith only [ha]))
  have hB' : ‖T B‖ ≤ a := (hT B).trans_le hB
  obtain ⟨hmap,hLip,W,hW,hfix,huni,hsize⟩ := retainedDivergence_fixed_in_coordinates
    (E := E) g (F := T F) (B := T B) ha hC hCap hgA hg hF' hB'
  have hΦ (A : Lie[hG]) : T F - g (T A + T B) = T (F - f (A + B)) := by
    rw [← map_add T A B]
    change T F - T (f (T.symm (T (A + B)))) = _
    rw [T.symm_apply_apply,map_sub]
  let W' := T.symm W
  have hW' : landauFieldNorm V (fun _ => 1) W'.val ≤ a := (hTs W).trans_le hW
  have hFix' : F - f (W' + B) = W' := by
    apply T.injective
    have h : T W' = W := T.apply_symm_apply W
    calc
      _ = T F - g (T W' + T B) := (hΦ W').symm
      _ = W := by rw [h]; exact hfix
      _ = T W' := h.symm
  refine ⟨W',⟨?_,?_,W'.property,hW',?_,?_⟩,?_⟩
  · intro A hA'
    refine ⟨(F - f (A + B)).property,?_⟩
    rw [← hT,← hΦ]
    exact (hmap (T A) (by rwa [hT])).trans (by linarith only [ha])
  · intro A A' h₁ h₂
    have h₁' : ‖T A‖ ≤ a := (hT A).trans_le h₁
    have h₂' : ‖T A'‖ ≤ a := (hT A').trans_le h₂
    have h := hLip (T A) (T A') h₁' h₂'
    change ‖(T F - g (T A + T B)) - (T F - g (T A' + T B))‖ ≤ 1 / 2 * ‖T A - T A'‖ at h
    rw [hΦ,hΦ,← map_sub T,← map_sub T,hT,hT] at h
    exact h
  · intro A hA' hFixA
    have hFixA' : F - f (A + B) = A := Subtype.ext hFixA
    have hSizeA : ‖T A‖ ≤ a := (hT A).trans_le hA'
    have hEqA : T F - g (T A + T B) = T A := (hΦ A).trans (congrArg T hFixA')
    have h := huni (T A) hSizeA hEqA
    exact congrArg Subtype.val (T.injective (h.trans (T.apply_symm_apply W).symm))
  · rw [retainedLieProjection_self hG W']
    exact congrArg Subtype.val hFix'
  · change landauFieldNorm V (fun _ => 1) (T.symm W).val ≤ _
    rw [hTs]
    simpa only [hT] using hsize

end

end CoreLean.WalkLocal
