module

public import CoreLean.WalkCalculusStatementT
public import CoreLean.BlockInverseGamFam
public import CoreLean.BlockInverseInst

@[expose] public section

/-! # `lem:walk-calculus`(i): terms of one cube

BALABAN_CORE.tex, l. 9836 and the proof l. 9846. The terms `𝒯_□` with the walks `((□, r))` (`walk1`): (W1) from the
block bound in `□̃^{r+4}`, with `d_{(□)}(y, y') ≤ d(y, y')` for `y ∈ □̃^{r+9}` (`dist_single_le_r`) and `[f]_{y'} ≥ 0`;
(W2) from the hypotheses, on `X((□, r)) = □̃^{r+9}` (`X_single_r`); (W3) since only `□` itself begins with `(□, r)`;
(W4) the finite sum over the cubes of `𝒟`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

omit [NeZero N] in
/-- **`lem:walk-calculus`(i)**: terms of one cube with a block bound in `□̃^{r+4}` form a family with the walks
`((□, r))`, an expansion of their sum. -/
theorem walk_calculus_i (G : GaugeGroup N) (r : ℕ) (hr : r ≤ RW) {E₁ E₂ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁)
    (κ₂ : ObjKind (N := N) (S := S) E₂) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (b : ℝ) (p : ℤ)
    (δ : ℝ) (T : Cube S hM hR → Quad S N → E₁ →L[ℂ] E₂) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (hloc : ∀ q Φ Φ', Φ.EqOn Φ' (enl q (r + 9)) → T q Φ = T q Φ')
    (hholo : ∀ q (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl q (r + 9)) (Quad.move U v) →
      AnalyticAt ℂ (fun v' => T q (Quad.move U v')) v)
    (hcov : ∀ q Φ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl q (r + 9)) Φ →
      Admissible hD RW 𝔔 (enl q (r + 9)) (Φ.gauge u) → ∀ f, T q (Φ.gauge u) (κ₁.act u f) = κ₂.act u (T q Φ f))
    (hbb : ∀ q Φ, Admissible hD RW 𝔔 (enl q (r + 9)) Φ → HasBlockBound κ₁ κ₂ Φ.U (T q Φ) (enl q (r + 4)) b p δ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G κ₁ κ₂ 𝔔 b p δ ω (fun _ => b) (fun q => T q.1) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => T q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q), T q Φ) := by
  refine ⟨fun q => walk1 hD RW q.1 q.2 r hr, fun q => rfl, ?_, fun Φ _ f => ?_⟩
  · have hω : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        (walk1 hD RW q.1 q.2 r hr).cubes = [(q.1, r)] := fun q => rfl
    have hX := fun q => X_single_r (hω q)
    have hfl := fun q => first_last_single_r (hω q)
    refine ⟨fun _ => hb, fun q Φ hΦ f => ?_, fun q Φ hΦ f y hy => ?_, fun q Φ hΦ f y hy => ?_,
      fun q Φ Φ' h => hloc q.1 Φ Φ' (by rw [← hX q]; exact h),
      fun q U v _ _ _ φ _ hΦ => holo_of_analyticAt (hholo q.1 U v (by rw [← hX q]; exact hΦ)) φ,
      fun q Φ u hu hΦ hΦ' f => hcov q.1 Φ u hu (by rw [← hX q]; exact hΦ) (by rw [← hX q]; exact hΦ') f, ?_⟩
    · rw [(hfl q).2]
      exact (hbb q.1 Φ (by rw [← hX q]; exact hΦ)).1 f
    · rw [(hfl q).1] at hy
      exact (hbb q.1 Φ (by rw [← hX q]; exact hΦ)).2.1 f y hy
    · rw [(hfl q).1] at hy
      rw [(hfl q).2]
      refine ((hbb q.1 Φ (by rw [← hX q]; exact hΦ)).2.2 f y hy).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_)
        (mul_nonneg hb (zpow_pos (WalkLocal.vectorBlockSpacing_pos S y.1) p).le)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hn _ _ _)
      have h := dist_single_le_r (hω q) (CoreLean.WalkFamilies.enl_mono q.1 (by omega : r + 4 ≤ r + 9) hy) y'.1
      nlinarith
    · intro q' r' s hs
      by_cases hne : s.Nonempty
      · obtain ⟨ι₀, hι₀⟩ := hne
        have hsub : s ⊆ {ι₀} := fun ι hι => by
          have h1 := hs ι hι
          have h2 := hs ι₀ hι₀
          rw [(hfl ι).1] at h1
          rw [(hfl ι₀).1] at h2
          exact Finset.mem_singleton.2 (Subtype.ext ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))
        calc ∑ ι ∈ s, b ≤ ∑ ι ∈ ({ι₀} : Finset _), b :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hb
          _ = b := Finset.sum_singleton _ _
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
        exact hb
  · have h := hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} => T q.1 Φ f)
    convert h using 1
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_subtype _ (fun x => by simp) _

end WalkFamilies
end CoreLean

end
