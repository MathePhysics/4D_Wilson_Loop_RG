module

public import CoreLean.WalkCalculusChain

@[expose] public section

/-! # `lem:walk-calculus`(ii): (W2) of the products and the unlinked products

BALABAN_CORE.tex, l. 9840 and the proof l. 9848–9853. For the product `A₀K₀A₁⋯K_{n-1}A_n` (`chainComp`):
covariance from that of the factors and of the maps `A_i` (`chainComp_intertwine`), holomorphy from that of the
factors (`chainComp_analyticAt`), the input read through the last factor (`chainComp_reads`), and the vanishing of a
product with an unlinked consecutive pair (`chain_unlinked`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

/-- **Covariance of a product**: if the maps `A_i` commute with `g_i` and `K'_i ∘ g_{i+1} = g_i ∘ K_i`, then the
product with `K'` after `g_n` is `g_0` after the product with `K`. -/
lemma chainComp_intertwine : ∀ (n : ℕ) (E : Fin (n + 1) → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (A : ∀ i, E i →L[ℂ] E i) (K K' : ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc)
    (g : ∀ i, E i → E i), (∀ i x, A i (g i x) = g i (A i x)) → (∀ i x, K' i (g i.succ x) = g i.castSucc (K i x)) →
    ∀ x, chainComp n E A K' (g (Fin.last n) x) = g 0 (chainComp n E A K x)
  | 0, E, _, _, A, K, K', g, hA, _, x => hA 0 x
  | n + 1, E, _, _, A, K, K', g, hA, hK, x => by
    show A 0 (K' 0 (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K' i.succ) (g (Fin.last (n + 1)) x))) =
      g 0 (A 0 (K 0 (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) x)))
    have ih := chainComp_intertwine n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ)
      (fun i => K' i.succ) (fun i => g i.succ) (fun i x => hA i.succ x) (fun i x => hK i.succ x) x
    have e : g (Fin.last (n + 1)) x = g (Fin.last n).succ x := rfl
    rw [e, ih, hK 0]
    exact hA 0 _

/-- **Holomorphy of a product**: a product of factors analytic at a point is analytic there. -/
lemma chainComp_analyticAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (w₀ : W) :
    ∀ (n : ℕ) (E : Fin (n + 1) → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (A : ∀ i, E i →L[ℂ] E i) (K : W → ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc),
    (∀ i, AnalyticAt ℂ (fun w => K w i) w₀) → AnalyticAt ℂ (fun w => chainComp n E A (K w)) w₀
  | 0, E, _, _, A, K, _ => analyticAt_const
  | n + 1, E, _, _, A, K, hK => by
    have ih := chainComp_analyticAt w₀ n (fun i => E i.succ) (fun i => A i.succ) (fun w i => K w i.succ)
      (fun i => hK i.succ)
    show AnalyticAt ℂ (fun w => (A 0).comp ((K w 0).comp
      (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K w i.succ)))) w₀
    exact analyticAt_const.clm_comp ((hK 0).clm_comp ih)

/-- **The product reads its input through the last factor**: if `K_{n-1}` reads `R x` in place of `x` and `R`
commutes with `A_n`, so does the product. -/
lemma chainComp_reads : ∀ (n : ℕ) (E : Fin (n + 2) → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (A : ∀ i, E i →L[ℂ] E i) (K : ∀ i : Fin (n + 1), E i.succ →L[ℂ] E i.castSucc)
    (R : E (Fin.last (n + 1)) → E (Fin.last (n + 1))),
    (∀ x, A (Fin.last (n + 1)) (R x) = R (A (Fin.last (n + 1)) x)) →
    (∀ x, K (Fin.last n) x = K (Fin.last n) (R x)) →
    ∀ x, chainComp (n + 1) E A K x = chainComp (n + 1) E A K (R x)
  | 0, E, _, _, A, K, R, hA, hK, x => by
    show A 0 (K 0 (A (Fin.last 1) x)) = A 0 (K 0 (A (Fin.last 1) (R x)))
    rw [hA]
    exact congrArg (A 0) (congrArg (K 0) rfl |>.trans (hK (A (Fin.last 1) x)))
  | n + 1, E, _, _, A, K, R, hA, hK, x => by
    show A 0 (K 0 (chainComp (n + 1) (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) x)) =
      A 0 (K 0 (chainComp (n + 1) (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) (R x)))
    rw [chainComp_reads n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) R hA hK x]

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open WalkProduct in
open Classical in
/-- **A product with an unlinked consecutive pair vanishes** (`lem:walk-calculus`(ii), the first statement): the
outputs of `1_{Y_{i+1}}K_{i+1}⋯` vanish off the first enlarged cube of `ω_{i+1}`, the term `K_i` reads its input on the
last enlarged cube of `ω_i`, which does not meet it, and a block norm which vanishes everywhere is that of `0`. -/
lemma chain_unlinked {δ : ℝ} (U : Config N (SequenceAverages.N0 S)) : ∀ (m : ℕ) (E : Fin (m + 2) → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] (κ : ∀ i, ObjKind (N := N) (S := S) (E i))
    (_hκ : ∀ i f y, 0 ≤ (κ i).blk U f y) (_hdom : ∀ i, ∃ C : ℝ, ∀ f, ‖f‖ ≤ C * ∑ y, (κ i).blk U f y)
    (A : ∀ i, E i →L[ℂ] E i) (_hA : ∀ i g y, (κ i).blk U (A i g) y ≤ (κ i).blk U g y)
    (K : ∀ i : Fin (m + 1), E i.succ →L[ℂ] E i.castSucc) (w : Fin (m + 1) → RWalk hD RW) (b : Fin (m + 1) → ℝ)
    (_hb : ∀ i, 0 ≤ b i) (p : Fin (m + 1) → ℤ)
    (_hK : ∀ i, Bound (retainedCompositionSetting S) (walksB hD) ((κ i.succ).blk U) ((κ i.castSucc).blk U) (K i)
      (w i).toCL (b i) (p i) δ 0),
    (∃ i : Fin m, ¬ (w i.castSucc).Linked (w i.succ)) → chainComp (m + 1) E A K = 0
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, E, _, _, κ, hκ, hdom, A, hA, K, w, b, hb, p, hK, ⟨i, hi⟩ => by
    show (A 0).comp ((K 0).comp (chainComp (m + 1) (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ))) = 0
    refine Fin.cases (motive := fun i : Fin (m + 1) => ¬ (w i.castSucc).Linked (w i.succ) → _) ?_ ?_ i hi
    · -- the pair `(0, 1)`
      intro h01
      ext z
      set g := chainComp (m + 1) (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ) z
      -- the block norms of `g` vanish off the first enlarged cube of `ω₁`
      have hg : ∀ y, y ∉ (walksB hD).first (w 1).toCL → (κ 1).blk U g y = 0 := by
        intro y hy
        have e : g = A 1 (K 1 (chainComp m (fun i => E i.succ.succ) (fun i => A i.succ.succ)
          (fun i => K i.succ.succ) z)) := rfl
        rw [e]
        refine le_antisymm ((hA 1 _ y).trans (le_of_eq ((hK 1 _).1 y hy))) (hκ 1 _ y)
      -- the block norms of `K₀g` vanish everywhere
      have hK0 : ∀ y, (κ 0).blk U (K 0 g) y = 0 := by
        intro y
        by_cases hy : y ∈ (walksB hD).first (w 0).toCL
        · refine le_antisymm (((hK 0 g).2 y hy).trans (le_of_eq ?_)) (hκ 0 _ y)
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y' hy' => ?_)
          have h0 : (κ 1).blk U g y' = 0 := by
            refine hg y' fun h1 => h01 ⟨y', (mem_last_toCL (w 0) y').1 hy', ?_⟩
            exact (mem_first_toCL (w 1) y').1 h1
          rw [show (κ (Fin.succ 0)).blk U g y' = (κ 1).blk U g y' from rfl, h0, mul_zero]
        · exact (hK 0 g).1 y hy
      obtain ⟨C, hC⟩ := hdom 0
      have hz : K 0 g = 0 := by
        have h := hC (K 0 g)
        rw [Finset.sum_eq_zero fun y _ => hK0 y, mul_zero] at h
        exact norm_le_zero_iff.mp h
      show A 0 (K 0 g) = 0
      rw [hz]
      exact (A 0).map_zero
    · -- a pair further right: the product of the later factors vanishes
      intro j hj
      have ht := chain_unlinked U m (fun i => E i.succ) (fun i => κ i.succ) (fun i => hκ i.succ)
        (fun i => hdom i.succ) (fun i => A i.succ) (fun i => hA i.succ) (fun i => K i.succ) (fun i => w i.succ)
        (fun i => b i.succ) (fun i => hb i.succ) (fun i => p i.succ) (fun i => hK i.succ) ⟨j, hj⟩
      rw [ht]
      ext z
      exact (congrArg (A 0) ((K 0).map_zero)).trans (A 0).map_zero

end WalkFamilies
end CoreLean

end
