module

public import CoreLean.WalkCalculusSum

@[expose] public section

/-! # `lem:walk-calculus`(ii), (W4): the products are an expansion of the product

BALABAN_CORE.tex, proof of `lem:walk-calculus`(ii), l. 9853: "at a pair at which the families are expansions, the
series of the products converges absolutely in the block norms by (W1) and (W3), and its sum is the sum of the
operators `K_ι`". `chain_summable_all`: over all tuples the products are summable (the unlinked ones vanish,
`chain_unlinked`). `chain_hasSum_all`: their sum is the product of the operators, by induction on the number of
factors, the sums over the first index and over the rest being taken in turn (`HasSum.prod_fiberwise`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity WalkProduct

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- The products of all tuples are summable: those of the unlinked tuples vanish (`chain_unlinked`), those of the
linked tuples are summable (`chain_summable`). -/
lemma chain_summable_all {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (m : ℕ) {E : Fin (m + 2) → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (hκ : ∀ i, (κ i).IsBlockNorm)
    {I : Fin (m + 1) → Type} (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ) (p : Fin (m + 1) → ℤ)
    (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hK : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    (A : ∀ l, E l →L[ℂ] E l) (hA : ∀ l U g y, (κ l).blk U (A l g) y ≤ (κ l).blk U g y)
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (f : E (Fin.last (m + 1))) :
    Summable fun ι : ∀ i, I i => chainComp (m + 1) E A (fun i => K i (ι i) Φ) f := by
  have hs := chain_summable (G := G) hsep hδ hr1 hlog m κ hκ ω b B p K hK hp (fun _ => A) (fun _ => hA) Φ hΦ f
  refine (Function.Injective.summable_iff Subtype.val_injective fun ι hι => ?_).mp hs
  have hnl : ¬ ChainLinked ω ι := fun h => hι ⟨⟨ι, h⟩, rfl⟩
  have hex : ∃ i : Fin m, ¬ (ω i.castSucc (ι i.castSucc)).Linked (ω i.succ (ι i.succ)) := by
    by_contra h
    push_neg at h
    exact hnl h
  rw [chain_unlinked (δ := δ) Φ.U m E κ (fun i => (hκ i).nonneg Φ.U) (fun i => (hκ i).dominates Φ.U) A
    (fun l g y => hA l Φ.U g y) (fun i => K i (ι i) Φ) (fun i => ω i (ι i)) (fun i => b i (ι i))
    (fun i => (hK i).b_nonneg _) p (fun i => (hK i).toBound (hΦ.mono (Set.subset_univ _))) hex]
  rfl

open Classical in
/-- **The products are an expansion of the product of the operators** (`lem:walk-calculus`(ii), (W4)): over all
tuples, the sum of `A₀K_{0,ι₀}A₁⋯K_{m,ι_m}A_{m+1}f` is `A₀K₀A₁⋯K_mA_{m+1}f`, by induction on `m`: the sum over the
later indices is the product of the later operators, the series being summable (`chain_summable_all`), and the sums
over the first index and the rest may be taken in turn (`HasSum.prod_fiberwise`). -/
theorem chain_hasSum_all {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) : ∀ (m : ℕ) (E : Fin (m + 2) → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (_hκ : ∀ i, (κ i).IsBlockNorm)
    (I : Fin (m + 1) → Type) (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ)
    (p : Fin (m + 1) → ℤ) (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (_hK : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i))
    (_hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    (A : ∀ l, E l →L[ℂ] E l) (_hA : ∀ l U g y, (κ l).blk U (A l g) y ≤ (κ l).blk U g y)
    (Kop : ∀ i : Fin (m + 1), E i.succ →L[ℂ] E i.castSucc) (_hKop : ∀ i, IsWalkExpansion (K i) Φ (Kop i))
    (f : E (Fin.last (m + 1))),
    HasSum (fun ι : ∀ i, I i => chainComp (m + 1) E A (fun i => K i (ι i) Φ) f) (chainComp (m + 1) E A Kop f)
  | 0, E, _, _, _, κ, hκ, I, ω, b, B, p, K, hK, hp, A, hA, Kop, hKop, f => by
    letI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    have h0 := (hKop 0 (A (Fin.last 1) f)).mapL (A 0)
    exact (Equiv.piUnique I).hasSum_iff.mpr h0
  | m + 1, E, _, _, _, κ, hκ, I, ω, b, B, p, K, hK, hp, A, hA, Kop, hKop, f => by
    have hsumT := chain_summable_all (G := G) hsep hδ hr1 hlog (m + 1) κ hκ ω b B p K hK hp A hA Φ hΦ f
    set e := Fin.consEquiv I
    set T := fun ι : ∀ i, I i => chainComp (m + 2) E A (fun i => K i (ι i) Φ) f
    have hg : Summable (T ∘ e) := e.summable_iff.mpr hsumT
    have ih := chain_hasSum_all hsep hδ hr1 hlog Φ hΦ m (fun i => E i.succ) (fun i => κ i.succ)
      (fun i => hκ i.succ) (fun i => I i.succ) (fun i => ω i.succ) (fun i => b i.succ) (fun i => B i.succ)
      (fun i => p i.succ) (fun i => K i.succ) (fun i => hK i.succ) (fun i hi => by
        rw [sum_filter_succ p i]
        exact hp i.succ (by simp)) (fun i => A i.succ) (fun i => hA i.succ) (fun i => Kop i.succ)
      (fun i => hKop i.succ) f
    set TailOp := chainComp (m + 1) (fun i => E i.succ) (fun i => A i.succ) (fun i => Kop i.succ) f
    have hfib : ∀ x : I 0, HasSum (fun τ => (T ∘ e) (x, τ)) (A 0 (K 0 x Φ TailOp)) := by
      intro x
      have h := ih.mapL ((A 0).comp (K 0 x Φ))
      convert h using 1
      all_goals first | rfl | (funext τ; rfl)
    have hprod := hg.hasSum.prod_fiberwise hfib
    have hK0 := (hKop 0 TailOp).mapL (A 0)
    have heq := hprod.unique hK0
    have hT : HasSum (T ∘ e) (chainComp (m + 2) E A Kop f) := by
      rw [show chainComp (m + 2) E A Kop f = A 0 (Kop 0 TailOp) from rfl, ← heq]
      exact hg.hasSum
    exact e.hasSum_iff.mp hT

end WalkFamilies
end CoreLean

end
