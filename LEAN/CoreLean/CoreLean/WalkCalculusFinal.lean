module

public import CoreLean.WalkCalculusFamily
public import CoreLean.WalkCalculusOne
public import CoreLean.UnitInverseII2

@[expose] public section

/-! # `lem:walk-calculus` (BALABAN_CORE.tex, l. 9827–9853)

`walk_calculus_T`: the statement `WalkCalculusStatementT`. Part (i) is `walk_calculus_i`. In part (ii) the linked
tuples of the statement are those of `ChainLinked` (`linked_iff_chain`); the unlinked products vanish
(`chain_unlinked`); the products with the composed walks `chainWalkS` form the family of `chainS_family`, and with
the separation `D` of `Y_i` and `Y_k` that of `chainS_family_sep`, both carried to the linked tuples of the
statement by `IsWalkFamily.embed`; they are summable (`chain_summable`), and when `Y` does not depend on the tuple
they are an expansion of the product of the operators: the expansion over all tuples (`chain_hasSum_all`)
restricted to the linked ones, off which the terms vanish. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity WalkProduct

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

open Classical in
/-- **`lem:walk-calculus`** (core l. 9827), `WalkCalculusStatementT`. -/
theorem walk_calculus_T (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (RW : ℕ) : WalkCalculusStatementT G hD RW := by
  intro _h28 RM
  refine ⟨fun r hr E₁ E₂ _ _ _ _ κ₁ κ₂ 𝔔 b p δ T hb hδ hn hloc hholo hcov hbb =>
    walk_calculus_i G r hr κ₁ κ₂ 𝔔 b p δ T hb hδ hn hloc hholo hcov hbb, ?_⟩
  intro hsep n hn δ Sc hδ hSc hr1 hlog
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro E _ _ _ κ Rst hRst hκ 𝔔 B p I ω b K hK hp Y hY A Kc Linked J c numb Bc
  -- the maps `A ι l`
  have hAblk : ∀ ι l U g y, (κ l).blk U (A ι l g) y ≤ (κ l).blk U g y := fun ι l U g y =>
    optA_blk_le (κ l) (Rst l) (hRst l) (fun U f y => (hκ l).nonneg U f y) (Y ι l)
      (fun h => (hY ι l h).1) U g y
  have hAvan : ∀ ι l U g y, y ∉ {y | inOpt (Y ι l) y} → (κ l).blk U (A ι l g) y = 0 := fun ι l U g y hy =>
    optA_vanish (κ l) (Rst l) (hRst l) (Y ι l) (fun h => (hY ι l h).1) U g y hy
  have hArest : ∀ ι X g, A ι (Fin.last (m + 1)) ((κ (Fin.last (m + 1))).rest X g) =
      (κ (Fin.last (m + 1))).rest X (A ι (Fin.last (m + 1)) g) := fun ι X g =>
    optA_rest (κ _) (Rst _) (hRst _) (Y ι _) (fun h => (hY ι _ h).2.1) X g
  have hAact : ∀ ι l (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) g,
      A ι l ((κ l).act u g) = (κ l).act u (A ι l g) := fun ι l u g =>
    optA_act (κ l) (Rst l) (hRst l) (Y ι l) (fun h => (hY ι l h).2.2) u g
  have hlog' : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := hlog
  -- the linked tuples of the statement and those of `ChainLinked`
  let e : J ≃ {ι : ∀ i, I i // ChainLinked ω ι} := Equiv.subtypeEquivRight fun ι => linked_iff_chain ω ι
  refine ⟨fun ι Φ hΦ hnl => ?_, fun ι => (chainWalkS m (fun i => ω i (ι.1 i)) (fun i => (e ι).2 i)).1,
    fun ι => chainWalkS_cubes m _ _, ?_, ?_, ?_⟩
  · -- the unlinked products vanish
    have hex : ∃ i : Fin m, ¬ (ω i.castSucc (ι i.castSucc)).Linked (ω i.succ (ι i.succ)) := by
      by_contra h
      push_neg at h
      exact hnl ((linked_iff_chain ω ι).2 h)
    exact chain_unlinked (δ := δ) Φ.U m E κ (fun i => (hκ i).nonneg Φ.U) (fun i => (hκ i).dominates Φ.U) (A ι)
      (fun l g y => hAblk ι l Φ.U g y) (fun i => K i (ι i) Φ) (fun i => ω i (ι i)) (fun i => b i (ι i))
      (fun i => (hK i).b_nonneg _) p
      (fun i => (hK i).toBound (hΦ.mono (Set.subset_iUnion (fun i => (ω i (ι i)).X) i))) hex
  · -- the family
    exact (chainS_family (G := G) (𝔔 := 𝔔) hsep hδ hr1 hlog' m κ (fun i => (hκ i).nonneg) ω b B p K hK hp A
      hAblk hArest hAact).embed e.toEmbedding
  · -- the family with the separation
    intro i k D hik hD0 hZ
    exact (chainS_family_sep (G := G) (𝔔 := 𝔔) hsep hδ hr1 hlog' m κ (fun i => (hκ i).nonneg) ω b B p K hK hp A
      hAblk hArest hAact (fun ι l => {y | inOpt (Y ι l) y}) hAvan i k D hik hD0
      (fun ι y hy y' hy' => hZ (e.symm ι) y y' hy hy')).embed e.toEmbedding
  · -- (W4)
    intro Φ Kop hΦ hKop
    refine ⟨fun f => ?_, fun hYc ι₀ f => ?_⟩
    · have h := chain_summable (G := G) hsep hδ hr1 hlog' m κ hκ ω b B p K hK hp A hAblk Φ hΦ f
      exact (e.summable_iff (f := fun ι : {ι : ∀ i, I i // ChainLinked ω ι} =>
        chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ) f)).mpr h
    · have hAc : ∀ ι, A ι = A ι₀ := fun ι => funext fun l => by
        show optA (Rst l) (Y ι l) = optA (Rst l) (Y ι₀ l)
        rw [hYc ι ι₀ l]
      have hall := chain_hasSum_all (G := G) hsep hδ hr1 hlog' Φ hΦ m E κ hκ I ω b B p K hK hp (A ι₀)
        (hAblk ι₀) Kop hKop f
      have hsupp : Function.support (fun ι : ∀ i, I i => chainComp (m + 1) E (A ι₀) (fun i => K i (ι i) Φ) f) ⊆
          {ι | Linked ι} := by
        intro ι hι
        by_contra hnl
        have hex : ∃ i : Fin m, ¬ (ω i.castSucc (ι i.castSucc)).Linked (ω i.succ (ι i.succ)) := by
          by_contra h
          push_neg at h
          exact hnl ((linked_iff_chain ω ι).2 h)
        apply hι
        show chainComp (m + 1) E (A ι₀) (fun i => K i (ι i) Φ) f = 0
        rw [chain_unlinked (δ := δ) Φ.U m E κ (fun i => (hκ i).nonneg Φ.U) (fun i => (hκ i).dominates Φ.U) (A ι₀)
          (fun l g y => hAblk ι₀ l Φ.U g y) (fun i => K i (ι i) Φ) (fun i => ω i (ι i)) (fun i => b i (ι i))
          (fun i => (hK i).b_nonneg _) p (fun i => (hK i).toBound (hΦ.mono (Set.subset_univ _))) hex]
        rfl
      have h : HasSum (fun ι : J => chainComp (m + 1) E (A ι₀) (fun i => K i (ι.1 i) Φ) f)
          (chainComp (m + 1) E (A ι₀) Kop f) := (hasSum_subtype_iff_of_support_subset hsupp).mpr hall
      convert h using 2 with ι
      show chainComp (m + 1) E (A ι.1) (fun i => K i (ι.1 i) Φ) f = _
      rw [hAc ι.1]

end WalkFamilies
end CoreLean
