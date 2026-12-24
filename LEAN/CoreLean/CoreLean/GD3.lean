module

public import CoreLean.GD2

@[expose] public section

/-! # `lem:g-walks`: the diagonal products cube by cube, and the factor `𝒢_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "the families of the parts" (l. 9971–9984). The products (G3)–(G11) end with the
factor `𝒢_□`, from sources (`1`-forms) to `0`-forms, while the other factors map `0`-forms to `0`-forms. The products of
the other factors are formed with `prod_diag` (GD1) on `0`-forms; `𝒢_□` is attached by a second diagonal product of two
factors, whose expansion needs those of the first products cube by cube: `prod_diag_fib` gives, for each cube `q`, the
expansion of the diagonal products of the cube `q` (the others replaced by `0`) to `A₀(q)K₀⋯K_{n-1}A_n(q)`, the factors of
one cube taken at `q` (the argument of `prod_diag` for one `q`, restricted to the diagonal tuples).
* `prod_diag_fib`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The diagonal products of one cube** (`lem:walk-calculus`(ii) restricted to the diagonal tuples of the cube `q`,
the others replaced by `0`): an expansion of `A₀(q)K₀⋯K_{n-1}A_n(q)`, the factors of one cube taken at `q`. -/
theorem prod_diag_fib (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (n : ℕ) (hn : 2 ≤ n) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {E : Fin (n + 1) → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (Rst : ∀ i, Set Fine → E i →L[ℂ] E i)
    (hRst : ∀ i X f, Rst i X f = (κ i).rest X f) (hbn : ∀ i, (κ i).IsBlockNorm) (hact : ∀ i u, (κ i).act u 0 = 0)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Bv : Fin n → ℝ) (p : Fin n → ℤ) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc)
    (hfam : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (Bv i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin n, 1 ≤ i.1 → |((∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    {Q : Type} [Fintype Q] (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q)
    (hg : ∀ x, loc i₀ x = some (g x)) (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    (hY : ∀ q l, (Yq q l).isSome → (κ l).RestrictsBlocks ∧
      (∀ X X' f, (κ l).rest X ((κ l).rest X' f) = (κ l).rest X' ((κ l).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f, (κ l).rest X ((κ l).act u f) = (κ l).act u ((κ l).rest X f)) :
    ∀ (Φ : Quad S N) (Kop : Q → ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc), Admissible hD RW 𝔔 Set.univ Φ →
      (∀ q i, IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) Φ
        (Kop q i)) → ∀ q,
      IsWalkExpansion (fun (ι : DiagIdx ω loc i₀ g) Φ =>
          if g (ι.1.1 i₀) = q then chainComp n E (restA Rst (Yq (g (ι.1.1 i₀)))) (fun i => K i (ι.1.1 i) Φ) else 0)
        Φ (chainComp n E (restA Rst (Yq q)) (Kop q)) := by
  obtain ⟨-, hii⟩ := walk_calculus_T G hD RW h28
  intro Φ Kop hΦ hK q₀ f
  have hq : ∀ q, HasSum (fun j : {ι : ∀ i, I i // LinkedT ω ι} =>
      if (∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)) ∧ g (j.1 i₀) = q then
        chainComp n E (restA Rst (Yq (g (j.1 i₀)))) (fun i => K i (j.1 i) Φ) f else 0)
      (chainComp n E (restA Rst (Yq q)) (Kop q) f) := by
    intro q
    by_cases hne : Nonempty (∀ i, I i)
    · obtain ⟨ι₀⟩ := hne
      have hfq : ∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (Bv i) (p i) δ (ω i)
          (fun x => if loc i x = none ∨ loc i x = some q then b i x else 0)
          (fun x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) := fun i =>
        (hfam i).filterP (hbn _) (hact _) _
      obtain ⟨-, -, -, -, -, hE⟩ := hii hsep n hn δ Sc hδ hSc hr1 hlog κ Rst hRst hbn 𝔔 Bv p ω
        (fun i x => if loc i x = none ∨ loc i x = some q then b i x else 0)
        (fun i x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) hfq hp
        (fun _ => Yq q) (fun _ l h => hY q l h)
      have h1 := (hE Φ (Kop q) hΦ (hK q)).2 (fun _ _ _ => rfl) ι₀ f
      refine HasSum.congr_fun h1 fun j => ?_
      by_cases hall : ∀ i, loc i (j.1 i) = none ∨ loc i (j.1 i) = some q
      · have hgq : g (j.1 i₀) = q := by
          rcases hall i₀ with h | h
          · rw [hg] at h; exact absurd h (by simp)
          · rw [hg] at h; exact Option.some_injective _ h
        have hdiag : ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀) := by
          intro i q' hq'
          rcases hall i with h | h
          · rw [h] at hq'; exact absurd hq' (by simp)
          · rw [h] at hq'; rw [hgq]; exact (Option.some_injective _ hq').symm
        rw [if_pos ⟨hdiag, hgq⟩, hgq]
        show chainComp n E (restA Rst (Yq q)) (fun i => K i (j.1 i) Φ) f =
          chainComp n E (restA Rst (Yq q))
            (fun i => if loc i (j.1 i) = none ∨ loc i (j.1 i) = some q then K i (j.1 i) Φ else 0) f
        congr 2
        funext i
        rw [if_pos (hall i)]
      · push_neg at hall
        obtain ⟨i, hi1, hi2⟩ := hall
        have hnd : ¬((∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)) ∧ g (j.1 i₀) = q) := by
          rintro ⟨hd, hgq⟩
          cases h : loc i (j.1 i) with
          | none => exact hi1 h
          | some q' => exact hi2 (by rw [h, hd i q' h, hgq])
        rw [if_neg hnd]
        show (0 : E 0) = chainComp n E (restA Rst (Yq q))
          (fun i => if loc i (j.1 i) = none ∨ loc i (j.1 i) = some q then K i (j.1 i) Φ else 0) f
        rw [chainComp_eq_zero _ _ i (by simp only [if_neg (not_or.2 ⟨hi1, hi2⟩)])]
        rfl
    · rw [not_nonempty_iff, isEmpty_pi] at hne
      obtain ⟨i, hi⟩ := hne
      have hz : Kop q i = 0 := by
        ext g' x
        have := ((hK q i) g').unique hasSum_empty
        rw [this]
        rfl
      haveI : IsEmpty {ι : ∀ i, I i // LinkedT ω ι} := ⟨fun j => hi.false (j.1 i)⟩
      rw [chainComp_eq_zero _ _ i hz]
      exact hasSum_empty
  have hs := (hasSum_subtype_iff_indicator (s := {j : {ι : ∀ i, I i // LinkedT ω ι} |
    ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)})
    (f := fun j => if g (j.1 i₀) = q₀ then
      chainComp n E (restA Rst (Yq (g (j.1 i₀)))) (fun i => K i (j.1 i) Φ) f else 0)).2 (by
      refine HasSum.congr_fun (hq q₀) fun j => ?_
      by_cases hd : ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)
      · rw [Set.indicator_of_mem (s := {j : {ι : ∀ i, I i // LinkedT ω ι} |
          ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)}) hd]
        by_cases hgq : g (j.1 i₀) = q₀
        · rw [if_pos hgq, if_pos ⟨hd, hgq⟩]
        · rw [if_neg hgq, if_neg fun h => hgq h.2]
      · rw [Set.indicator_of_notMem (s := {j : {ι : ∀ i, I i // LinkedT ω ι} |
          ∀ i q', loc i (j.1 i) = some q' → q' = g (j.1 i₀)}) hd, if_neg fun h => hd h.1])
  refine HasSum.congr_fun hs fun ι => ?_
  by_cases hgq : g (ι.1.1 i₀) = q₀
  · simp only [if_pos hgq]
    exact (if_pos hgq).symm
  · simp only [if_neg hgq, ContinuousLinearMap.zero_apply]
    exact (if_neg hgq).symm

end WalkFamilies
end CoreLean

end
