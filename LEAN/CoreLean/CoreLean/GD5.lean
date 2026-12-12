import CoreLean.GD4

/-! # `lem:g-walks`: products of `0`-form factors followed by a factor from sources

BALABAN_CORE.tex, proof of `lem:g-walks`, "the families of the parts" (l. 9971–9984): each of (G3)–(G11) is a product of
factors of `0`-forms (global families, and families of one cube) followed by a factor from sources (`1`-forms) to
`0`-forms of the same cube (`𝒢_□`, or `𝒵^u_□` in (G9)). `prod_diag_G` forms it in two steps: the diagonal products of the
`0`-form factors (`prod_diag`, with `sourceKind` and the restrictions `restCLM` at every junction), then the last factor
(`attachG`), with the expansions of the first products cube by cube (`prod_diag_fib`). With a separation `D` of the
restriction sets of every cube, the first step has the factor `e^{-δD/4}` (and the rate `δ/4`), which the second keeps.
* `source_act_zero`, `prod_diag_G`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
lemma source_act_zero (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (sourceKind (N := N) (S := S)).act u (0 : Fine → Mat) = 0 := by
  funext x
  simp [sourceKind, Ad]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **A product of `0`-form factors followed by a factor from sources**, diagonal in the cubes of the factors of one cube
and of the last factor: a family with the constants of the two steps of `lem:walk-calculus`(ii), with the separation
factor if the restriction sets of every cube are `D` apart, and an expansion of `Σ_q A₀(q)K₀⋯K_{n-1}A_n(q)K_Z(q)`. -/
theorem prod_diag_G (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (n : ℕ) (hn : 2 ≤ n) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Bv : Fin n → ℝ) (p : Fin n → ℤ) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (K : ∀ i, I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat))
    (hfam : ∀ i, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (Bv i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin n, 1 ≤ i.1 → |((∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    {Q : Type} [Fintype Q] (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q)
    (hg : ∀ x, loc i₀ x = some (g x)) (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) :
    let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
    let Bc := (c * countN2 S.L RW) ^ (n - 1) * ∏ i, Bv i
    ∃ (J : Type) (K' : J → Quad S N → Forms →L[ℂ] (Fine → Mat)),
      (∃ (ω' : J → RWalk hD RW) (b' : J → ℝ),
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW * (Bc * BZ)) (∑ i, p i + pZ)
          (δ / 2 / 2) ω' b' K') ∧
      (∀ (i k : Fin (n + 1)) (D : ℝ), i < k → 0 ≤ D →
        (∀ q y y', inOpt (Yq q i) y → inOpt (Yq q k) y' → D ≤ S.dF y.1 y'.1) →
        ∃ (ω' : J → RWalk hD RW) (b' : J → ℝ),
          IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
            ((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
              (Real.exp (-(δ * D / 4)) * Bc * BZ)) (∑ i, p i + pZ) (δ / 4 / 2) ω' b' K') ∧
      ∀ (Φ : Quad S N) (Kop : Q → ∀ i : Fin n, (Fine → Mat) →L[ℂ] (Fine → Mat)), Admissible hD RW 𝔔 Set.univ Φ →
        (∀ q i, IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) Φ
          (Kop q i)) →
        IsWalkExpansion K' Φ
          (∑ q, (chainComp n (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) (Yq q)) (Kop q)).comp (KZ q Φ)) := by
  intro c Bc
  have hY : ∀ q (l : Fin (n + 1)), (Yq q l).isSome → (sourceKind (N := N) (S := S)).RestrictsBlocks ∧
      (∀ X X' f, (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
        (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
        (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
          (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) :=
    fun _ _ _ => ⟨source_restrictsBlocks, source_rest_rest, source_rest_act⟩
  have hlog1 : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlog2 : 4 * Sc * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨ω', -, hF, hSep, -⟩ := prod_diag G hD RW h28 hsep n hn hδ hSc hr1 hlog1 (E := fun _ => Fine → Mat)
    (fun _ => sourceKind) (fun _ => restCLM S N) (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm)
    (fun _ u => source_act_zero u) 𝔔 Bv p ω b K hfam hp loc i₀ g hg Yq hY
  have hfib := prod_diag_fib G hD RW h28 hsep n hn hδ hSc hr1 hlog1 (E := fun _ => Fine → Mat)
    (fun _ => sourceKind) (fun _ => restCLM S N) (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm)
    (fun _ u => source_act_zero u) 𝔔 Bv p ω b K hfam hp loc i₀ g hg Yq hY
  have hnn1 : ∀ U f y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y := sourceKind1_isBlockNorm.nonneg
  obtain ⟨ω'', hF2, hE2⟩ := attachG G hD RW h28 hsep (δ := δ / 2) (by positivity) hSc hr2 hlog2 𝔔 hF
    (fun ι => g (ι.1.1 i₀)) (hZ.mono_rate hnn1 (by linarith)) hpZ
  refine ⟨_, _, ⟨ω'', _, hF2.recast rfl rfl (fun _ => rfl) (fun _ _ => rfl)⟩, fun i k D hik hD0 hYD => ?_,
    fun Φ Kop hΦ hK => hE2 Φ _ hΦ (hfib Φ Kop hΦ hK)⟩
  obtain ⟨ω3, hF3, -⟩ := attachG G hD RW h28 hsep (δ := δ / 4) (by positivity) hSc hr4 hlog 𝔔
    (hSep i k D hik hD0 hYD) (fun ι => g (ι.1.1 i₀)) (hZ.mono_rate hnn1 (by linarith)) hpZ
  exact ⟨ω3, _, hF3.recast (by ring) rfl (fun _ => rfl) (fun _ _ => rfl)⟩

end WalkFamilies
end CoreLean

end
