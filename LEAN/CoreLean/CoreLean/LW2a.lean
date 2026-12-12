import CoreLean.LW1d

/-! # `lem:landau-walks` at `Ω_D = 𝕋`: the statement and the sequence

BALABAN_CORE.tex, `lem:landau-walks` (l. 10221–10236), in the setting of `VertexWalksStatementT`, with the condition on
`θ_γ = K_θγ` repaired (`c₁(½, 2^{-17}δ₀)`, FINDINGS 9 Dec, 06:57) and the constant `C_π` independent of `γ` (as in the
core: under the condition, `θ_π = 2c₁(2^{-17}δ₀)LN''θ_γB ≤ c₁(¼, 2^{-17}δ₀)LB/c₁(½, 2^{-17}δ₀)`). (i) records, as the
proof of (iii) uses and `lem:unit-second-entry` (l. 10798) quotes, that `(ℛ_ι)` is an expansion of `GΔ'_π` at the good
quadruples.
* `LandauWalksStatementT`, `lw_T_S`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:landau-walks`** (core l. 10221) at `Ω_D = 𝕋`. -/
def LandauWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ Kθ Kπ Cπ : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kπ ∧ 0 ≤ Cπ ∧ ∀ γ : ℝ, 0 < γ →
    (R₀.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
  -- (i)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
    IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 (Kθ * γ) 0 (δ₀ / 2 ^ 16) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (Gv Φ.U ∘ₗ deltaPiD hG D Φ))) ∧
  -- (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Kπ * γ) 1 (δ₀ / 2 ^ 18) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E3 →L[ℂ] F1),
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
  -- (iii)
  ∀ Φ, good Φ → IsUnit (ckern (SequenceOperators.piF1 hG D)
    (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
      deltaPiD hG D Φ))

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`lem:landau-walks` on one sequence, in the form of `LandauWalksStatementT`**: the families and their expansions
at the quadruples of a predicate `good`. -/
theorem lw_T_S (hG : G.LieInput) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ₀ γ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hr : ∀ k : ℕ, k ≤ 18 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ k) ≤ RM ∧
      4 * Real.log S.L ≤ δ₀ / 2 ^ k * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (D : Set Fine) {good : Quad S N → Prop}
    (hP : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hKG : ∀ Φ, good Φ → IsUnit (ckern (SequenceOperators.piF1 hG D)
      (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S))))
    {Bw' CG Cvx : ℝ} {IW IW' IV : Type}
    {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → F1 →L[ℂ] F1}
    {ωW' : IW' → RWalk hD RW} {bW' : IW' → ℝ} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    {ωV : IV → RWalk hD RW} {bV : IV → ℝ} {KV : IV → Quad S N → F1 →L[ℂ] E3}
    (hW : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωW bW KW)
    (hW' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) ωW' bW' KW')
    (hV : IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ωV bV KV)
    (eW : ∀ Φ, good Φ → IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S))))
    (eW' : ∀ Φ, good Φ → IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) ∘ₗ
        fSource Φ.U)))
    (eV : ∀ Φ, good Φ → ∃ sA : F1 →L[ℂ] E3, IsWalkExpansion KV Φ sA ∧ ∀ A, fSource Φ.U (sA A) = deltaPiD hG D Φ A)
    (hθ : (S.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ) ≤ 1 / 2) :
    let θγ := (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ
    let θπ := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * Bw'
    let θπ' := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * CG
    let Gv := fun U : Config N (SequenceAverages.N0 S) =>
      SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
      IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 θγ 0 (δ₀ / 2 ^ 16) ω b K ∧
      ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (Gv Φ.U ∘ₗ deltaPiD hG D Φ))) ∧
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Bw' + θπ) 1 (δ₀ / 2 ^ 18) ω b K ∧
      ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 θπ 1 (δ₀ / 2 ^ 18) ω b K ∧
      ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E3 →L[ℂ] F1),
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θπ') 1 (δ₀ / 2 ^ 18) ω b K ∧
      ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
    ∀ Φ, good Φ → IsUnit (ckern (SequenceOperators.piF1 hG D)
      (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
        deltaPiD hG D Φ)) := by
  intro θγ θπ θπ' Gv
  obtain ⟨ωR, -, ⟨bR, hRf⟩, hRx⟩ := lw_R (G := G) h28 hsep β hδ₀ (hr 15 (by norm_num)).1 (hr 15 (by norm_num)).2.2
    hW' hV
  obtain ⟨-, ⟨ω₁, -, ⟨b₁, hf₁⟩, b₂, hf₂⟩, ⟨ω₂, -, b₃, hf₃⟩, hiii⟩ :=
    landau_perS (G := G) hG h28 hsep β hδ₀ hr hW hW' hV hθ
  refine ⟨⟨_, ωR, bR, _, hRf, fun Φ hΦ => ?_⟩, ⟨_, ω₁, b₁, _, hf₁, fun Φ hΦ => ?_⟩,
    ⟨_, fun w => ω₁ (Sum.inr w), b₂, _, hf₂, fun Φ hΦ => ?_⟩, ⟨_, ω₂, b₃, _, hf₃, fun Φ hΦ => ?_⟩,
    fun Φ hΦ => ?_⟩
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    convert hRx Φ _ sA (hP Φ hΦ) (eW' Φ hΦ) hsx using 1
    refine ContinuousLinearMap.ext fun A => ?_
    show Gv Φ.U (deltaPiD hG D Φ A) = Gv Φ.U (fSource Φ.U (sA A))
    rw [hsA]
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).2.1
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).2.2.1
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).2.2.2
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).1

end WalkFamilies
end CoreLean

end
