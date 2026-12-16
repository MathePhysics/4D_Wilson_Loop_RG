import CoreLean.GD29d
import CoreLean.SBW65

/-! # `thm:walk-structure` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 9992–9999. `WalkStructureStatementT` is `WalkStructureStatement` (`WalkLemmaStatements.lean`) with
the torus as the Dirichlet domain, in the setting of `ScalarBlockInverseWalksStatementT` and `GWalksStatementT`: `R_W`
is quantified before the constants (FINDINGS 8 Dec 2026, 12:09), and the conditions on `M_w` are the threshold
`m_w ≤ m_M`. The four clauses are the families of `lem:scalar-block-inverse-walks` and `lem:g-walks` and the same
families with the common constants `(2B_w, -4, 2^{-17}δ_sf)` and `(2B_w, 1, 2^{-17}δ_sf)`.

The proof takes the two lemmata at the larger thresholds, the smaller smallness numbers `a_w`, `c_w`, the smaller rate
`δ_sf` and the larger constant `B_w ≥ B_sf`: a family on `𝔔_w` with the number `c_w` is a family with every smaller
number (`IsWalkFamily.mono`, `Qw_mono`), with every smaller rate (`IsWalkFamily.mono_rate`) and with every larger
constant (`IsWalkFamily.mono_const`); admissibility and `WalkConfig` pass to the larger numbers
(`admissible_Qw_mono`, `walkConfig_mono`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`thm:walk-structure`** (core l. 9992) at `Ω_D = 𝕋`: the block inverse and `G` are expansions in families of walk
terms on `𝔔_w` with the constants `(2B_w, -4, 2^{-17}δ_sf)` and `(2B_w, 1, 2^{-17}δ_sf)`, together with the families of
`lem:scalar-block-inverse-walks` and `lem:g-walks` at the same constants `B_sf ≤ B_w`, `δ_sf`. -/
def WalkStructureStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Bsf Bw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Bsf ∧ Bsf ≤ Bw ∧ 0 < δsf ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  let Cinv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
  let Gv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S))
  -- `lem:scalar-block-inverse-walks`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)),
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bsf) (-4) (δsf / 2 ^ 8) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Cinv Φ.U)) ∧
  -- `lem:g-walks`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 12) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Gv Φ.U)) ∧
  -- `thm:walk-structure`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)),
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bw) (-4) (δsf / 2 ^ 17) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Cinv Φ.U)) ∧
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 17) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Gv Φ.U)

open Classical in
/-- **`thm:walk-structure`** (core l. 9992) at `Ω_D = 𝕋`: the block inverse and `G` are expansions in families of walk
terms on `𝔔_w` with the constants `(2B_w, -4, 2^{-17}δ_sf)` and `(2B_w, 1, 2^{-17}δ_sf)`, together with the families of
`lem:scalar-block-inverse-walks` and `lem:g-walks` at the same constants `B_sf ≤ B_w`, `δ_sf`; the walks of the
families of `G` begin with a cube of the radius `0` (`lem:g-walks`). -/
def WalkStructureStatementT' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Bsf Bw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Bsf ∧ Bsf ≤ Bw ∧ 0 < δsf ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  let Cinv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
  let Gv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S))
  -- `lem:scalar-block-inverse-walks`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)),
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bsf) (-4) (δsf / 2 ^ 8) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Cinv Φ.U)) ∧
  -- `lem:g-walks`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    (∀ ι, (ω ι).first.2 = 0) ∧ LieValued G K ∧
    (∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) ∧
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 12) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Gv Φ.U)) ∧
  -- `thm:walk-structure`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)),
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bw) (-4) (δsf / 2 ^ 17) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Cinv Φ.U)) ∧
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    (∀ ι, (ω ι).first.2 = 0) ∧ LieValued G K ∧
    (∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) ∧
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 17) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Gv Φ.U)

/-- `min a b / 2 ^ k ≤ a / 2 ^ l` for `l ≤ k` and `0 ≤ min a b`. -/
lemma min_div_pow_le {a b : ℝ} (h : 0 ≤ min a b) {k l : ℕ} (hkl : l ≤ k) : min a b / 2 ^ k ≤ a / 2 ^ l :=
  (div_le_div_of_nonneg_left h (by positivity) (pow_le_pow_right₀ (by norm_num) hkl)).trans
    (div_le_div_of_nonneg_right (min_le_left a b) (by positivity))

/-- **`thm:walk-structure`** (core l. 9992) at `Ω_D = 𝕋`, with the radius `0` of the first cubes of the walks of `G`. -/
theorem walk_structure_T' (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : WalkStructureStatementT' G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, B₁, δ₁, haw₁, hcw₁, hB₁, hδ₁, h₁⟩ :=
    scalar_block_inverse_walks_T G hGc hG hconn R₀ h28 RW hRW
  obtain ⟨m₂, e₂, mw₂, aw₂, cw₂, B₂, δ₂, haw₂, hcw₂, hB₂, hδ₂, h₂⟩ :=
    g_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨m₁ + m₂, e₁ + e₂, mw₁ + mw₂, min aw₁ aw₂, min cw₁ cw₂, B₁, max B₁ B₂, min δ₁ δ₂, lt_min haw₁ haw₂,
    lt_min hcw₁ hcw₂, hB₁, le_max_left _ _, hδ, ?_⟩
  intro S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep hD 𝔔 D good Cinv Gv
  obtain ⟨I₁, ω₁, b₁, K₁, hf₁, hx₁⟩ :=
    h₁ S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨I₂, ω₂, b₂, K₂, hr₂, hl₂, hv₂, hf₂, hx₂⟩ :=
    h₂ S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  have hf₁' := hf₁.mono (Qw_mono G (min_le_left cw₁ cw₂))
  have hf₂' := hf₂.mono (Qw_mono G (min_le_right cw₁ cw₂))
  have hg₁ : ∀ Φ, good Φ → Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw₁) Set.univ Φ ∧
      WalkConfig G S Set.univ aw₁ Φ.U := fun Φ hΦ =>
    ⟨admissible_Qw_mono (min_le_left _ _) hΦ.1, walkConfig_mono (min_le_left _ _) hΦ.2⟩
  have hg₂ : ∀ Φ, good Φ → Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw₂) Set.univ Φ ∧
      WalkConfig G S Set.univ aw₂ Φ.U := fun Φ hΦ =>
    ⟨admissible_Qw_mono (min_le_right _ _) hΦ.1, walkConfig_mono (min_le_right _ _) hΦ.2⟩
  have hB1 : 2 * B₁ ≤ 2 * max B₁ B₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  have hB2 : 2 * B₂ ≤ 2 * max B₁ B₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  have hmin' : 0 ≤ min δ₂ δ₁ := (min_comm δ₁ δ₂ ▸ hδ).le
  have hr2 : ∀ k : ℕ, 12 ≤ k → min δ₁ δ₂ / 2 ^ k ≤ δ₂ / 2 ^ 12 := fun k hk => by
    rw [min_comm]; exact min_div_pow_le hmin' hk
  refine ⟨⟨I₁, ω₁, b₁, K₁, hf₁'.mono_rate pointData_nonneg (min_div_pow_le hδ.le le_rfl),
      fun Φ hΦ => hx₁ Φ (hg₁ Φ hΦ)⟩,
    ⟨I₂, ω₂, b₂, K₂, hr₂, hl₂, hv₂, (hf₂'.mono_const hB2).mono_rate src1_nonneg (hr2 12 le_rfl), fun Φ hΦ => hx₂ Φ (hg₂ Φ hΦ)⟩,
    ⟨I₁, ω₁, b₁, K₁, (hf₁'.mono_const hB1).mono_rate pointData_nonneg (min_div_pow_le hδ.le (by norm_num)),
      fun Φ hΦ => hx₁ Φ (hg₁ Φ hΦ)⟩,
    I₂, ω₂, b₂, K₂, hr₂, hl₂, hv₂, (hf₂'.mono_const hB2).mono_rate src1_nonneg (hr2 17 (by norm_num)),
      fun Φ hΦ => hx₂ Φ (hg₂ Φ hΦ)⟩

/-- **`thm:walk-structure`** (core l. 9992) at `Ω_D = 𝕋`. -/
theorem walk_structure_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : WalkStructureStatementT G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₀, e₀, mw, aw, cw, Bsf, Bw, δsf, h1, h2, h3, h4, h5, h⟩ :=
    walk_structure_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  refine ⟨m₀, e₀, mw, aw, cw, Bsf, Bw, δsf, h1, h2, h3, h4, h5, ?_⟩
  intro S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep hD
  obtain ⟨c1, ⟨I₂, ω₂, b₂, K₂, -, -, -, hf₂, hx₂⟩, c3, I₄, ω₄, b₄, K₄, -, -, -, hf₄, hx₄⟩ :=
    h S hSL hM hR hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep hD
  exact ⟨c1, ⟨I₂, ω₂, b₂, K₂, hf₂, hx₂⟩, c3, I₄, ω₄, b₄, K₄, hf₄, hx₄⟩

end WalkFamilies
end CoreLean

end
