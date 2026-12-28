module

public import CoreLean.LW2b
public import CoreLean.DW4

@[expose] public section

/-! # `lem:landau-walks` on a wide Dirichlet domain `Ω_D`, with the radii of the last cubes of the family of `s ↦ G_πf_s`

`LandauWalksStatementT'` is `LandauWalksStatementT` with the clause that the last cube of every walk of the family of
`s ↦ G_πf_s` has the radius `0`: the terms of that family are the terms `F_κ` of the family of `s ↦ Gf_s`
(`divergence_walks_T'`, last cubes of radius `0`) and the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`, whose walks end with that of
`F_κ` (`landau_perS`). `lw_T_S'` and `landau_walks_T'` are `lw_T_S` and `landau_walks_T` with this clause (the same
proofs). Used by `lem:minimiser-walks`(iv) (core l. 10425: the terms `𝒯_κ` read their input on `□̃_m⁴`).
* `RWalk.last_of_append''`, `LandauWalksStatementT'`, `lw_T_S'`, `landau_walks_T'`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:landau-walks`** (core l. 10221) on a wide Dirichlet domain `Ω_D`, with the radius `0` of the last cubes of the family of
`s ↦ G_πf_s`. -/
def LandauWalksStatementT' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ Kθ Kπ Cπ : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kπ ∧ 0 ≤ Cπ ∧ ∀ γ : ℝ, 0 < γ →
    (R₀.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
  -- (i)
  (∃ b : ProdIdx (dwTW hD RW hRW) (vwTIIW hD RW hRW) → ℝ,
    IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 (Kθ * γ) 0 (δ₀ / 2 ^ 16) (lwTRW hD RW hRW) b
    (lwTRK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → ∃ Rop : F1 →L[ℂ] F1, IsWalkExpansion (lwTRK hG hme heM hD RW hRW) Φ Rop ∧
      ∀ A, SequenceOperators.piF1 hG D A = A → Rop A = Gv Φ.U (deltaPiD hG D Φ A)) ∧
  -- (ii)
  (∃ b : gwsIdx hD RW hRW ⊕ lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW) → ℝ,
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))) b
    (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
  (∃ b : lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW) → ℝ,
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Kπ * γ) 1 (δ₀ / 2 ^ 18) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)) b
    (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
  (∃ b : dwTI hD RW hRW ⊕ lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW) → ℝ,
    (∀ i, ((Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) i).last.2 = 0) ∧ IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) b
    (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
  -- (iii)
  ∀ Φ, good Φ → IsUnit (ckern (SequenceOperators.piF1 hG D)
    (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
      deltaPiD hG D Φ))

open Classical in
/-- `LandauWalksStatementT'` with the radius `0` of the first cubes of the walks of the families of `G_π` and of
`G_π - G` (their first factors are terms of the families of `G` and of `lem:divergence-walks`). -/
def LandauWalksStatementT'' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ Kθ Kπ Cπ : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kπ ∧ 0 ≤ Cπ ∧ ∀ γ : ℝ, 0 < γ →
    (R₀.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
  -- (i)
  (∃ b : ProdIdx (dwTW hD RW hRW) (vwTIIW hD RW hRW) → ℝ,
    IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 (Kθ * γ) 0 (δ₀ / 2 ^ 16) (lwTRW hD RW hRW) b
    (lwTRK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → ∃ Rop : F1 →L[ℂ] F1, IsWalkExpansion (lwTRK hG hme heM hD RW hRW) Φ Rop ∧
      ∀ A, SequenceOperators.piF1 hG D A = A → Rop A = Gv Φ.U (deltaPiD hG D Φ A)) ∧
  -- (ii)
  (∃ b : gwsIdx hD RW hRW ⊕ lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW) → ℝ,
    (∀ i, ((Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))) i).first.2 = 0) ∧ LieValued G (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧ (∀ i Φ f μ x, x ∉ enl ((Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))) i).first.1 0 → (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) i Φ f μ x = 0) ∧
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))) b
    (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
  (∃ b : lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW) → ℝ,
    (∀ i, ((lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)) i).first.2 = 0) ∧ LieValued G (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧ (∀ i Φ f μ x, x ∉ enl ((lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)) i).first.1 0 → (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) i Φ f μ x = 0) ∧
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Kπ * γ) 1 (δ₀ / 2 ^ 18) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)) b
    (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
  (∃ b : dwTI hD RW hRW ⊕ lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW) → ℝ,
    (∀ i, ((Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) i).last.2 = 0) ∧ IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) b
    (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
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
theorem lw_T_S' (hG : G.LieInput) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ₀ γ : ℝ}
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
    (hW'l : ∀ i, (ωW' i).last.2 = 0) (hWr : ∀ i, (ωW i).first.2 = 0) (hW'r : ∀ i, (ωW' i).first.2 = 0)
    (hWL : LieValued G KW) (hW'L : LieValued G KW')
    (hWV : (∀ ι Φ f μ x, x ∉ enl (ωW ι).first.1 0 → KW ι Φ f μ x = 0))
    (hW'V : (∀ ι Φ f μ x, x ∉ enl (ωW' ι).first.1 0 → KW' ι Φ f μ x = 0))
    (hV : IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ωV bV KV)
    (eW : ∀ Φ, good Φ → IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S))))
    (eW' : ∀ Φ, good Φ → IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) ∘ₗ
        fSource Φ.U)))
    (eV : ∀ Φ, good Φ → ∃ sA : F1 →L[ℂ] E3, IsWalkExpansion KV Φ sA ∧
      ∀ A, SequenceOperators.piF1 hG D A = A → fSource Φ.U (sA A) = deltaPiD hG D Φ A)
    (hθ : (S.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ) ≤ 1 / 2) :
    let θγ := (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ
    let θπ := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * Bw'
    let θπ' := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * CG
    let Gv := fun U : Config N (SequenceAverages.N0 S) =>
      SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
    (∃ b : ProdIdx ωW' ωV → ℝ,
      IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 θγ 0 (δ₀ / 2 ^ 16) (prodW ωW' ωV) b
      (lwKR (ωW' := ωW') (ωV := ωV) KW' KV) ∧
      ∀ Φ, good Φ → ∃ Rop : F1 →L[ℂ] F1, IsWalkExpansion (lwKR (ωW' := ωW') (ωV := ωV) KW' KV) Φ Rop ∧
      ∀ A, SequenceOperators.piF1 hG D A = A → Rop A = Gv Φ.U (deltaPiD hG D Φ A)) ∧
    (∃ b : IW ⊕ lwJP ωW' ωV ωW → ℝ,
      (∀ i, ((Sum.elim ωW (lwJPW ωW' ωV ωW)) i).first.2 = 0) ∧ LieValued G (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) ∧ (∀ i Φ f μ x, x ∉ enl ((Sum.elim ωW (lwJPW ωW' ωV ωW)) i).first.1 0 → (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) i Φ f μ x = 0) ∧
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Bw' + θπ) 1 (δ₀ / 2 ^ 18) (Sum.elim ωW (lwJPW ωW' ωV ωW)) b
      (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) ∧
      ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
    (∃ b : lwJP ωW' ωV ωW → ℝ,
      (∀ i, ((lwJPW ωW' ωV ωW) i).first.2 = 0) ∧ LieValued G (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) ∧ (∀ i Φ f μ x, x ∉ enl ((lwJPW ωW' ωV ωW) i).first.1 0 → (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) i Φ f μ x = 0) ∧
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 θπ 1 (δ₀ / 2 ^ 18) (lwJPW ωW' ωV ωW) b
      (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) ∧
      ∀ Φ, good Φ → IsWalkExpansion (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
    (∃ b : IW' ⊕ lwJP ωW' ωV ωW' → ℝ,
      (∀ i, ((Sum.elim ωW' (lwJPW ωW' ωV ωW')) i).last.2 = 0) ∧ IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θπ') 1 (δ₀ / 2 ^ 18) (Sum.elim ωW' (lwJPW ωW' ωV ωW')) b
      (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW') KW' KV KW') ∧
      ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW') KW' KV KW') Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
    ∀ Φ, good Φ → IsUnit (ckern (SequenceOperators.piF1 hG D)
      (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
        deltaPiD hG D Φ)) := by
  intro θγ θπ θπ' Gv
  obtain ⟨ωR, -, ⟨bR, hRf⟩, hRx⟩ := lw_R (G := G) h28 hsep β hδ₀ (hr 15 (by norm_num)).1 (hr 15 (by norm_num)).2.2
    hW' hV
  obtain ⟨⟨bR', hRf'⟩, ⟨⟨b₁, hf₁⟩, b₂, hf₂⟩, ⟨b₃, hf₃⟩, hiii⟩ :=
    landau_perS (G := G) hG h28 hsep β hδ₀ hr hW hW' hV hθ
  set ω₁ : IW ⊕ lwJP ωW' ωV ωW → RWalk hD RW := Sum.elim ωW (lwJPW ωW' ωV ωW) with hω₁
  set ω₂ : IW' ⊕ lwJP ωW' ωV ωW' → RWalk hD RW := Sum.elim ωW' (lwJPW ωW' ωV ωW') with hω₂
  have hc₁ : ∀ i, (ω₁ i).cubes = Sum.elim (fun w => (ωW w).cubes)
      (fun w => (w.1.1.map fun t => (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes).flatten ++ (ωW w.1.2).cubes) i := by
    rintro (w | w) <;> rfl
  have hc₂ : ∀ i, (ω₂ i).cubes = Sum.elim (fun w => (ωW' w).cubes)
      (fun w => (w.1.1.map fun t => (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes).flatten ++ (ωW' w.1.2).cubes) i := by
    rintro (w | w) <;> rfl
  -- the first cubes: of the family of `G`, or of the family of `lem:divergence-walks`, both of the radius `0`
  have hr₁ : ∀ i, (ω₁ i).first.2 = 0 := by
    rintro (w | w)
    · have h := hc₁ (Sum.inl w)
      have e : (ω₁ (Sum.inl w)).first = (ωW w).first := by
        unfold RWalk.first
        simp only [h]
        rfl
      rw [e]
      exact hWr w
    · have h := hc₁ (Sum.inr w)
      rcases hl : w.1.1 with _ | ⟨t, l⟩
      · have e : (ω₁ (Sum.inr w)).first = (ωW w.1.2).first := by
          unfold RWalk.first
          simp only [h, Sum.elim_inr, hl, List.map_nil, List.flatten_nil, List.nil_append]
        rw [e]
        exact hWr _
      · have e : (ω₁ (Sum.inr w)).first = (ωW' t.1.1).first := by
          unfold RWalk.first
          simp only [h, Sum.elim_inr, hl, List.map_cons, List.flatten_cons, List.append_assoc]
          exact List.head_append_of_ne_nil (ωW' t.1.1).ne
        rw [e]
        exact hW'r _
  -- the values: a product begins with a term of the family of `lem:divergence-walks`, with the same first cube
  have hv₁ : ∀ w (Φ : Quad S N) (f : F1) (μ : Fin 4)
      (x : Site (SequenceAverages.N0 S)), x ∉ enl (ω₁ (Sum.inr w)).first.1 0 →
      ((w.1.1.foldr (fun t T => ((KW' t.1.1 Φ).comp (KV t.1.2 Φ)).comp T) (ContinuousLinearMap.id ℂ F1)).comp
        (KW w.1.2 Φ)) f μ x = 0 := fun w Φ f μ x hx => by
    have h := hc₁ (Sum.inr w)
    have hne := w.2.1.1
    rcases hl : w.1.1 with _ | ⟨t, l⟩
    · exact absurd hl hne
    · have e : (ω₁ (Sum.inr w)).first = (ωW' t.1.1).first := by
        unfold RWalk.first
        simp only [h, Sum.elim_inr, hl, List.map_cons, List.flatten_cons, List.append_assoc]
        exact List.head_append_of_ne_nil (ωW' t.1.1).ne
      simp only [List.foldr_cons, ContinuousLinearMap.comp_apply]
      exact hW'V t.1.1 Φ _ μ x (by rw [← e]; exact hx)
  refine ⟨⟨bR', hRf', fun Φ hΦ => ?_⟩, ⟨b₁, hr₁, ?lie2, ?van2, hf₁, fun Φ hΦ => ?_⟩,
    ⟨b₂, fun w => hr₁ (Sum.inr w), ?lie3, ?van3, hf₂, fun Φ hΦ => ?_⟩,
    ⟨b₃, ?_, hf₃, fun Φ hΦ => ?_⟩, fun Φ hΦ => ?_⟩
  case lie2 =>
    rintro (w | w)
    exacts [hWL w, fun Φ _ μ x => lie_foldr G (fun (t : {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)}) => (KW' t.1.1 Φ).comp (KV t.1.2 Φ))
      (fun t _ μ x => hW'L t.1.1 Φ _ μ x) w.1.1 w.2.1.1 _ μ x]
  case van2 =>
    rintro (w | w)
    · intro Φ f μ x hx
      have e : (ω₁ (Sum.inl w)).first = (ωW w).first := by
        unfold RWalk.first
        simp only [hc₁ (Sum.inl w)]
        rfl
      exact hWV w Φ f μ x (by rw [← e]; exact hx)
    · exact hv₁ w
  case lie3 =>
    intro w Φ _ μ x
    exact lie_foldr G (fun (t : {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)}) => (KW' t.1.1 Φ).comp (KV t.1.2 Φ))
      (fun t _ μ x => hW'L t.1.1 Φ _ μ x) w.1.1 w.2.1.1 _ μ x
  case van3 => exact fun w => hv₁ w
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact ⟨_, hRx Φ _ sA (hP Φ hΦ) (eW' Φ hΦ) hsx, fun A hA => congrArg (Gv Φ.U) (hsA A hA)⟩
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).2.1
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).2.2.1
  · rintro (w | w)
    · have h := hc₂ (Sum.inl w)
      simp only [Sum.elim_inl] at h
      have h' : (ω₂ (Sum.inl w)).last = (ωW' w).last := by
        unfold RWalk.last
        simp only [h]
      rw [h']
      exact hW'l w
    · have h := hc₂ (Sum.inr w)
      simp only [Sum.elim_inr] at h
      rw [CoreLean.WalkFamilies.rw_last_app h]
      exact hW'l _
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).2.2.2
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact (hiii D Φ sA (hP Φ hΦ) (hKG Φ hΦ) (eW Φ hΦ) (eW' Φ hΦ) hsx hsA).1

end WalkFamilies
end CoreLean

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity CompressedInverse SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:landau-walks`** (core l. 10221) on a wide Dirichlet domain `Ω_D`, with the radii of the last cubes (`LandauWalksStatementT'`). -/
theorem landau_walks_T'' (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : LandauWalksStatementT'' G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  have hL0 : (0 : ℝ) ≤ R₀.L := by linarith
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₂, e₂, mw₂, au₂, cu₂, δd, hau₂, hcu₂, hδd, hDW⟩ :=
    divergence_walks_T'' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₃, e₃, mw₃, aw₃, cc₃, δv, haw₃, hcc₃, hδv, hVW⟩ :=
    vertex_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₄, e₄, mw₄, -, -, aw₄, haw₄, hVU⟩ := vector_unit_at_config R₀ G hGc hG hconn
  obtain ⟨δ₀, hδdef⟩ : ∃ δ : ℝ, δ = min (δsf / 2 ^ 15) (min δd δv) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδdef ▸ lt_min (by positivity) (lt_min hδd hδv)
  have hδ1 : δ₀ ≤ δsf / 2 ^ 15 := hδdef ▸ min_le_left _ _
  have hδ2 : δ₀ ≤ δd := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ₀ ≤ δv := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cc, hccdef⟩ : ∃ c : ℝ, c = min cw₁ (min cu₂ cc₃) := ⟨_, rfl⟩
  have hcc : 0 < cc := hccdef ▸ lt_min hcw₁ (lt_min hcu₂ hcc₃)
  have hc1 : cc ≤ cw₁ := hccdef ▸ min_le_left _ _
  have hc2 : cc ≤ cu₂ := hccdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : cc ≤ cc₃ := hccdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨aw, hawdef⟩ : ∃ a : ℝ, a = min aw₁ (min au₂ (min aw₃ aw₄)) := ⟨_, rfl⟩
  have haw : 0 < aw := hawdef ▸ lt_min haw₁ (lt_min hau₂ (lt_min haw₃ haw₄))
  have ha1 : aw ≤ aw₁ := hawdef ▸ min_le_left _ _
  have ha2 : aw ≤ au₂ := hawdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : aw ≤ aw₃ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : aw ≤ aw₄ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the thresholds
  choose nr hnr using fun k : Fin 19 => pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ (k : ℕ))) hL1
  choose nr' hnr' using fun k : Fin 19 => pow_unb_R ((R₀.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ (k : ℕ))) hL1
  choose nl hnl using fun k : Fin 19 => pow_unb_R (4 * Real.log R₀.L / (δ₀ / 2 ^ (k : ℕ))) hL1
  refine ⟨m₁ + m₂ + m₃ + m₄, e₁ + e₂ + e₃ + e₄, mw₁ + mw₂ + mw₃ + mw₄ + ∑ k, nr k + ∑ k, nr' k + ∑ k, nl k,
    aw, cc, δ₀, haw, hcc, hδ₀, ?_⟩
  intro mM
  obtain ⟨CG, hDWS⟩ := hDW mM
  obtain ⟨Cvx, hCvx, hVWS⟩ := hVW mM
  obtain ⟨c4, hc4def⟩ : ∃ x : ℝ, x = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) := ⟨_, rfl⟩
  obtain ⟨c2, hc2def⟩ : ∃ x : ℝ, x = (R₀.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) := ⟨_, rfl⟩
  have hc4p : 0 < c4 := hc4def ▸ c1_pos R₀ (by norm_num) (by positivity)
  have hc2p : 0 < c2 := hc2def ▸ c1_pos R₀ (by norm_num) (by positivity)
  have hc15 : 0 < (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) := c1_pos R₀ (by norm_num) (by positivity)
  have hN2 : 0 ≤ countN2 R₀.L RW := by unfold countN2; positivity
  obtain ⟨CG', hCG'⟩ : ∃ x : ℝ, x = max CG 0 := ⟨_, rfl⟩
  have hCG0 : 0 ≤ CG' := hCG' ▸ le_max_right _ _
  have hCGle : CG ≤ CG' := hCG' ▸ le_max_left _ _
  obtain ⟨B, hBdef⟩ : ∃ x : ℝ, x = max (2 * Bw) CG' := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBdef ▸ le_max_of_le_right hCG0
  have hBw : 2 * Bw ≤ B := hBdef ▸ le_max_left _ _
  have hCG : CG' ≤ B := hBdef ▸ le_max_right _ _
  obtain ⟨Kθ, hKθ⟩ : ∃ x : ℝ, x = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * R₀.L * countN2 R₀.L RW * CG' * Cvx :=
    ⟨_, rfl⟩
  have hKθ0 : 0 ≤ Kθ := by rw [hKθ]; positivity
  refine ⟨Kθ, 2 * c4 * R₀.L * countN2 R₀.L RW * Kθ * B, B + c4 * R₀.L * B / c2, hKθ0, by positivity,
    by positivity, ?_⟩
  intro γ hγ hθ S hSL hmM hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep ΩD hD hWD 𝔔 D good F1 E3 Gv
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  have hpow : ∀ n : ℕ, n ≤ S.mM → (R₀.L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := fun n hn => by
    rw [← hSL]; exact pow_le_pow_right₀ hL1S hn
  have hsr : ∑ k, nr k ≤ S.mM := by omega
  have hsr' : ∑ k, nr' k ≤ S.mM := by omega
  have hsl : ∑ k, nl k ≤ S.mM := by omega
  have hr : ∀ k : ℕ, k ≤ 18 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      4 * Real.log S.L ≤ δ₀ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    intro k hk
    have h1 : nr ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nr i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr
    have h2 : nr' ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nr' i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr'
    have h3 : nl ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nl i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsl
    refine ⟨?_, ?_, ?_⟩
    · rw [r1_congrL hSL]
      exact ((hnr ⟨k, by omega⟩).le.trans (hpow _ h1)).trans hXRM
    · rw [r1_congrL hSL]
      exact ((hnr' ⟨k, by omega⟩).le.trans (hpow _ h2)).trans hXRM
    · have hpos : 0 < δ₀ / 2 ^ k := div_pos hδ₀ (by positivity)
      have h := ((hnl ⟨k, by omega⟩).le.trans (hpow _ h3)).trans hXRM
      rw [div_le_iff₀ hpos] at h
      rw [show Real.log S.L = Real.log R₀.L by rw [hSL], mul_comm (δ₀ / 2 ^ k)]
      exact h
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have h28S : 28 ≤ S.L := hSL ▸ h28
  -- the inputs
  obtain ⟨-, -, -, bW, hWr, hWL, hWV, hWf, hWx⟩ :=
    hWS S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨bW', -, hW'r, hW'l, hW'L, hW'V, hW'f, hW'x⟩ :=
    hDWS S hSL hmM hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨-, -, -, bV, hVf, hVx, hVid, -⟩ :=
    hVWS γ hγ S hSL hmM hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have hgV : ∀ Φ, good Φ → Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cc₃ γ β) Set.univ Φ ∧
      WalkConfig G S ΩD aw₃ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC := fun Φ hΦ =>
    ⟨admissible_sub (QvT_mono G hc3 γ β) hΦ.1, walkConfig_mono ha3 hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2⟩
  obtain ⟨hI, hII, hII', hII'', hIII⟩ := lw_T_S' (G := G) (𝔔 := 𝔔) (good := good) hG h28S hsep β hδ₀ hr D
    (fun Φ hΦ => hΦ.1)
    (fun Φ hΦ => (hVU S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hD Φ.U
      (walkConfig_mono ha4 hΦ.2.1)).2)
    ((hWf.mono (QvT_sub_Qw G hc1 γ β)).mono_rate sk1.nonneg (by linarith))
    (((hW'f.mono (QvT_sub_Qw G hc2 γ β)).mono_rate dk.nonneg
      (div_le_div_of_nonneg_right hδ2 (by positivity))).mono_const hCGle) hW'l hWr hW'r hWL hW'L hWV hW'V
    ((hVf.mono (QvT_mono G hc3 γ β)).mono_rate fk1.nonneg (div_le_div_of_nonneg_right hδ3 (by positivity)))
    (fun Φ hΦ => hWx Φ ⟨admissible_sub (QvT_sub_Qw G hc1 γ β) hΦ.1, walkConfig_mono ha1 hΦ.2.1⟩)
    (fun Φ hΦ => hW'x Φ ⟨admissible_sub (QvT_sub_Qw G hc2 γ β) hΦ.1, walkConfig_mono ha2 hΦ.2.1⟩)
    (fun Φ hΦ => ⟨vwSAop hG D Φ (vwPsi hG hD Φ) (vwMt hG hD Φ), fun A => hVx Φ (hgV Φ hΦ) A, fun A => hVid Φ (hgV Φ hΦ) A⟩)
    (by
      rw [CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, hLS, hSL]
      calc _ = c2 * countN2 R₀.L RW * (Kθ * γ) := by rw [hc2def, hKθ]
        _ ≤ 1 / 2 := by rw [hc2def]; exact hθ)
  -- the constants
  have hθγ : (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG' * Cvx * γ = Kθ * γ := by
    rw [CoreLean.SFBounds.c1_congr hSL, hLS, hSL, hKθ]
  have hθ' : c2 * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 := by rw [hc2def]; exact hθ
  have hKγ : 0 ≤ Kθ * γ := mul_nonneg hKθ0 hγ.le
  have hBw0 : 0 ≤ 2 * Bw := by linarith
  have hN2S : countN2 S.L RW = countN2 R₀.L RW := by rw [hSL]
  refine ⟨?_, ?_, ?_, ?_, hIII⟩
  · obtain ⟨b, h, x⟩ := hI
    exact ⟨b, h.congr_params hθγ rfl rfl, x⟩
  · obtain ⟨b, hr, hl, hv, h, x⟩ := hII
    refine ⟨b, hr, hl, hv, h.mono_const ?_, x⟩
    rw [hθγ, CoreLean.SFBounds.c1_congr hSL, hLS, hN2S]
    have := lw_theta_pi_le hc4p.le hc2p hL0 hBw0 hθ'
    have h2 : c4 * R₀.L * (2 * Bw) / c2 ≤ c4 * R₀.L * B / c2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBw (by positivity)) hc2p.le
    rw [← hc4def]
    linarith
  · obtain ⟨b, hr, hl, hv, h, x⟩ := hII'
    refine ⟨b, hr, hl, hv, h.mono_const ?_, x⟩
    rw [hθγ, CoreLean.SFBounds.c1_congr hSL, hLS, hN2S, ← hc4def]
    calc 2 * c4 * R₀.L * countN2 R₀.L RW * (Kθ * γ) * (2 * Bw) ≤
        2 * c4 * R₀.L * countN2 R₀.L RW * (Kθ * γ) * B :=
          mul_le_mul_of_nonneg_left hBw (by positivity)
      _ = 2 * c4 * R₀.L * countN2 R₀.L RW * Kθ * B * γ := by ring
  · obtain ⟨b, hl, h, x⟩ := hII''
    refine ⟨b, hl, h.mono_const ?_, x⟩
    rw [hθγ, CoreLean.SFBounds.c1_congr hSL, hLS, hN2S]
    have := lw_theta_pi_le hc4p.le hc2p hL0 hCG0 hθ'
    have h2 : c4 * R₀.L * CG' / c2 ≤ c4 * R₀.L * B / c2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCG (by positivity)) hc2p.le
    rw [← hc4def]
    linarith

/-- **`lem:landau-walks`** on a wide Dirichlet domain `Ω_D` (`LandauWalksStatementT'`), from `landau_walks_T''`. -/
theorem landau_walks_T' (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : LandauWalksStatementT' G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₀, e₀, mw, aw, cc, δ₀, h1, h2, h3, h⟩ := landau_walks_T'' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  refine ⟨m₀, e₀, mw, aw, cc, δ₀, h1, h2, h3, fun mM => ?_⟩
  obtain ⟨Kθ, Kπ, Cπ, k1, k2, k3, hk⟩ := h mM
  refine ⟨Kθ, Kπ, Cπ, k1, k2, k3, ?_⟩
  intro γ hγ hθ S hSL hmM hM hR e m' hme heM a1 a2 a3 a4 a5 a6 a7 a8 a9 ΩD hD hWD
  obtain ⟨c1, ⟨b, -, -, -, f, x⟩, ⟨b', -, -, -, f', x'⟩, c4, c5⟩ :=
    hk γ hγ hθ S hSL hmM hM hR hme heM a1 a2 a3 a4 a5 a6 a7 a8 a9 hD
  exact ⟨c1, ⟨b, f, x⟩, ⟨b', f', x'⟩, c4, c5⟩

end WalkFamilies
end CoreLean

end
