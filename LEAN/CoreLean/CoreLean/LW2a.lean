module

public import CoreLean.DW3
public import CoreLean.VW4g4a
public import CoreLean.LW1d

@[expose] public section

/-! # `lem:landau-walks` on a wide Dirichlet domain `Ω_D`: the statement and the sequence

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

section LandauFamilies

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The terms of `(ℛ_ι)`**: `ℛ_ι = W'_ι₁ 𝒱_ι₂`. -/
abbrev lwKR {IW' IV : Type} {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW}
    (KW' : IW' → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)) (KV : IV → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :
    ProdIdx ωW' ωV → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  fun t Φ => (KW' t.1.1 Φ).comp (KV t.1.2 Φ)

/-- The product `ℛ_{ι₁}⋯ℛ_{ιₙ}` of a chain of `(ℛ_ι)`. -/
abbrev lwProdR {IW' IV : Type} {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW}
    (KW' : IW' → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)) (KV : IV → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (l : List (ProdIdx ωW' ωV)) (Φ : Quad S N) : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  l.foldr (fun t T => ((KW' t.1.1 Φ).comp (KV t.1.2 Φ)).comp T) (ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 S)))

/-- **The terms of the products** `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`. -/
abbrev lwKP {IW' IV IF : Type} {E₀ : Type} [TopologicalSpace E₀] [AddCommMonoid E₀] [Module ℂ E₀]
    {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW} {ωF : IF → RWalk hD RW}
    (KW' : IW' → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)) (KV : IV → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (KF : IF → Quad S N → E₀ →L[ℂ] Form1 N (SequenceAverages.N0 S)) : lwJP ωW' ωV ωF → Quad S N → E₀ →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  fun w Φ => (lwProdR KW' KV w.1.1 Φ).comp (KF w.1.2 Φ)

/-- **The terms of the union** of `(F_κ)` and of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`. -/
abbrev lwKU {IW' IV IF : Type} {E₀ : Type} [TopologicalSpace E₀] [AddCommMonoid E₀] [Module ℂ E₀]
    {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW} {ωF : IF → RWalk hD RW}
    (KW' : IW' → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)) (KV : IV → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (KF : IF → Quad S N → E₀ →L[ℂ] Form1 N (SequenceAverages.N0 S)) : IF ⊕ lwJP ωW' ωV ωF → Quad S N → E₀ →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  Sum.elim (fun w Φ => KF w Φ) (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωF) KW' KV KF)

end LandauFamilies

section LandauStatement

variable {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ}

/-- **The walks of `(ℛ_ι)`** of `lem:landau-walks` on a wide Dirichlet domain `Ω_D`: those of `s ↦ Gf_s` followed by those of `A ↦ 𝔰_A`. -/
abbrev lwTRW {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  prodW (dwTW hD RW hRW) (vwTIIW hD RW hRW)

/-- **The terms of `(ℛ_ι)`** on a wide Dirichlet domain `Ω_D`. -/
abbrev lwTRK (hG : G.LieInput) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  lwKR (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW)

end LandauStatement

open Classical in
/-- **`lem:landau-walks`** (core l. 10221) on a wide Dirichlet domain `Ω_D`. -/
def LandauWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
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
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) b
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
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Bw' + θπ) 1 (δ₀ / 2 ^ 18) (Sum.elim ωW (lwJPW ωW' ωV ωW)) b
        (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) ∧
      ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
    (∃ b : lwJP ωW' ωV ωW → ℝ,
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 θπ 1 (δ₀ / 2 ^ 18) (lwJPW ωW' ωV ωW) b
        (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) ∧
      ∀ Φ, good Φ → IsWalkExpansion (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωW) KW' KV KW) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
    (∃ b : IW' ⊕ lwJP ωW' ωV ωW' → ℝ,
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θπ') 1 (δ₀ / 2 ^ 18) (Sum.elim ωW' (lwJPW ωW' ωV ωW')) b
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
  refine ⟨⟨bR', hRf', fun Φ hΦ => ?_⟩, ⟨b₁, hf₁, fun Φ hΦ => ?_⟩, ⟨b₂, hf₂, fun Φ hΦ => ?_⟩,
    ⟨b₃, hf₃, fun Φ hΦ => ?_⟩, fun Φ hΦ => ?_⟩
  · obtain ⟨sA, hsx, hsA⟩ := eV Φ hΦ
    exact ⟨_, hRx Φ _ sA (hP Φ hΦ) (eW' Φ hΦ) hsx, fun A hA => congrArg (Gv Φ.U) (hsA A hA)⟩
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
