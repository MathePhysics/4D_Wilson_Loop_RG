import CoreLean.LB3

/-! # `lem:minimiser-walks` on the torus: the statement at the actual operators

BALABAN_CORE.tex, `lem:minimiser-walks` (l. 10384–10452), in the setting of `cor:landau-block-inverse`(ii) on the torus
(`Ω_D = 𝕋`), with the operators themselves in place of the generic families of `MinimiserWalksStatement`, and with its
repairs (FINDINGS, 9 Dec 2026, 07:46 and 08:47): (ii) under `θ_Γ ≤ 2δ₀`; (iii) with the support of the outputs on `□̃⁰` of
the first cube proved, not assumed; (iv) on `𝔔_X = QXT` (the second entry of size `γ` there), with the terms `deltaTerm`
(the second entry restricted to `□̃_m^{r_m+4}`, the core's term at the admissible quadruples, `deltaTerm_eq_core`) on the
doubled walks, expanding `Δ^{(2)} = delta2D`; and the transpose identity at every quadruple. The constants are those of
the core, `C'_Δ = 160NC_QL⁹c₁(½, 2^{-5}δ_D)e^{18L²}` with an existential `C_Q`.

The families of the lemmata the core's proof uses (`lem:landau-walks`, `lem:local-units`(ii), `thm:walk-structure`,
`lem:block-inverse-walks`(iv), `cor:landau-block-inverse`) are not inputs here: their constants are existential, as in the
statements `LandauWalksStatementT`, `BlockInverseWalksStatementT`, `WalkStructureStatementT`.
* `MinimiserWalksStatementT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:minimiser-walks`** on the torus at the actual operators (see the module documentation). -/
def MinimiserWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (aw ccube cE δ₀ θΓ γb : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < cE ∧ 0 < δ₀ ∧ 0 < θΓ ∧
    θΓ ≤ 2 * δ₀ ∧ 0 < γb ∧
  ∀ mM : ℕ, ∃ (CQ Cπ Clf Cinv Bw' γ₀ : ℝ), 0 ≤ CQ ∧ 0 ≤ Cπ ∧ 0 ≤ Clf ∧ 0 ≤ Cinv ∧ 0 ≤ Bw' ∧ 0 < γ₀ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (RX : ℕ), 32 * S.L ≤ RX → RX ≤ RW →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
  let 𝔔Y := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let E := LBond S → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let δπ := δ₀ / 2 ^ 18
  let δD := min (θΓ / 8) (δπ / 4)
  let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
  let N2 := countN2 S.L RW
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CH := c1 (1 / 4) (δD / 2 ^ 4) * c1 (1 / 4) (δD / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Cπ * Clf * CXinv
  let CH0 := c1 (1 / 4) (θΓ / 2 ^ 4) * c1 (1 / 4) (θΓ / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Bw' * Clf * Cinv
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) δπ * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
  let Qa := fun Φ : Quad S N => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
  let Qsa := fun Φ : Quad S N => QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
  let Gv := fun Φ : Quad S N => SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D
    (PairConcrete.aC_ne S)
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let goodY := fun Φ : Quad S N => Admissible hD RW 𝔔Y Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  -- (i)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] F1),
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (hpiD hG D Φ))) ∧
  -- (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] F1),
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔Y CH0 (-1) (θΓ / 2 ^ 5) ω b K ∧
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K ι Φ = K ι Φ') ∧
    ∀ Φ, goodY Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (Gv Φ)).comp
        ((LinearMap.toContinuousLinearMap (Qsa Φ)).comp Inv))) ∧
  -- (iii) and (iv)
  (∃ (J : Type) (ωT : J → RWalk hD RW) (bT : J → ℝ) (KT : J → Quad S N → E3 →L[ℂ] E),
    IsWalkFamily G (divKind β) (dataKind S) 𝔔 CT' 0 (δD / 2 ^ 4) ωT bT KT ∧
    (∀ t Φ s (c : LBond S), cm c ∉ enl (ωT t).first.1 0 → KT t Φ s c = 0) ∧
    (∀ Φ, good Φ → IsWalkExpansion KT Φ (LinearMap.toContinuousLinearMap
      (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) ∘ₗ Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
    (∀ t, (ωT t).double.cubes = doubledCubes (ωT t).cubes) ∧
    (∃ bΔ : J → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 (CΔ' * CT' * γ) (-1) (δD / 2 ^ 6)
      (fun t => (ωT t).double) bΔ (fun t Φ => deltaTerm (ωT t) (KT t) Φ)) ∧
    (∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ →
      deltaTerm (ωT t) (KT t) Φ = LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (Φ.K, Φ.ψ, Φ.p)))) ∧
    ∀ Φ, good Φ → IsWalkExpansion (fun t Φ => deltaTerm (ωT t) (KT t) Φ) Φ
      (LinearMap.toContinuousLinearMap (delta2D hG D Φ))) ∧
  -- the transpose identity
  ∀ (Φ : Quad S N) (ν : E) (A : F1),
    dataFunctional ν (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) (Qa Φ (gpiD hG D Φ A))) =
      2 * pairForm1 (PairConcrete.aC S) (hpiD hG D Φ ν) A

end WalkFamilies
end CoreLean

end
