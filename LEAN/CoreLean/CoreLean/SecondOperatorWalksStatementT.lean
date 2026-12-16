import CoreLean.SecondOperatorWalksAssembly
import CoreLean.MW4c2c
import CoreLean.DW3

/-!
# `cor:landau-block-inverse` and `lem:second-operator-walks` on the torus: the statement

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363) and `lem:second-operator-walks` (l. 10439), the top-level
statement in the setting of `MinimiserWalksStatementT`, with the constants of the core: after the block size `M_w`
(`m_M`) the numbers `C_Q`, `C_π`, `K_π`, `C_lf`, `C_inv`, `B'_w`, `C_G` and the bound `γ₀`; the constants of the families
are formed from them as in the lemmata (`θ_Z`, `θ'_c`, `θ^c_Z`, `C^{inv}_c`, `C̃`, …), the family of `Δ^{(2)}` having
`C'_ΔC'_Tγ` (`lem:minimiser-walks`(iv)). `𝔔_X` is a family of local domains (`c_E ≤ c_cube ≤ 1/256`).
* `SecondOperatorWalksStatementT`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The conclusions of `cor:landau-block-inverse` and `lem:second-operator-walks`** on one sequence `S` of the torus
with the Dirichlet data `hD`, at the constants of the statement. -/
def SOWConclusion (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW RX : ℕ)
    (β γ ccube cE aw δ₀ θΓ γb CQ Cπ Kπ Clf Cinv Bw' CG : ℝ) : Prop :=
  let 𝔔 := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let E := LBond S → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let δπ := δ₀ / 2 ^ 18
  let δD := min (θΓ / 8) (δπ / 4)
  let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
  let N2 := countN2 S.L RW
  let lg := fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) δπ * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
  let CΔ := CΔ' * CT' * γ
  let CH := c1 (1 / 4) (δD / 2 ^ 4) * c1 (1 / 4) (δD / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Cπ * Clf * CXinv
  let CH0 := c1 (1 / 4) (θΓ / 2 ^ 4) * c1 (1 / 4) (θΓ / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Bw' * Clf * Cinv
  -- `cor:landau-block-inverse`
  let θZπ := c1 (1 / 4) (δπ / 2) * c1 (1 / 4) δπ * S.L * N2 ^ 2 * Clf ^ 2 * (Kπ * γ)
  -- `lem:second-operator-walks`
  let θc := c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * Bw' * CΔ
  let θc' := c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * (2 * θc) * Bw'
  let θd' := c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * (2 * θc) * CG
  let δπc := δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18
  let δDc := min (θΓ / 8) (δπc / 4)
  let θZc := c1 (1 / 4) (δπc / 2) * c1 (1 / 4) δπc * S.L * N2 ^ 2 * Clf ^ 2 * θc'
  let CXI := Cinv * (1 + c1 (1 / 4) (δDc / 4))
  let δ3 := δD / 2 ^ 14
  let C4 := fun BR : ℝ => c1 (1 / 4) (δ3 / 2 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * (Bw' + θc') *
    (c1 (1 / 4) (δ3 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * Clf *
      (c1 (1 / 4) (δ3 / 2) * (S.L : ℝ) ^ ((2 : ℤ).natAbs) * N2 * CXI *
        (c1 (1 / 4) δ3 * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * Clf * BR)))
  let Qa := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lg Φ.U)
  let Qsa := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lg Φ.U)
  let Gv := fun Φ : Quad S N => GsD S hG (fun _ => True) lg Φ.U 1 D (PairConcrete.aC_ne S)
  let Zπ := fun Φ : Quad S N => (Qa Φ).comp ((LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ)).comp (Qsa Φ))
  let Zc := fun Φ : Quad S N => (Qa Φ).comp ((LinearMap.toContinuousLinearMap (gcD hG D Φ - Gv Φ)).comp (Qsa Φ))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  -- `𝔔_X` is a family of local domains
  IsLocalDomains G 𝔔 ∧
  -- `cor:landau-block-inverse`(i), (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZπ 2 (δπ / 4) ω b K ∧ ∀ Φ, good Φ → IsWalkExpansion K Φ (Zπ Φ)) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXinv (-2) (δD / 8) ω b K ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ω j).last.1 0 → f c = f' c) → K j Φ f = K j Φ f') ∧
    ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD + Zπ Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD + Zπ Φ) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion K Φ Inv ∧
      cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lg Φ.U ∘ₗ gpiD hG D Φ ∘ₗ QseqStar S (fun _ => True) lg Φ.U) =
        (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S)) ∧
  -- `lem:second-operator-walks`(i)
  (∀ Φ, good Φ → IsUnit (ckern (piF1 hG D)
    (DeltaAD S hG (fun _ => True) lg Φ.U 1 D (PairConcrete.aC_ne S) - delta2D hG D Φ))) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 θc' 1 (δD / 2 ^ 6 / 2 / 2 / 2) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gcD hG D Φ) -
      LinearMap.toContinuousLinearMap (Gv Φ))) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 (Bw' + θc') 1 (δD / 2 ^ 6 / 2 / 2 / 2) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gcD hG D Φ))) ∧
  -- (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZc 2 (δπc / 4) ω b K ∧ ∀ Φ, good Φ → IsWalkExpansion K Φ (Zc Φ)) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXI (-2) (δDc / 8) ω b K ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ω j).last.1 0 → f c = f' c) → K j Φ f = K j Φ f') ∧
    ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD + Zc Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD + Zc Φ) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion K Φ Inv ∧
      cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lg Φ.U ∘ₗ gcD hG D Φ ∘ₗ QseqStar S (fun _ => True) lg Φ.U) =
        (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S)) ∧
  -- (iii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F1),
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 ((Bw' + θc') + C4 (Bw' + θc')) 1
      (δ3 / 2 / 2 / 2 / 2) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (gtD hG D Φ))) ∧
  -- (iv)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E3 →L[ℂ] F1),
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 θd' 1 (δD / 2 ^ 6 / 2 / 2 / 2) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (gcD hG D Φ) -
      LinearMap.toContinuousLinearMap (Gv Φ)).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E3 →L[ℂ] F1),
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θd') 1 (δD / 2 ^ 6 / 2 / 2 / 2) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (gcD hG D Φ)).comp
      (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E3 →L[ℂ] F1),
    (∀ i, (ω i).first.2 = 0 ∧ (ω i).last.2 = 0) ∧
    (∃ K' : I → Quad S N → F1 →L[ℂ] F1, (∀ i Φ,
      K i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ω i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
    LieValued G K ∧ (∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 ((CG + θd') + C4 (CG + θd')) 1 (δ3 / 2 / 2 / 2 / 2) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (gtD hG D Φ)).comp
      (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
  -- `lem:minimiser-walks`(i), (ii), with the ends of the walks (`prop:parameter-field`(i))
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] F1),
    (∀ i, (ω i).first.2 = 0) ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ω j).last.1 0 → f c = f' c) → K j Φ f = K j Φ f') ∧
    LieValued G K ∧ (∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) ∧
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (hpiD hG D Φ))) ∧
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E →L[ℂ] F1),
    (∀ i, (ω i).first.2 = 0) ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ω j).last.1 0 → f c = f' c) → K j Φ f = K j Φ f') ∧
    LieValued G K ∧ (∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) ∧
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH0 (-1) (θΓ / 2 ^ 5) ω b K ∧
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K ι Φ = K ι Φ') ∧
    ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (Gv Φ)).comp ((Qsa Φ).comp Inv))

open Classical in
/-- **`cor:landau-block-inverse` and `lem:second-operator-walks`** on the torus (see the module documentation). -/
def SecondOperatorWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (aw ccube cE δ₀ θΓ γb : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < cE ∧ cE ≤ ccube ∧ ccube ≤ 1 / 256 ∧
    0 < δ₀ ∧ 0 < θΓ ∧ θΓ ≤ 2 * δ₀ ∧ 0 < γb ∧
  ∀ mM : ℕ, ∃ (CQ Cπ Kπ Clf Cinv Bw' CG γ₀ : ℝ), 0 ≤ CQ ∧ 0 ≤ Cπ ∧ 0 ≤ Kπ ∧ 0 ≤ Clf ∧ 0 ≤ Cinv ∧ 0 ≤ Bw' ∧
    0 ≤ CG ∧ 0 < γ₀ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (RX : ℕ), 32 * S.L ≤ RX → RX ≤ RW →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
    SOWConclusion G hG hD RW RX β γ ccube cE aw δ₀ θΓ γb CQ Cπ Kπ Clf Cinv Bw' CG
end WalkFamilies
end CoreLean
