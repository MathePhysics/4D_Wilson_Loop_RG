module

public import CoreLean.SOWFamilies

@[expose] public section

/-!
# `cor:landau-block-inverse` and `lem:second-operator-walks` on the torus: the statement

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363) and `lem:second-operator-walks` (l. 10439), the top-level
statement in the setting of `MinimiserWalksStatementX`, with the constants of the core: after the block size `M_w`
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
    (β γ ccube cE aw δ₀ θΓ γb CQ Cπ Kπ Clf Cinv Bw' CG : ℝ)
    {IG IΔ IY IV IP IPd : Type} (ωG : IG → RWalk hD RW) (KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωΔ : IΔ → RWalk hD RW) (KΔ : IΔ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (KQ : DCube hD → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat)) (KQs : DCube hD → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωY : IY → RWalk hD RW) (KY : IY → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (ωV : IV → RWalk hD RW) (KV : IV → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωP : IP → RWalk hD RW) (KP : IP → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωPd : IPd → RWalk hD RW) (KPd : IPd → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)) : Prop :=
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
  -- the families of `cor:landau-block-inverse` (`𝒵_π = Q(G_π - G)Q^*` and `(Y + 𝒵 + 𝒵_π)^{-1}`)
  let ωZπ := trip3W (walkZ hD RW) ωPd (walkZ hD RW)
  let KZπ := lbKZ (ωQ := (walkZ hD RW)) (ωP := ωPd) (ωQs := (walkZ hD RW)) KQ KPd KQs
  let ωIπ := Sum.elim ωY (pbJPW ωY ωZπ)
  let KIπ := pbK (ωY := ωY) (ωZ := ωZπ) KY KZπ
  -- the families of `lem:second-operator-walks` (i), (iv): `sow_i_gen` with the right factors `G` and `V`
  let ωC := serW (prodW ωG ωΔ)
  let KC := serK (ω := prodW ωG ωΔ) (prodK (ω := ωG) (ω' := ωΔ) KG KΔ)
  let ωA := prodW ωC ωG
  let KA := prodK (ω := ωC) (ω' := ωG) KC KG
  let ωB := Sum.elim ωG ωA
  let KB := Sum.elim KG KA
  let ωD := prodW ωC ωV
  let KD := prodK (ω := ωC) (ω' := ωV) KC KV
  let ωE := Sum.elim ωV ωD
  let KE := Sum.elim KV KD
  -- (ii): `𝒵_c = Q(G_c - G)Q^*` and `(Y + 𝒵 + 𝒵_c)^{-1}`
  let ωZ := trip3W (walkZ hD RW) ωA (walkZ hD RW)
  let KZ := lbKZ (ωQ := (walkZ hD RW)) (ωP := ωA) (ωQs := (walkZ hD RW)) KQ KA KQs
  let ωI := Sum.elim ωY (pbJPW ωY ωZ)
  let KI := pbK (ωY := ωY) (ωZ := ωZ) KY KZ
  -- (iii) and the last family of (iv): `sow_iii_gen` with `G_c` from `B` and the right factors `B`, `E`
  let ωF3 := prodW (walkZ hD RW) (prodW ωI (prodW (walkZ hD RW) ωB))
  let KF3 := prodK (ω := (walkZ hD RW)) (ω' := prodW ωI (prodW (walkZ hD RW) ωB)) KQs
    (prodK (ω := ωI) (ω' := prodW (walkZ hD RW) ωB) KI (prodK (ω := (walkZ hD RW)) (ω' := ωB) KQ KB))
  let ωF := Sum.elim ωB (prodW ωB ωF3)
  let KF := Sum.elim KB (fun (q : ProdIdx ωB ωF3) (Φ : Quad S N) => -(prodK (ω := ωB) (ω' := ωF3) KB KF3 q Φ))
  let ωT3 := prodW (walkZ hD RW) (prodW ωI (prodW (walkZ hD RW) ωE))
  let KT3 := prodK (ω := (walkZ hD RW)) (ω' := prodW ωI (prodW (walkZ hD RW) ωE)) KQs
    (prodK (ω := ωI) (ω' := prodW (walkZ hD RW) ωE) KI (prodK (ω := (walkZ hD RW)) (ω' := ωE) KQ KE))
  let ωT := Sum.elim ωE (prodW ωB ωT3)
  let KT := Sum.elim KE (fun (q : ProdIdx ωB ωT3) (Φ : Quad S N) => -(prodK (ω := ωB) (ω' := ωT3) KB KT3 q Φ))
  -- `lem:minimiser-walks`(i), (ii): `H = G_πQ^*h̄²(Y + 𝒵 + 𝒵_π)^{-1}`, `H₀ = GQ^*h̄²Y^{-1}`
  let KH := fun (t : Trip3 ωP (walkZ hD RW) ωIπ) (Φ : Quad S N) => (KP t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KIπ t.1.2.2 Φ))
  let KH0 := fun (t : Trip3 ωG (walkZ hD RW) ωY) (Φ : Quad S N) => (KG t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KY t.1.2.2 Φ))
  -- `𝔔_X` is a family of local domains
  IsLocalDomains G 𝔔 ∧
  -- `cor:landau-block-inverse`(i), (ii)
  (∃ b : Trip3 (walkZ hD RW) ωPd (walkZ hD RW) → ℝ,
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZπ 2 (δπ / 4) ωZπ b KZπ ∧ ∀ Φ, good Φ → IsWalkExpansion KZπ Φ (Zπ Φ)) ∧
  (∃ b : IY ⊕ pbJP ωY ωZπ → ℝ,
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXinv (-2) (δD / 8) ωIπ b KIπ ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ωIπ j).last.1 0 → f c = f' c) → KIπ j Φ f = KIπ j Φ f') ∧
    ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD + Zπ Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD + Zπ Φ) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion KIπ Φ Inv ∧
      cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lg Φ.U ∘ₗ gpiD hG D Φ ∘ₗ QseqStar S (fun _ => True) lg Φ.U) =
        (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S)) ∧
  -- `lem:second-operator-walks`(i)
  (∀ Φ, good Φ → IsUnit (ckern (piF1 hG D)
    (DeltaAD S hG (fun _ => True) lg Φ.U 1 D (PairConcrete.aC_ne S) - delta2D hG D Φ))) ∧
  (∃ b : ProdIdx ωC ωG → ℝ,
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 θc' 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωA b KA ∧
    ∀ Φ, good Φ → IsWalkExpansion KA Φ (LinearMap.toContinuousLinearMap (gcD hG D Φ) -
      LinearMap.toContinuousLinearMap (Gv Φ))) ∧
  (∃ b : IG ⊕ ProdIdx ωC ωG → ℝ,
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 (Bw' + θc') 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωB b KB ∧
    ∀ Φ, good Φ → IsWalkExpansion KB Φ (LinearMap.toContinuousLinearMap (gcD hG D Φ))) ∧
  -- (ii)
  (∃ b : Trip3 (walkZ hD RW) ωA (walkZ hD RW) → ℝ,
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZc 2 (δπc / 4) ωZ b KZ ∧ ∀ Φ, good Φ → IsWalkExpansion KZ Φ (Zc Φ)) ∧
  (∃ b : IY ⊕ pbJP ωY ωZ → ℝ,
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXI (-2) (δDc / 8) ωI b KI ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ωI j).last.1 0 → f c = f' c) → KI j Φ f = KI j Φ f') ∧
    ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD + Zc Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD + Zc Φ) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion KI Φ Inv ∧
      cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lg Φ.U ∘ₗ gcD hG D Φ ∘ₗ QseqStar S (fun _ => True) lg Φ.U) =
        (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S)) ∧
  -- (iii)
  (∃ b : (IG ⊕ ProdIdx ωC ωG) ⊕ ProdIdx ωB ωF3 → ℝ,
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 ((Bw' + θc') + C4 (Bw' + θc')) 1
      (δ3 / 2 / 2 / 2 / 2) ωF b KF ∧
    ∀ Φ, good Φ → IsWalkExpansion KF Φ (LinearMap.toContinuousLinearMap (gtD hG D Φ))) ∧
  -- (iv)
  (∃ b : ProdIdx ωC ωV → ℝ,
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 θd' 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωD b KD ∧
    ∀ Φ, good Φ → IsWalkExpansion KD Φ ((LinearMap.toContinuousLinearMap (gcD hG D Φ) -
      LinearMap.toContinuousLinearMap (Gv Φ)).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
  (∃ b : IV ⊕ ProdIdx ωC ωV → ℝ,
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θd') 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωE b KE ∧
    ∀ Φ, good Φ → IsWalkExpansion KE Φ ((LinearMap.toContinuousLinearMap (gcD hG D Φ)).comp
      (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
  (∃ b : (IV ⊕ ProdIdx ωC ωV) ⊕ ProdIdx ωB ωT3 → ℝ,
    (∀ i, (ωT i).first.2 = 0 ∧ (ωT i).last.2 = 0) ∧
    (∃ K' : (IV ⊕ ProdIdx ωC ωV) ⊕ ProdIdx ωB ωT3 → Quad S N → F1 →L[ℂ] F1, (∀ i Φ,
      KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
    LieValued G KT ∧ (∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0) ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 ((CG + θd') + C4 (CG + θd')) 1 (δ3 / 2 / 2 / 2 / 2) ωT b KT ∧
    ∀ Φ, good Φ → IsWalkExpansion KT Φ ((LinearMap.toContinuousLinearMap (gtD hG D Φ)).comp
      (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
  -- `lem:minimiser-walks`(i), (ii), with the ends of the walks (`prop:parameter-field`(i))
  (∃ b : Trip3 ωP (walkZ hD RW) ωIπ → ℝ,
    (∀ i, ((trip3W ωP (walkZ hD RW) ωIπ) i).first.2 = 0) ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl ((trip3W ωP (walkZ hD RW) ωIπ) j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f') ∧
    LieValued G KH ∧ (∀ i Φ f μ x, x ∉ enl ((trip3W ωP (walkZ hD RW) ωIπ) i).first.1 0 → KH i Φ f μ x = 0) ∧
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) (trip3W ωP (walkZ hD RW) ωIπ) b KH ∧
    ∀ Φ, good Φ → IsWalkExpansion KH Φ (LinearMap.toContinuousLinearMap (hpiD hG D Φ))) ∧
  ∃ b : Trip3 ωG (walkZ hD RW) ωY → ℝ,
    (∀ i, ((trip3W ωG (walkZ hD RW) ωY) i).first.2 = 0) ∧
    (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl ((trip3W ωG (walkZ hD RW) ωY) j).last.1 0 → f c = f' c) → KH0 j Φ f = KH0 j Φ f') ∧
    LieValued G KH0 ∧ (∀ i Φ f μ x, x ∉ enl ((trip3W ωG (walkZ hD RW) ωY) i).first.1 0 → KH0 i Φ f μ x = 0) ∧
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH0 (-1) (θΓ / 2 ^ 5) (trip3W ωG (walkZ hD RW) ωY) b KH0 ∧
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KH0 ι Φ = KH0 ι Φ') ∧
    ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion KH0 Φ ((LinearMap.toContinuousLinearMap (Gv Φ)).comp ((Qsa Φ).comp Inv))

open Classical in
/-- **`lem:second-operator-walks` after the constants before `m_M`**: the constants after `m_M` and the families on
every walk sequence with `m_M` levels. -/
def SOWmBody (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (RW : ℕ) (hRW : 2 ≤ RW) (m₀ e₀ mw : ℕ)
    (aw ccube cE δ₀ θΓ γb : ℝ) (mM : ℕ) : Prop :=
  ∃ (CQ Cπ Kπ Clf Cinv Bw' CG γ₀ : ℝ), 0 ≤ CQ ∧ 0 ≤ Cπ ∧ 0 ≤ Kπ ∧ 0 ≤ Clf ∧ 0 ≤ Cinv ∧ 0 ≤ Bw' ∧
    0 ≤ CG ∧ 0 < γ₀ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (RX : ℕ), 32 * S.L ≤ RX → ∀ (hRXW : RX ≤ RW),
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
    -- the families of `G` (lifted, reset), `Y⁻¹`, `(QG_πQ^* + 𝒵)^{-1}`, `𝒯` and `Δ^{(2)}` on the families of the
    -- inputs (`gwsW`, `gwsK`, `tKQ`, `tKQs`, `tωPd`, `tKPd`, `tωW`, `tKW`), by their names in `SOWFamilies`
    SOWConclusion G hG hD RW RX β γ ccube cE aw δ₀ θΓ γb CQ Cπ Kπ Clf Cinv Bw' CG (tωG hD hRW) (tKG hme heM hD G hG)
      (tωΔ hD hRW hRXW) (tKΔ hme heM hD G hG hRW hRXW γb) (tKQ hD) (tKQs hD) (tωY hD hRW hRXW)
      (tKY hme heM hD G hG hRW hRXW γb) (dwTW hD RW hRW) (dwTK hme heM hD G hG RW hRW) (tωP hD RW hRW)
      (tKP hme heM hD G hG RW hRW) (tωPd hD RW hRW) (tKPd hme heM hD G hG RW hRW)

open Classical in
/-- **`cor:landau-block-inverse` and `lem:second-operator-walks`** on the torus (see the module documentation). -/
def SecondOperatorWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw ccube cE δ₀ θΓ γb : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < cE ∧ cE ≤ ccube ∧ ccube ≤ 1 / 256 ∧
    0 < δ₀ ∧ 0 < θΓ ∧ θΓ ≤ 2 * δ₀ ∧ 0 < γb ∧
  ∀ mM : ℕ, SOWmBody G hG R₀ β RW hRW m₀ e₀ mw aw ccube cE δ₀ θΓ γb mM
end WalkFamilies
end CoreLean
