module

public import CoreLean.SecondOperatorWalksIII
public import CoreLean.MW4b2c

@[expose] public section

/-!
# `lem:second-operator-walks` on one sequence

BALABAN_CORE.tex, `lem:second-operator-walks` (l. 10439), (i)–(iv), on one sequence of the torus, from the families of
`G` (`thm:walk-structure`), `Δ^{(2)}` (`lem:minimiser-walks`(iv)), `Qh²`, `Q^*h̄²` (`lem:local-units`(ii)), `Y⁻¹`
(`lem:block-inverse-walks`(iv)) and `𝔰 ↦ Gf_𝔰` (`lem:divergence-walks`), on the local domains `𝔔` (in the application
`𝔔_X`), with `δ_D` large (`LargeFor`) and the two smallness conditions of the lemma:

* (i) `sow_i_gen` with the right factor `G` (`δ = 2^{-6}δ_D`): `Δ_𝖺 - Δ^{(2)}` is invertible, families of `G_c - G` and
  `G_c` with the rate `2^{-9}δ_D`;
* (ii) `block_inverse_general_perS` with `X = Δ_𝖺 - Δ^{(2)}` (`F = G_c`) and `δ₀ = 2^9δ_D`: the products
  `Qh²·(G_c - G)·Q^*h̄²` (rate `2^{-11}δ_D`) and the family of `(QG_cQ^*)^{-1}` (rate `2^{-14}δ_D`);
* (iii) `sow_iii_gen` with the right factor `G_c` (rate `2^{-14}δ_D` for the factors, `2^{-18}δ_D` for `G̃`);
* (iv) `sow_i_gen` and `sow_iii_gen` with the right factor `𝔰 ↦ Gf_𝔰`.
* `sow_perS`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities SequenceIndex
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

/-- The rates `δ_D/2^k` halved. -/
lemma div_two_pow_succ (δ : ℝ) (k : ℕ) : δ / 2 ^ k / 2 = δ / 2 ^ (k + 1) := by
  rw [pow_succ, div_div]

/-- **`lem:second-operator-walks` on one sequence** (see the module documentation). -/
theorem sow_perS {G : GaugeGroup N} (hG : G.LieInput) {RW : ℕ} (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (β : ℝ)
    {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    {good : Quad S N → Prop} (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, good Φ → ∀ (x : Forms) (c : LBond S), Qseq S (fun _ => True) lgM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    (hKG : ∀ Φ, good Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))))
    {δD θΓ γb : ℝ} (hδD : 0 < δD) (hθΓ : 0 < θΓ) (hδDΓ : δD ≤ θΓ / 8) (hLD : LargeFor (S := S) δD)
    {BG CΔ Clf CG Cinv : ℝ} (hCinv : 0 ≤ Cinv)
    {IG IΔ IQ IQs IY IV : Type}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → Forms →L[ℂ] Forms}
    {ωΔ : IΔ → RWalk hD RW} {bΔ : IΔ → ℝ} {KΔ : IΔ → Quad S N → Forms →L[ℂ] Forms}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → Forms →L[ℂ] E}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → E →L[ℂ] Forms}
    {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → E →L[ℂ] E}
    {ωV : IV → RWalk hD RW} {bV : IV → ℝ} {KV : IV → Quad S N → E3 →L[ℂ] Forms}
    (hGf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 BG 1 (δD / 2 ^ 6) ωG bG KG)
    (eG : ∀ Φ, good Φ → IsWalkExpansion KG Φ (cl (GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))))
    (hΔf : IsWalkFamily G (fieldKind1 β) (sourceKind1 (N := N) (S := S)) 𝔔 CΔ (-1) (δD / 2 ^ 6) ωΔ bΔ KΔ)
    (eΔ : ∀ Φ, good Φ → IsWalkExpansion KΔ Φ (cl (delta2D hG DD Φ)))
    (hQf : IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δD / 2 ^ 9 * 2 ^ 18 / 4) ωQ bQ KQ)
    (eQ : ∀ Φ, good Φ → IsWalkExpansion KQ Φ (cl (Qseq S (fun _ => True) lgM Φ.U)))
    (hQsf : IsWalkFamily G (dataKind S) (sourceKind1 (N := N) (S := S)) 𝔔 Clf 0 (δD / 2 ^ 9 * 2 ^ 18 / 4) ωQs bQs KQs)
    (eQs : ∀ Φ, good Φ → IsWalkExpansion KQs Φ (cl (QseqStar S (fun _ => True) lgM Φ.U)))
    (hYf : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (hYr : ∀ κ Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ωY κ).last.1 0 → f c = f' c) → KY κ Φ f = KY κ Φ f')
    (eY : ∀ Φ, good Φ → ∃ YI : E →L[ℂ] E, (yop S hG DD Φ.U + zsum hG γb hD).comp YI = ContinuousLinearMap.id ℂ E ∧
      YI.comp (yop S hG DD Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧ IsWalkExpansion KY Φ YI)
    (hVf : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δD / 2 ^ 6) ωV bV KV)
    (eV : ∀ Φ, good Φ → IsWalkExpansion KV Φ
      (cl (GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S) ∘ₗ fSource Φ.U)))
    (hGr : ∀ ι, (ωG ι).first.2 = 0) (hVr : ∀ ι, (ωV ι).first.2 = 0) (hVl : ∀ ι, (ωV ι).last.2 = 0)
    (hVfac : ∃ V' : IV → Quad S N → Forms →L[ℂ] Forms, (∀ ι Φ, KV ι Φ = (V' ι Φ).comp (cl (fSource Φ.U))) ∧
      (∀ ι Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωV ι).last.1 0 → x ∈ bondsOf Ω μ) → (V' ι Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = V' ι Φ))
    (hGL : LieValued G KG) (hVL : LieValued G KV) (hGV : (∀ ι Φ f μ x, x ∉ enl (ωG ι).first.1 0 → KG ι Φ f μ x = 0))
    (hVV : (∀ ι Φ f μ x, x ∉ enl (ωV ι).first.1 0 → KV ι Φ f μ x = 0))
    (hsmall1 : (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 6 / 2 / 2) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * countN2 S.L RW * BG * CΔ) ≤ 1 / 2)
    (hsmall2 : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 *
        countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2) *
          (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18) * S.L * countN2 S.L RW ^ 2 * Clf ^ 2 *
          ((S.toContSeq).c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * countN2 S.L RW *
            (2 * ((S.toContSeq).c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * countN2 S.L RW * BG *
              CΔ)) * BG))) ≤ 1 / 2) :
    let c1 := fun (α d : ℝ) => (S.toContSeq).c1 α d
    let N2 := countN2 S.L RW
    let θc := c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * BG * CΔ
    let θc' := c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * (2 * θc) * BG
    let θd' := c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * (2 * θc) * CG
    let δπ := δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18
    let δD' := min (θΓ / 8) (δπ / 4)
    let θZ := c1 (1 / 4) (δπ / 2) * c1 (1 / 4) δπ * S.L * N2 ^ 2 * Clf ^ 2 * θc'
    let CXI := Cinv * (1 + c1 (1 / 4) (δD' / 4))
    let δ3 := δD / 2 ^ 14
    let C4 := fun BR : ℝ => c1 (1 / 4) (δ3 / 2 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * (BG + θc') *
      (c1 (1 / 4) (δ3 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * Clf *
        (c1 (1 / 4) (δ3 / 2) * (S.L : ℝ) ^ ((2 : ℤ).natAbs) * N2 * CXI *
          (c1 (1 / 4) δ3 * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * Clf * BR)))
    let Gc := fun Φ : Quad S N => cl (gcD hG DD Φ)
    let Gv := fun Φ : Quad S N => cl (GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))
    let Zop := fun Φ : Quad S N => (cl (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((cl (gcD hG DD Φ - GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (cl (QseqStar S (fun _ => True) lgM Φ.U)))
    -- the families of (i) and (iv) (`sow_i_gen` with the right factors `G` and `V`)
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
    -- the families of (ii) (`block_inverse_general_perS` with the middle factor `A`)
    let ωZ := trip3W ωQ ωA ωQs
    let KZ := lbKZ (ωQ := ωQ) (ωP := ωA) (ωQs := ωQs) KQ KA KQs
    let ωI := Sum.elim ωY (pbJPW ωY ωZ)
    let KI := pbK (ωY := ωY) (ωZ := ωZ) KY KZ
    -- the families of (iii) and of the last one (`sow_iii_gen` with `G_c` from `B`, the right factors `B` and `E`)
    let ωF3 := prodW ωQs (prodW ωI (prodW ωQ ωB))
    let KF3 := prodK (ω := ωQs) (ω' := prodW ωI (prodW ωQ ωB)) KQs
      (prodK (ω := ωI) (ω' := prodW ωQ ωB) KI (prodK (ω := ωQ) (ω' := ωB) KQ KB))
    let ωF := Sum.elim ωB (prodW ωB ωF3)
    let KF := Sum.elim KB (fun (q : ProdIdx ωB ωF3) (Φ : Quad S N) => -(prodK (ω := ωB) (ω' := ωF3) KB KF3 q Φ))
    let ωH3 := prodW ωQs (prodW ωI (prodW ωQ ωE))
    let KH3 := prodK (ω := ωQs) (ω' := prodW ωI (prodW ωQ ωE)) KQs
      (prodK (ω := ωI) (ω' := prodW ωQ ωE) KI (prodK (ω := ωQ) (ω' := ωE) KQ KE))
    let ωH := Sum.elim ωE (prodW ωB ωH3)
    let KH := Sum.elim KE (fun (q : ProdIdx ωB ωH3) (Φ : Quad S N) => -(prodK (ω := ωB) (ω' := ωH3) KB KH3 q Φ))
    -- (i)
    (∀ Φ, good Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S) - delta2D hG DD Φ))) ∧
    (∃ b : ProdIdx ωC ωG → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 θc' 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωA b KA ∧
      ∀ Φ, good Φ → IsWalkExpansion KA Φ (Gc Φ - Gv Φ)) ∧
    (∃ b : IG ⊕ ProdIdx ωC ωG → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 (BG + θc') 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωB b KB ∧
      ∀ Φ, good Φ → IsWalkExpansion KB Φ (Gc Φ)) ∧
    -- (ii)
    (∃ b : Trip3 ωQ ωA ωQs → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 (δπ / 4) ωZ b KZ ∧ ∀ Φ, good Φ → IsWalkExpansion KZ Φ (Zop Φ)) ∧
    (∃ b : IY ⊕ pbJP ωY ωZ → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXI (-2) (δD' / 8) ωI b KI ∧
      (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ωI j).last.1 0 → f c = f' c) → KI j Φ f = KI j Φ f') ∧
      ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
        (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
        Inv.comp (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ) = ContinuousLinearMap.id ℂ E ∧
        IsWalkExpansion KI Φ Inv ∧
        cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) = (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S)) ∧
    -- (iii)
    (∃ b : (IG ⊕ ProdIdx ωC ωG) ⊕ ProdIdx ωB ωF3 → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 ((BG + θc') + C4 (BG + θc')) 1
        (δ3 / 2 / 2 / 2 / 2) ωF b KF ∧
      ∀ Φ, good Φ → IsWalkExpansion KF Φ (cl (gtD hG DD Φ))) ∧
    -- (iv)
    (∃ b : ProdIdx ωC ωV → ℝ,
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 θd' 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωD b KD ∧
      ∀ Φ, good Φ → IsWalkExpansion KD Φ ((Gc Φ - Gv Φ).comp (cl (fSource Φ.U)))) ∧
    (∃ b : IV ⊕ ProdIdx ωC ωV → ℝ,
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θd') 1 (δD / 2 ^ 6 / 2 / 2 / 2) ωE b KE ∧
      ∀ Φ, good Φ → IsWalkExpansion KE Φ ((Gc Φ).comp (cl (fSource Φ.U)))) ∧
    ∃ b : (IV ⊕ ProdIdx ωC ωV) ⊕ ProdIdx ωB ωH3 → ℝ,
      (∀ i, (ωH i).first.2 = 0 ∧ (ωH i).last.2 = 0) ∧
      (∃ K' : (IV ⊕ ProdIdx ωC ωV) ⊕ ProdIdx ωB ωH3 → Quad S N → Forms →L[ℂ] Forms, (∀ i Φ, KH i Φ = (K' i Φ).comp (cl (fSource Φ.U))) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωH i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
      LieValued G KH ∧ (∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0) ∧
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 ((CG + θd') + C4 (CG + θd')) 1 (δ3 / 2 / 2 / 2 / 2) ωH b KH ∧
      ∀ Φ, good Φ → IsWalkExpansion KH Φ ((cl (gtD hG DD Φ)).comp (cl (fSource Φ.U))) := by
  intro c1 N2 θc θc' θd' δπ δD' θZ CXI δ3 C4 Gc Gv Zop ωC KC ωA KA ωB KB ωD KD ωE KE ωZ KZ ωI KI ωF3 KF3 ωF KF ωH3 KH3
    ωH KH
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  have hL0 : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  -- the rates `δ_D/2^k` from `LargeFor`
  have hk : ∀ k : ℕ, k ≤ 20 → (S.toContSeq).r1 (1 / 4) (δD / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (δD / 2 ^ k) ≤ RM ∧ 16 * Real.log S.L ≤ δD / 2 ^ k * RM := hLD
  have e6 : δD / 2 ^ 6 / 2 / 2 = δD / 2 ^ 8 := by ring
  have e9 : δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 = δD / 2 ^ 9 := by field_simp
  have emin : min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) = δD / 2 ^ 11 := by
    rw [e9, min_eq_right]
    · ring
    · have : δD / 2 ^ 9 / 4 ≤ δD := by
        have := hδD.le; rw [div_div]; exact div_le_self this (by norm_num)
      linarith only [this, hδDΓ]
  have hδD'eq : δD' = δD / 2 ^ 11 := emin
  -- (i) and (iv): `sow_i_gen` with the right factors `G` and `𝔰 ↦ Gf_𝔰`
  have hr1 := (hk 6 (by norm_num)).1
  have hlog1 : 4 * Real.log S.L ≤ δD / 2 ^ 6 * RM := by linarith only [(hk 6 (by norm_num)).2.2, hL0]
  have hr2 : (S.toContSeq).r1 (1 / 2) (δD / 2 ^ 6 / 2 / 2) ≤ RM := by rw [e6]; exact (hk 8 (by norm_num)).2.1
  have hr3 : (S.toContSeq).r1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) ≤ RM := by rw [e6]; exact (hk 8 (by norm_num)).1
  have hlog3 : 4 * Real.log S.L ≤ δD / 2 ^ 6 / 2 / 2 * RM := by rw [e6]; linarith only [(hk 8 (by norm_num)).2.2, hL0]
  obtain ⟨hunit, ⟨bA, -, -, -, -, -, hAf, hAx⟩, ⟨bB, hBr, -, -, hBL, hBV, hBf, hBx⟩⟩ := sow_i_gen hD hG h28 hsep β
    (by positivity) hr1 hlog1 hr2 hr3 hlog3 hsmall1 hgood hKG hGf eG hΔf eΔ sourceKind1 sk1
    (fun _ => ContinuousLinearMap.id ℂ Forms) hGf (fun Φ hΦ => (eG Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl))
  obtain ⟨-, ⟨bD, -, -, -, -, -, hDf, hDx⟩, ⟨bE, hEr, hEl, hEfac, hEL, hEV, hEf, hEx⟩⟩ := sow_i_gen hD hG h28 hsep β
    (by positivity) hr1 hlog1 hr2 hr3 hlog3 hsmall1 hgood hKG hGf eG hΔf eΔ (divKind β) dvk
    (fun Φ => cl (fSource Φ.U)) hVf (fun Φ hΦ => (eV Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl))
  have hAx' : ∀ Φ, good Φ → IsWalkExpansion KA Φ (Gc Φ - Gv Φ) := fun Φ hΦ =>
    (hAx Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl)
  have hBx' : ∀ Φ, good Φ → IsWalkExpansion KB Φ (Gc Φ) := fun Φ hΦ =>
    (hBx Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl)
  -- (ii): `block_inverse_general_perS` with `X = Δ_𝖺 - Δ^{(2)}`
  have hδ₀ : 0 < δD / 2 ^ 9 * 2 ^ 18 := by positivity
  have hP := hAf.congr_params rfl rfl (show δD / 2 ^ 6 / 2 / 2 / 2 = δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 by
    rw [e9]; ring)
  have hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 2 ^ k * RM := by
    intro k hk3
    rw [emin, div_div, ← pow_add]
    obtain ⟨a1, a2, a3⟩ := hk (11 + k) (by omega)
    exact ⟨a1, a2, by linarith only [a3, hL0]⟩
  have hr1' : (S.toContSeq).r1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18) ≤ RM := by
    rw [e9]; exact (hk 9 (by norm_num)).1
  have hr2' : (S.toContSeq).r1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2) ≤ RM := by
    rw [e9, div_two_pow_succ]; exact (hk 10 (by norm_num)).1
  have hlog' : 4 * Real.log S.L ≤ δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2 * RM := by
    rw [e9, div_two_pow_succ]; linarith only [(hk 10 (by norm_num)).2.2, hL0]
  obtain ⟨⟨bZ, hZf, hZx⟩, ⟨bI, hIf, hIr, hIx⟩⟩ :=
    block_inverse_general_perS hG (fun Φ => DeltaAD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S) -
      delta2D hG DD Φ) h28 hsep hD β hδ₀ hr1' hr2' hlog' h𝔔 hgood hQlie hCinv hθΓ hQf hP hQsf eQ
      (fun Φ hΦ => (hAx' Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl)) eQs hYf hYU hYr eY hpar hsmall2
  -- (iii) and (iv): `sow_iii_gen` at the rate `δ₃ = 2^{-14}δ_D`
  have hδ3 : 0 < δ3 := by positivity
  have hr30 : (S.toContSeq).r1 (1 / 4) δ3 ≤ RM := (hk 14 (by norm_num)).1
  have hr31 : (S.toContSeq).r1 (1 / 4) (δ3 / 2) ≤ RM := by
    rw [show δ3 / 2 = δD / 2 ^ 15 by simp only [δ3]; ring]; exact (hk 15 (by norm_num)).1
  have hr32 : (S.toContSeq).r1 (1 / 4) (δ3 / 2 / 2) ≤ RM := by
    rw [show δ3 / 2 / 2 = δD / 2 ^ 16 by simp only [δ3]; ring]; exact (hk 16 (by norm_num)).1
  have hr33 : (S.toContSeq).r1 (1 / 4) (δ3 / 2 / 2 / 2) ≤ RM := by
    rw [show δ3 / 2 / 2 / 2 = δD / 2 ^ 17 by simp only [δ3]; ring]; exact (hk 17 (by norm_num)).1
  have hlog3' : 8 * Real.log S.L ≤ δ3 / 2 / 2 / 2 * RM := by
    rw [show δ3 / 2 / 2 / 2 = δD / 2 ^ 17 by simp only [δ3]; ring]
    linarith only [(hk 17 (by norm_num)).2.2, hL0]
  have hle3 : δ3 ≤ δD / 2 ^ 6 / 2 / 2 / 2 := by
    simp only [δ3]
    have : δD / 2 ^ 14 ≤ δD / 2 ^ 9 := div_le_div_of_nonneg_left hδD.le (by positivity) (by norm_num)
    linarith only [this, show δD / 2 ^ 6 / 2 / 2 / 2 = δD / 2 ^ 9 by ring]
  have hleQ : δ3 ≤ δD / 2 ^ 9 * 2 ^ 18 / 4 := by
    simp only [δ3]
    have h1 : δD / 2 ^ 14 ≤ δD := div_le_self hδD.le (by norm_num)
    have h2 : δD ≤ δD / 2 ^ 9 * 2 ^ 18 / 4 := by
      rw [show δD / 2 ^ 9 * 2 ^ 18 / 4 = δD * 2 ^ 7 by ring]
      exact le_mul_of_one_le_right hδD.le (by norm_num)
    linarith only [h1, h2]
  have hBf3 := hBf.mono_rate src1_nonneg hle3
  have hQf3 := hQf.mono_rate fk1.nonneg hleQ
  have hQsf3 := hQsf.mono_rate dk.nonneg hleQ
  have hIf3 := hIf.congr_params rfl rfl (show δD' / 8 = δ3 by rw [hδD'eq]; simp only [δ3]; ring)
  have eI : ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E, IsWalkExpansion KI Φ Inv ∧
      cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
        QseqStar S (fun _ => True) lgM Φ.U) = (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S) := fun Φ hΦ => by
    obtain ⟨Inv, -, -, hx, hc⟩ := hIx Φ hΦ
    exact ⟨Inv, hx, hc⟩
  obtain ⟨bF, -, -, -, -, -, hFf, hFx⟩ := sow_iii_gen hD hG h28 hsep β hδ3 hr30 hr31 hr32 hr33 hlog3' hgood hQlie
    hBf3 hBx' hQf3 eQ hQsf3 eQs hIf3 eI sourceKind1 sk1 (fun _ => ContinuousLinearMap.id ℂ Forms) hBf3
    (fun Φ hΦ => (hBx' Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl))
  have hEf3 := hEf.mono_rate dvk.nonneg hle3
  obtain ⟨bH, hHr, hHl, hHfac, hHL, hHV, hHf, hHx⟩ := sow_iii_gen hD hG h28 hsep β hδ3 hr30 hr31 hr32 hr33 hlog3' hgood hQlie
    hBf3 hBx' hQf3 eQ hQsf3 eQs hIf3 eI (divKind β) dvk (fun Φ => cl (fSource Φ.U)) hEf3 hEx
  refine ⟨hunit, ⟨bA, hAf, hAx'⟩, ⟨bB, hBf, hBx'⟩,
    ⟨bZ, hZf, fun Φ hΦ => hZx Φ hΦ⟩, ⟨bI, hIf, hIr, fun Φ hΦ => hIx Φ hΦ⟩,
    ⟨bF, hFf, fun Φ hΦ => (hFx Φ hΦ).of_eq (ContinuousLinearMap.ext fun _ => rfl)⟩, ⟨bD, hDf, hDx⟩,
    ⟨bE, hEf, hEx⟩,
    ⟨bH, fun i => ⟨hHr (hBr hGr hGr) (hEr hGr hVr) i, hHl (hEl hVl) i⟩, hHfac (hEfac hVfac),
      hHL (hBL hGL hGL) (hEL hGL hVL), hHV (hBV hGV hGV) (hEV hGV hVV), hHf, hHx⟩⟩

end WalkFamilies
end CoreLean
