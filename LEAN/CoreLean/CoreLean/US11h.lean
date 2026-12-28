module

public import CoreLean.MW4b1
public import CoreLean.US7b
public import CoreLean.US11a

@[expose] public section

/-! # `lem:unit-second-entry`, US11h: the families of `(QG₁Q^*)^{-1} - Y^{-1}` and of `𝒯^{(1)}_κ`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The inverse of the block form" and "The transpose of `H₁` on the
second entry": from the families of `Q` (fields to data), of `Q^*` (data to sources), of `G₁ - G` (sources to fields)
and of `𝔰 ↦ G₁f_𝔰` (ending with the radius `0`), and the family of `Y^{-1}` with its supports: `block_famx` gives the
family of `𝒵^{(1)} = Q(G₁ - G)Q^*`, the invertibility of `Y + Σ𝒵` and of `Y + Σ𝒵 + 𝒵^{(1)}`, and the family of the
difference of their inverses; `block_inverse_supp_X` the family of `(QG₁Q^* + Σ𝒵)^{-1}` with its supports; and
`minimiser_walks_iii` the products `𝒯^{(1)}_κ` with `Q` and `𝔰 ↦ G₁f_𝔰`, whose walks end with those of the last
factor (radius `0`) and whose outputs vanish off the first cube. At a quadruple of `P` the products expand
`Inv₁QG₁f_{(K, ψ, p)} = Inv₁QG₁𝐉` (`fSource_second`), `Inv₁ = Ring.inverse(Y + Σ𝒵 + 𝒵^{(1)})` (`block_inv_data`).
* `second_ii_inputs`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "E" => LBond S → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **The inputs of `second_ii_from`** from the families of its factors. -/
theorem second_ii_inputs (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (β : ℝ)
    {δ₀ θΓ Cinv γb Clf θF Cπ : ℝ} (hδ₀ : 0 < δ₀) (hθΓ : 0 < θΓ) (hCinv : 0 ≤ Cinv)
    (hLD : LargeFor (S := S) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))) (hL0 : LargeFor (S := S) δ₀)
    (hr : ∀ k : ℕ, k ≤ 1 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 ^ k * RM)
    (hpar : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.L : ℝ) ^ (1 : ℤ).natAbs * countN2 S.L RW * Clf *
          ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θF * Clf))) ≤
        1 / 2)
    {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, P Φ → ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    {IQf : Type} {ωQf : IQf → RWalk hD RW} {KQf : IQf → Quad S N → _}
    (hQf : FamE hD RW G 𝔔 (fieldKind1 β) (dataKind S) Clf 1 (δ₀ / 4) P ωQf KQf
      (fun Φ => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)).comp (sigF1 N hD)))
    {IFf : Type} {ωFf : IFf → RWalk hD RW} {KFf : IFf → Quad S N → _}
    (hFf : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) θF 1 (δ₀ / 2 ^ 18) P ωFf KFf
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG DD Φ - GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))))
    {IQsf : Type} {ωQsf : IQsf → RWalk hD RW} {KQsf : IQsf → Quad S N → _}
    (hQsf : FamE hD RW G 𝔔 (dataKind S) sourceKind1 Clf 0 (δ₀ / 4) P ωQsf KQsf
      (fun Φ => (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM Φ.U)).comp (sigDat N hD)))
    {IW : Type} {ωW : IW → RWalk hD RW} {KW : IW → Quad S N → _}
    (hW : FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) Cπ 1 (δ₀ / 2 ^ 18) P ωW KW
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG DD Φ ∘ₗ fSource Φ.U)))
    (hWl : ∀ i, (ωW i).last.2 = 0)
    {IY : Type} {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → E →L[ℂ] E}
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (eY : ∀ Φ, P Φ → ∃ YI : E →L[ℂ] E, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD) YI ∧ IsWalkExpansion KY Φ YI)
    {RX : ℕ} (hYs : ∀ κ Φ f (c : LBond S), cm c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    (hYr : ∀ κ, (ωY κ).first.2 = 0 ∨ (ωY κ).first.2 = RX) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let X₁ := fun Φ : Quad S N => DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - deltaPiD hG DD Φ -
      pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ
    let Zop := fun Φ : Quad S N => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (cinv (piF1 hG DD) (X₁ Φ) - GsD S hG (fun _ => True) logM Φ.U 1 DD
        (aC_ne S))).comp (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM Φ.U)))
    let Inv₁ := fun Φ : Quad S N => invOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ)
    let Inv₀ := fun Φ : Quad S N => invOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD)
    let θZ := (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.L : ℝ) ^ (1 : ℤ).natAbs * countN2 S.L RW * Clf *
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θF * Clf)
    let θZY := (S.toContSeq).c1 (1 / 4) δD * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ
    let CXinv := Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))
    let CT' := (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ 3 *
      countN2 S.L RW ^ 2 * CXinv * Clf * Cπ
    -- the families: `𝒵 = Q(G₁ - G)Q^*`, `(Y + 𝒵 + 𝒵₁)^{-1}`, and `𝒯^{(1)} = Inv₁·Q·G₁f`
    let ωZ := prodW ωQf (prodW ωFf ωQsf)
    let KZ := prodK (ω := ωQf) (ω' := prodW ωFf ωQsf) KQf (prodK (ω := ωFf) (ω' := ωQsf) KFf KQsf)
    let ω₁ := Sum.elim ωY (pbJPW ωY ωZ)
    let K₁ := pbK (ωY := ωY) (ωZ := ωZ) KY KZ
    (∀ Φ, P Φ →
      IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG DD Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) + zsum hG γb hD) (Inv₁ Φ) ∧
      IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD) (Inv₀ Φ) ∧
      cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG DD Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) = ((Inv₁ Φ : E →L[ℂ] E) : E →ₗ[ℂ] E) * BlockFormDirichlet.piRet hG S ΩD) ∧
    (∃ bD : pbJP ωY ωZ → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        ((S.toContSeq).c1 (1 / 4) (δD / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * Cinv * (2 * θZY))
        (-2) (δD / 8) (pbJPW ωY ωZ) bD (fun w Φ => K₁ (Sum.inr w) Φ) ∧
      ∀ Φ, P Φ → IsWalkExpansion (fun w Φ => K₁ (Sum.inr w) Φ) Φ (Inv₁ Φ - Inv₀ Φ)) ∧
    ∃ bT : Trip3 ω₁ ωQf ωW → ℝ,
      IsWalkFamily G (divKind β) (dataKind S) 𝔔 CT' 0 (δD / 2 ^ 4) (trip3W ω₁ ωQf ωW) bT
        (fun t Φ => (K₁ t.1.1 Φ).comp ((KQf t.1.2.1 Φ).comp (KW t.1.2.2 Φ))) ∧
      (∀ t, (trip3W ω₁ ωQf ωW t).last.2 = 0) ∧
      (∀ t Φ s (c : LBond S), cm c ∉ enl (trip3W ω₁ ωQf ωW t).first.1 0 →
        (K₁ t.1.1 Φ).comp ((KQf t.1.2.1 Φ).comp (KW t.1.2.2 Φ)) s c = 0) ∧
      ∀ Φ, P Φ → HasSum (fun t : Trip3 ω₁ ωQf ωW => (K₁ t.1.1 Φ).comp ((KQf t.1.2.1 Φ).comp (KW t.1.2.2 Φ)) (Φ.K, Φ.ψ, Φ.p))
        (Inv₁ Φ (Qseq S (fun _ => True) logM Φ.U (g1D hG DD Φ Φ.J))) := by
  intro δD X₁ Zop Inv₁ Inv₀ θZ θZY CXinv CT' ωZ KZ ω₁ K₁
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dk := dataKind_isBlockNorm (N := N) S (L_le_RM hR)
  have hδ : 0 < δ₀ / 2 ^ 18 := by positivity
  obtain ⟨hZ, hU, -, hDf⟩ := block_famx hG h28 hsep β hδ hθΓ hCinv hr h𝔔 hP hQlie X₁
    (hQf.mono_rate fk1.nonneg (div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))) hFf
    (hQsf.mono_rate dk.nonneg (div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))) hY hYU eY
    hpar hsmall
  obtain ⟨bZ, hZfam, eZ⟩ := hZ
  have hδZ : 0 < δ₀ / 2 ^ 18 / 4 := by positivity
  obtain ⟨b₁, hK₁, hs₁, -, e₁⟩ := block_inverse_supp_X hG h28 hsep hD h𝔔 hP hQlie X₁ hCinv hθΓ hδZ
    hZfam eZ hY hYU eY hpar hsmall hYs hYr
  obtain ⟨bQ, hQfam, eQ⟩ := hQf
  obtain ⟨bW, hWfam, eW⟩ := hW
  obtain ⟨⟨bT, hfT⟩, hvanT, eT⟩ := minimiser_walks_iii h28 hsep β hδ₀ hθΓ hLD hL0 hK₁ hQfam hWfam hs₁
  set ωT := trip3W ω₁ ωQf ωW with hωTdef
  have hcT : ∀ t, (ωT t).cubes = (ω₁ t.1.1).cubes ++ (ωQf t.1.2.1).cubes ++ (ωW t.1.2.2).cubes :=
    fun t => (List.append_assoc _ _ _).symm
  -- the inverses at the quadruples of `P`
  have hdata : ∀ Φ, P Φ → _ := fun Φ hΦ =>
    block_inv_data hG γb hD Φ.U (cinv (piF1 hG DD) (X₁ Φ)) (hU Φ hΦ).1 (hU Φ hΦ).2.1
  refine ⟨fun Φ hΦ => ⟨?_, (hdata Φ hΦ).2.1, (hU Φ hΦ).2.2⟩, ?_, ?_⟩
  · have h := (hdata Φ hΦ).1
    rw [(hdata Φ hΦ).2.2.1] at h
    exact h
  · exact hDf
  · refine ⟨bT, hfT, fun t => ?_, hvanT, fun Φ hΦ => ?_⟩
    · rw [CoreLean.WalkFamilies.rw_last_app (a := ωW t.1.2.2) (l := (ω₁ t.1.1).cubes ++ (ωQf t.1.2.1).cubes) (hcT t)]
      exact hWl _
    · obtain ⟨Inv, hI, hIe, -⟩ := e₁ Φ hΦ
      have hInv : Inv = Inv₁ Φ := ((hdata Φ hΦ).2.2.2 Inv hI).trans (hdata Φ hΦ).2.2.1
      have h := ((eT Φ Inv _ (LinearMap.toContinuousLinearMap (g1D hG DD Φ ∘ₗ fSource Φ.U)) (hP Φ hΦ) hIe (eQ Φ hΦ)
        (eW Φ hΦ)).of_eq (congrArg (fun Y => Inv.comp Y)
          (qsig_comp hG hD (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)) _
            fun a => (cinv_piF1_supp hG _).1 (fSource Φ.U a)))) (Φ.K, Φ.ψ, Φ.p)
      rw [← hInv]
      convert h using 1
      show Inv (Qseq S (fun _ => True) logM Φ.U (g1D hG DD Φ Φ.J)) =
        Inv (Qseq S (fun _ => True) logM Φ.U (g1D hG DD Φ (fSource Φ.U (Φ.K, Φ.ψ, Φ.p))))
      rw [fSource_second]

end WalkFamilies
end CoreLean

end
