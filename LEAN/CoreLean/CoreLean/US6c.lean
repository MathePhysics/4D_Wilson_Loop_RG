module

public import CoreLean.AveragingCut
public import CoreLean.LB1
public import CoreLean.FamE
public import CoreLean.PB2

@[expose] public section

/-! # `lem:unit-second-entry`, US6c: the inverse of the block form `QFQ^*`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The inverse of the block form": the products, for the linked
indices, of the terms `Qh²_□`, of the terms of a family of `F - G` (`p = 1`), and of the terms `Q^*h̄²_□` form a family
`(𝒵_ι)` with the exponent `2`, an expansion of `Q(F - G)Q^*`; with `Y + Σ𝒵 + Q(F - G)Q^* = QFQ^* + Σ𝒵`
(`qfq_split`) `lem:perturbed-block-inverse` gives the family of `(QFQ^* + Σ𝒵)^{-1}` (the union with the family of
`(Y + Σ𝒵)^{-1}`, constant `C_inv(1 + c₁)`) and the family of the products alone, an expansion of
`(QFQ^* + Σ𝒵)^{-1} - (Y + Σ𝒵)^{-1}` with a constant proportional to the constant of the family of `F - G`
(`pbi_split`). For `F = cinv π X` the compressed inverse of the block form is `(QFQ^* + Σ𝒵)^{-1}π`
(`cinv_eq_shifted`). Here for families with their expansions (`FamX`), the inverses being `Ring.inverse` of the shifted
operators, which are units at the quadruples considered.
* `qfq_split`, `inv_of_two_sided`, `block_famx`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "E" => LBond S → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`Y + Σ𝒵 + Q(F - G)Q^* = QFQ^* + Σ𝒵`.** -/
lemma qfq_split (m : ℝ) (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ F1) :
    yop S hG DD U + zsum hG m hD +
        (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U)).comp
          ((LinearMap.toContinuousLinearMap (F - GsD S hG (fun _ => True) logM U 1 DD (aC_ne S))).comp
            (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM U))) =
      LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ F ∘ₗ QseqStar S (fun _ => True) logM U) +
        zsum hG m hD := by
  have key : ∀ a b c : E, a + c + (b - a) = b + c := fun a b c => by abel
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, yop_apply]
  have e2 : ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U)).comp
      ((LinearMap.toContinuousLinearMap (F - GsD S hG (fun _ => True) logM U 1 DD (aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM U)))) x =
      Qseq S (fun _ => True) logM U (F (QseqStar S (fun _ => True) logM U x)) -
        Qseq S (fun _ => True) logM U (GsD S hG (fun _ => True) logM U 1 DD (aC_ne S)
          (QseqStar S (fun _ => True) logM U x)) := by
    show Qseq S (fun _ => True) logM U ((F - GsD S hG (fun _ => True) logM U 1 DD (aC_ne S))
      (QseqStar S (fun _ => True) logM U x)) = _
    rw [LinearMap.sub_apply, map_sub]
  rw [e2]
  exact key _ _ _

omit [NeZero N] in
/-- **A two-sided inverse is `Ring.inverse`.** -/
lemma inv_of_two_sided {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A I : V →L[ℂ] V}
    (h1 : A.comp I = ContinuousLinearMap.id ℂ V) (h2 : I.comp A = ContinuousLinearMap.id ℂ V) :
    IsUnit A ∧ Ring.inverse A = I := by
  let u : (V →L[ℂ] V)ˣ := ⟨A, I, h1, h2⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩


section Fam

variable {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

/-- **The inverse of the block form `QFQ^*`, `F = cinv π X`**, for families with their expansions on the quadruples
of `P` (see the module documentation). -/
theorem block_famx (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β' : ℝ) {δ θΓ Cinv γb : ℝ}
    (hδ : 0 < δ) (hθΓ : 0 < θΓ) (hCinv : 0 ≤ Cinv)
    (hr : ∀ k : ℕ, k ≤ 1 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, P Φ → ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    (X : Quad S N → Module.End ℂ F1) {Clf θF : ℝ}
    {IQf : Type} {ωQf : IQf → RWalk hD RW} {KQf : IQf → Quad S N → _}
    (hQf : FamE hD RW G 𝔔 (fieldKind1 β') (dataKind S) Clf 1 δ P ωQf KQf
      (fun Φ => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)).comp (sigF1 N hD)))
    {IFf : Type} {ωFf : IFf → RWalk hD RW} {KFf : IFf → Quad S N → _}
    (hFf : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β') θF 1 δ P ωFf KFf
      (fun Φ => LinearMap.toContinuousLinearMap
        (cinv (piF1 hG DD) (X Φ) - GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))))
    {IQsf : Type} {ωQsf : IQsf → RWalk hD RW} {KQsf : IQsf → Quad S N → _}
    (hQsf : FamE hD RW G 𝔔 (dataKind S) sourceKind1 Clf 0 δ P ωQsf KQsf
      (fun Φ => (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM Φ.U)).comp (sigDat N hD)))
    {IY : Type} {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → E →L[ℂ] E}
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (eY : ∀ Φ, P Φ → ∃ YI : E →L[ℂ] E, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD) YI ∧ IsWalkExpansion KY Φ YI) :
    let θZ := (S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (1 : ℤ).natAbs * countN2 S.L RW * Clf *
      ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θF * Clf)
    let δD := min (θΓ / 8) (δ / 4)
    let θZY := (S.toContSeq).c1 (1 / 4) δD * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ
    let Zop := fun Φ : Quad S N => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap
        (cinv (piF1 hG DD) (X Φ) - GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM Φ.U)))
    let B0 := fun Φ : Quad S N => yop S hG DD Φ.U + zsum hG γb hD
    -- the families: `𝒵 = Q·F·Q^*`, `(B₀ + 𝒵)^{-1}`, and `(B₀ + 𝒵)^{-1} - B₀^{-1}`
    let ωZ := prodW ωQf (prodW ωFf ωQsf)
    let KZ := prodK (ω := ωQf) (ω' := prodW ωFf ωQsf) KQf (prodK (ω := ωFf) (ω' := ωQsf) KFf KQsf)
    (∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δD / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δD / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δD / 2 ^ k * RM) →
    (S.toContSeq).c1 (1 / 2) (δD / 4) * countN2 S.L RW * θZY ≤ 1 / 2 →
    FamE hD RW G 𝔔 (dataKind S) (dataKind S) θZ 2 (δ / 4) P ωZ KZ Zop ∧
    (∀ Φ, P Φ → (∃ I, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ) I) ∧
      (∃ I, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ + Zop Φ) I) ∧
      cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM Φ.U ∘ₗ cinv (piF1 hG DD) (X Φ) ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) =
        ((invOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ + Zop Φ) : E →L[ℂ] E) : E →ₗ[ℂ] E) * BlockFormDirichlet.piRet hG S ΩD) ∧
    FamE hD RW G 𝔔 (dataKind S) (dataKind S) (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8) P
      (Sum.elim ωY (pbJPW ωY ωZ)) (pbK (ωY := ωY) (ωZ := ωZ) KY KZ)
      (fun Φ => invOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ + Zop Φ)) ∧
    FamE hD RW G 𝔔 (dataKind S) (dataKind S)
      ((S.toContSeq).c1 (1 / 4) (δD / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * Cinv * (2 * θZY))
      (-2) (δD / 8) P (pbJPW ωY ωZ) (fun w Φ => pbK (ωY := ωY) (ωZ := ωZ) KY KZ (Sum.inr w) Φ) (fun Φ => invOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ + Zop Φ) - invOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ)) := by
  intro θZ δD θZY Zop B0 ωZ KZ hpar hsmall
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β'
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have r0 := hr 0 (by norm_num)
  have r1 := hr 1 (by norm_num)
  simp only [pow_zero, div_one, pow_one] at r0 r1
  have hz0 : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ * RM := by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hp1 : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ / 2 * RM := by
    simp only [Int.cast_one, abs_one, mul_one]
    linarith [r1.2]
  have fFQ := hFf.prod hsep hQsf dk sk1 fk1 hδ r0.1 hz0 hP
  have hδ2 : 0 < δ / 2 := by positivity
  have fZ := ((hQf.mono_rate fk1.nonneg (half_le_self hδ.le)).prod hsep fFQ dk fk1 dk hδ2 r1.1 hp1 hP).congr rfl (show (1 : ℤ) + (1 + 0) = 2 by norm_num)
    (show δ / 2 / 2 = δ / 4 by ring) (A' := Zop) fun Φ _ =>
      qgq_sig hG hD _ (cinv (piF1 hG DD) (X Φ) - GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))
        (cinv_sub_piF1_supp hG _ _) Φ.U
  refine ⟨fZ, ?_⟩
  obtain ⟨bZ, hZ, eZ⟩ := fZ
  obtain ⟨⟨b', hfam⟩, hx⟩ := perturbed_block_inverse_T (hD := hD) (RW := RW) (G := G) h28 hsep 𝔔 𝔔Y h𝔔
    Cinv θΓ θZ (δ / 4) hCinv hθΓ (by positivity) hpar hsmall ωY bY KY ωZ bZ KZ hY hYU hZ
  set ω' := Sum.elim ωY (pbJPW ωY ωZ) with hω'def
  have hc' : ∀ i, (ω' i).cubes = Sum.elim (fun κ => (ωY κ).cubes)
      (fun w => (ωY w.1.1).cubes ++ (w.1.2.map fun t => (ωZ t.1.1).cubes ++ (ωY t.1.2).cubes).flatten) i := by
    rintro (κ | w) <;> rfl
  obtain ⟨bP, hfP, hxP⟩ := pbi_split (G := G) h28 hsep 𝔔 𝔔Y h𝔔 Cinv θΓ θZ (δ / 4) hCinv hθΓ
    (by positivity) hpar hsmall ωY bY KY ωZ bZ KZ hY hYU hZ
  have key : ∀ Φ, P Φ → ∃ YI Inv : E →L[ℂ] E, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ) YI ∧ IsWalkExpansion KY Φ YI ∧
      IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (B0 Φ + Zop Φ) Inv := fun Φ hΦ => by
    obtain ⟨YI, hYI, hYx⟩ := eY Φ hΦ
    obtain ⟨Inv, i1, -⟩ := hx (BlockFormDirichlet.retainedLayerBonds S ΩD) Φ (B0 Φ) YI (Zop Φ) (hP Φ hΦ) hYI hYx (eZ Φ hΦ)
    exact ⟨YI, Inv, hYI, hYx, i1⟩
  refine ⟨fun Φ hΦ => ?_, ⟨b', hfam, fun Φ hΦ => ?_⟩, ⟨bP, hfP, fun Φ hΦ => ?_⟩⟩
  · obtain ⟨YI, Inv, hYI, -, i1⟩ := key Φ hΦ
    refine ⟨⟨YI, hYI⟩, ⟨Inv, i1⟩, ?_⟩
    have hs := qfq_split hG γb hD Φ.U (cinv (piF1 hG DD) (X Φ))
    have i1' := i1
    simp only [B0, Zop] at i1'
    rw [hs] at i1'
    rw [i1.invOn_eq]
    exact cinv_eq_shifted hG γb hD Φ.U DD (X Φ) (hQlie Φ hΦ) Inv i1'
  · obtain ⟨YI, hYI, hYx⟩ := eY Φ hΦ
    obtain ⟨Inv, i1, iX⟩ := hx (BlockFormDirichlet.retainedLayerBonds S ΩD) Φ (B0 Φ) YI (Zop Φ) (hP Φ hΦ) hYI hYx (eZ Φ hΦ)
    beta_reduce
    rw [i1.invOn_eq]
    exact iX
  · obtain ⟨YI, hYI, hYx⟩ := eY Φ hΦ
    obtain ⟨Inv, i1, iX⟩ := hxP (BlockFormDirichlet.retainedLayerBonds S ΩD) Φ (B0 Φ) YI (Zop Φ) (hP Φ hΦ) hYI hYx (eZ Φ hΦ)
    beta_reduce
    rw [i1.invOn_eq, hYI.invOn_eq]
    exact iX

end Fam

end WalkFamilies
end CoreLean

end
