module

public import CoreLean.AveragingCut
public import CoreLean.LB1
public import CoreLean.LB2

@[expose] public section

/-! # The block inverse `(QFQ^*)^{-1}` for a compressed inverse `F`

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363) and `lem:second-operator-walks`(ii) (l. 10439): the argument of
the argument of `cor:landau-block-inverse` at the actual operators for any middle operator `F = cinv π X` in place of `G_π` (for `lem:second-operator-walks`,
`F = G_c = cinv π (Δ_𝖺 - Δ^{(2)})`): from families of `Qh²`, `F - G`, `Q^*h̄²` and of `Y⁻¹`, (i) the products
`Qh²·(F - G)·Q^*h̄²` expand `Q(F - G)Q^*`; (ii) the family of `lem:perturbed-block-inverse` expands a two-sided inverse
`Inv` of `Y + Σ𝒵 + Q(F - G)Q^* = QFQ^* + Σ𝒵`, and `(QFQ^*)^{-1} = cinv π (QFQ^*) = Inv∘π` (`cinv_eq_shifted`).
* `qgq_split_gen`, `block_inverse_general_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

/-- `Y + Σ𝒵 + Q(F - G)Q^* = QFQ^* + Σ𝒵` for `F = cinv π X`. -/
lemma qgq_split_gen (hG : G.LieInput) (X : Quad S N → Module.End ℂ F1) (m : ℝ) (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (Φ : Quad S N) :
    yop S hG DD Φ.U + zsum hG m hD +
        (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
          ((LinearMap.toContinuousLinearMap (cinv (piF1 hG DD) (X Φ) -
            SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
            (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U))) =
      LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U ∘ₗ cinv (piF1 hG DD) (X Φ) ∘ₗ
        QseqStar S (fun _ => True) lgM Φ.U) + zsum hG m hD := by
  have key : ∀ a b c : E, a + c + (b - a) = b + c := fun a b c => by abel
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, yop_apply]
  have e2 : ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (cinv (piF1 hG DD) (X Φ) -
        SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))) x =
      Qseq S (fun _ => True) lgM Φ.U (cinv (piF1 hG DD) (X Φ) (QseqStar S (fun _ => True) lgM Φ.U x)) -
        Qseq S (fun _ => True) lgM Φ.U (SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S)
          (QseqStar S (fun _ => True) lgM Φ.U x)) := by
    show Qseq S (fun _ => True) lgM Φ.U ((cinv (piF1 hG DD) (X Φ) -
      SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S)) (QseqStar S (fun _ => True) lgM Φ.U x)) = _
    rw [LinearMap.sub_apply, map_sub]
  rw [e2]
  exact key _ _ _

open Classical in
/-- **`cor:landau-block-inverse` for a general middle operator `F = cinv π X`** on one sequence (see the module
documentation). -/
theorem block_inverse_general_perS (hG : G.LieInput) (X : Quad S N → Module.End ℂ F1) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (β' : ℝ) {δ₀ γb : ℝ} (hδ₀ : 0 < δ₀)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ RM) (hr2 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ RM)
    (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * RM)
    {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    {good : Quad S N → Prop} (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, good Φ → ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) lgM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    {Clf θπ Cinv θΓ : ℝ} (hCinv : 0 ≤ Cinv) (hθΓ : 0 < θΓ) {IQ IP IQs IY : Type}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → F1 →L[ℂ] E}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F1 →L[ℂ] F1}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → E →L[ℂ] F1}
    {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → E →L[ℂ] E}
    (hQ : IsWalkFamily G (fieldKind1 β') (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hP : IsWalkFamily G sourceKind1 (fieldKind1 β') 𝔔 θπ 1 (δ₀ / 2 ^ 18) ωP bP KP)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs)
    (eQ : ∀ Φ, good Φ → IsWalkExpansion KQ Φ ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp (sigF1 N hD)))
    (eP : ∀ Φ, good Φ → IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap (cinv (piF1 hG DD) (X Φ) -
      SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))))
    (eQs : ∀ Φ, good Φ → IsWalkExpansion KQs Φ
      ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)).comp (sigDat N hD)))
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (hYr : ∀ κ Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ωY κ).last.1 0 → f c = f' c) → KY κ Φ f = KY κ Φ f')
    (eY : ∀ Φ, good Φ → ∃ YI : E →L[ℂ] E, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD) YI ∧ IsWalkExpansion KY Φ YI)
    (hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * θπ)) ≤ 1 / 2) :
    let δπ := δ₀ / 2 ^ 18
    let δD := min (θΓ / 8) (δπ / 4)
    let θZ := (S.toContSeq).c1 (1 / 4) (δπ / 2) * (S.toContSeq).c1 (1 / 4) δπ * S.L * countN2 S.L RW ^ 2 *
      Clf ^ 2 * θπ
    let Zop := fun Φ : Quad S N => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (cinv (piF1 hG DD) (X Φ) -
        SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))
    -- the families: `𝒵 = Q·P·Q^*` and `(Y + 𝒵)^{-1}`
    let ωZ := trip3W ωQ ωP ωQs
    let KZ := lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs
    let ωI := Sum.elim ωY (pbJPW ωY ωZ)
    let KI := pbK (ωY := ωY) (ωZ := ωZ) KY KZ
    -- (i)
    (∃ b : Trip3 ωQ ωP ωQs → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 (δπ / 4) ωZ b KZ ∧
      ∀ Φ, good Φ → IsWalkExpansion KZ Φ (Zop Φ)) ∧
    -- (ii)
    ∃ b : IY ⊕ pbJP ωY (trip3W ωQ ωP ωQs) → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8)
        ωI b KI ∧
      (∀ j Φ (f f' : E), (∀ c : LBond S, cm c ∈ enl (ωI j).last.1 0 → f c = f' c) → KI j Φ f = KI j Φ f') ∧
      ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
        IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ) Inv ∧
        IsWalkExpansion KI Φ Inv ∧
        cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ cinv (piF1 hG DD) (X Φ) ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) = (Inv : E →ₗ[ℂ] E) * BlockFormDirichlet.piRet hG S ΩD := by
  intro δπ δD θZ Zop ωZ KZ ωI KI
  obtain ⟨⟨bZ, hZ⟩, hxZ⟩ := lb_Z h28 hsep β' hδ₀ hr1 hr2 hlog hQ hP hQs
  have hxZop : ∀ Φ, good Φ → IsWalkExpansion KZ Φ (Zop Φ) := fun Φ hg =>
    (hxZ Φ _ _ _ (hgood Φ hg) (eQ Φ hg) (eP Φ hg) (eQs Φ hg)).of_eq
      (qgq_sig hG hD _ (cinv (piF1 hG DD) (X Φ) - SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))
        (cinv_sub_piF1_supp hG _ _) Φ.U)
  refine ⟨⟨bZ, hZ, hxZop⟩, ?_⟩
  obtain ⟨⟨b', hfam⟩, hx⟩ := perturbed_block_inverse_T (hD := hD) (RW := RW) (G := G) h28 hsep 𝔔 𝔔Y h𝔔 Cinv θΓ θZ (δπ / 4)
    hCinv hθΓ (by positivity) hpar hsmall ωY bY KY ωZ bZ _ hY hYU hZ
  have hc' : ∀ i, (ωI i).cubes = Sum.elim (fun κ => (ωY κ).cubes)
      (fun w => (ωY w.1.1).cubes ++ (w.1.2.map fun t => (ωZ t.1.1).cubes ++ (ωY t.1.2).cubes).flatten) i := by
    rintro (κ | w) <;> rfl
  refine ⟨b', hfam, ?_, fun Φ hg => ?_⟩
  · -- the last factor of a term is a term of the family of `Y⁻¹`, read on the last cube of its walk
    rintro (κ | w) Φ f f' hff
    · have hl : (ωI (Sum.inl κ)).last = (ωY κ).last := by
        unfold RWalk.last
        simp only [hc' (Sum.inl κ)]
        rfl
      rw [hl] at hff
      exact hYr κ Φ f f' hff
    · have hne : w.1.2 ≠ [] := w.2.1
      have hl : (ωI (Sum.inr w)).last = (ωY (w.1.2.getLast hne).1.2).last := by
        unfold RWalk.last
        simp only [hc' (Sum.inr w), Sum.elim_inr]
        obtain ⟨t0, ht0⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.getLast_append_of_ne_nil _ (List.ne_nil_of_mem (List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨t0, ht0, rfl⟩, List.mem_append_right _ (List.head_mem (ωY t0.1.2).ne)⟩))]
        rw [getLast_flatten_map (fun t => (ωZ t.1.1).cubes ++ (ωY t.1.2).cubes)
          (fun t => List.append_ne_nil_of_right_ne_nil _ (ωY t.1.2).ne) _ hne]
        exact List.getLast_append_of_ne_nil _ (ωY _).ne
      rw [hl] at hff
      simp only [KI, pbK, Sum.elim_inr, ContinuousLinearMap.comp_apply]
      congr 1
      refine foldr_apply_eq_of_last _ w.1.2 hne ?_
      simp only [neg_apply, ContinuousLinearMap.comp_apply]
      rw [hYr _ Φ f f' hff]
  obtain ⟨YI, hYI, hYIx⟩ := eY Φ hg
  obtain ⟨Inv, hInv, hInvx⟩ := hx (BlockFormDirichlet.retainedLayerBonds S ΩD) Φ (yop S hG DD Φ.U + zsum hG γb hD) YI (Zop Φ) (hgood Φ hg) hYI hYIx
    (hxZop Φ hg)
  refine ⟨Inv, hInv, hInvx, ?_⟩
  have hsplit := qgq_split_gen hG X γb hD Φ
  rw [hsplit] at hInv
  exact cinv_eq_shifted hG γb hD Φ.U DD _ (hQlie Φ hg) Inv hInv

end WalkFamilies
end CoreLean

end
