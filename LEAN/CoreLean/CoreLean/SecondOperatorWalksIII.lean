module

public import CoreLean.AveragingCut
public import CoreLean.GD17
public import CoreLean.PB1
public import CoreLean.SecondOperatorWalksI

@[expose] public section

/-!
# `lem:second-operator-walks`(iii): the walks of `G̃`

BALABAN_CORE.tex, `lem:second-operator-walks`(iii) (l. 10439) and its proof, on one sequence of the torus:
`G̃ = G_c - G_cQ^*(QG_cQ^*)^{-1}QG_c` (`gtD`), with the compressed inverse `(QG_cQ^*)^{-1} = cinv π (QG_cQ^*)`. From the
families of `G_c` (sources to fields, `(B_c, 1, δ)`), `Qh²` (`(C_lf, 1, δ)`), `Q^*h̄²` (`(C_lf, 0, δ)`), and of the inverse
`Inv` with `(QG_cQ^*)^{-1} = Inv∘π` (`(C_I, -2, δ)`): `lem:walk-expansion-product`(i) four times from the right, at the
rates `δ, δ/2, δ/4, δ/8`, gives the family of the products `G_c·Q^*h̄²·Inv·Qh²·G_c`, and with the negatives of these
terms the union with the family of `G_c` expands `G̃`: `π` fixes `QG_cx`, because `G_cx` has values in `𝔤^c` in the
Dirichlet domain and `Q` maps these forms to `𝔤^c`.
* `gtD`, `sow_iii_perS`.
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
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "DD" => S.ef ⁻¹' ΩD
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

variable {hG} in
/-- **`G̃ = G_c - G_cQ^*(QG_cQ^*)^{-1}QG_c`**, with the inverse `(QG_cQ^*)^{-1} = cinv π (QG_cQ^*)` compressed to the
bonds of the layers retained in the domain `D`. -/
def gtD (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) : Module.End ℂ Forms :=
  gcD hG D Φ - gcD hG D Φ ∘ₗ QseqStar S (fun _ => True) lgM Φ.U ∘ₗ
    cinv (BlockFormDirichlet.piRet hG S (S.ef '' D)) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG D Φ ∘ₗ QseqStar S (fun _ => True) lgM Φ.U) ∘ₗ
    Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG D Φ

omit [NeZero N] in
lemma fieldKind1_act_neg (β : ℝ) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (g : Forms) :
    (fieldKind1 (N := N) (S := S) β).act u (-g) = -(fieldKind1 (N := N) (S := S) β).act u g := by
  funext μ x
  simp only [fieldKind1, Pi.neg_apply, Ad_neg]

omit [NeZero N] in
/-- The negatives of the terms of an expansion expand the negative. -/
lemma IsWalkExpansion.neg' {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} {A : E₁ →L[ℂ] E₂}
    (h : IsWalkExpansion K Φ A) : IsWalkExpansion (fun ι Φ => -K ι Φ) Φ (-A) := fun f => by
  simpa using (h f).neg

/-- **`lem:second-operator-walks`(iii) and (iv) on one sequence, with a general right factor**: a family `R` of a kind
`κ₁` expanding `G_c∘A` at the right end; the union of `R` with the negatives of the products `G_c·Q^*h̄²·Inv·Qh²·R`
expands `G̃∘A`. `A = id`, `R` the family of `G_c` is (iii); `A = (𝔰 ↦ f_𝔰)` is (iv). -/
theorem sow_iii_gen {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {good : Quad S N → Prop} (β : ℝ)
    {δ BGc Clf CI : ℝ} (hδ : 0 < δ)
    (hr0 : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hr1 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ RM)
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2) ≤ RM) (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2 / 2) ≤ RM)
    (hlog : 8 * Real.log S.L ≤ δ / 2 / 2 / 2 * RM)
    (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, good Φ → ∀ (x : Forms) (c : LBond S), Qseq S (fun _ => True) lgM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    {IC IQ IQs II : Type}
    {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → Forms →L[ℂ] Forms}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → Forms →L[ℂ] E}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → E →L[ℂ] Forms}
    {ωI : II → RWalk hD RW} {bI : II → ℝ} {KI : II → Quad S N → E →L[ℂ] E}
    (hCf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 BGc 1 δ ωC bC KC)
    (eC : ∀ Φ, good Φ → IsWalkExpansion KC Φ (cl (gcD hG DD Φ)))
    (hQf : IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 δ ωQ bQ KQ)
    (eQ : ∀ Φ, good Φ → IsWalkExpansion KQ Φ ((cl (Qseq S (fun _ => True) lgM Φ.U)).comp (sigF1 N hD)))
    (hQsf : IsWalkFamily G (dataKind S) (sourceKind1 (N := N) (S := S)) 𝔔 Clf 0 δ ωQs bQs KQs)
    (eQs : ∀ Φ, good Φ → IsWalkExpansion KQs Φ ((cl (QseqStar S (fun _ => True) lgM Φ.U)).comp (sigDat N hD)))
    (hIf : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CI (-2) δ ωI bI KI)
    (eI : ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E, IsWalkExpansion KI Φ Inv ∧
      cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ QseqStar S (fun _ => True) lgM Φ.U) =
        (Inv : E →ₗ[ℂ] E) * BlockFormDirichlet.piRet hG S ΩD)
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (hκ₁ : κ₁.IsBlockNorm) (A : Quad S N → E₁ →L[ℂ] Forms) {BR : ℝ}
    {IR : Type} {ωR : IR → RWalk hD RW} {bR : IR → ℝ} {KR : IR → Quad S N → E₁ →L[ℂ] Forms}
    (hRf : IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 BR 1 δ ωR bR KR)
    (eR : ∀ Φ, good Φ → IsWalkExpansion KR Φ ((cl (gcD hG DD Φ)).comp (A Φ))) :
    let c1 := fun (α d : ℝ) => (S.toContSeq).c1 α d
    let N2 := countN2 S.L RW
    let C1 := c1 (1 / 4) δ * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * Clf * BR
    let C2 := c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ ((2 : ℤ).natAbs) * N2 * CI * C1
    let C3 := c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * Clf * C2
    let C4 := c1 (1 / 4) (δ / 2 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * BGc * C3
    -- the products `Qh²·R`, `Inv·(⋯)`, `Q^*h̄²·(⋯)`, `-G_c·(⋯)`, and `R` with these
    let ω1 := prodW ωQ ωR
    let K1 := prodK (ω := ωQ) (ω' := ωR) KQ KR
    let ω2 := prodW ωI ω1
    let K2 := prodK (ω := ωI) (ω' := ω1) KI K1
    let ω3 := prodW ωQs ω2
    let K3 := prodK (ω := ωQs) (ω' := ω2) KQs K2
    let ω4 := prodW ωC ω3
    let K4 := fun (q : ProdIdx ωC ω3) (Φ : Quad S N) => -(prodK (ω := ωC) (ω' := ω3) KC K3 q Φ)
    let ωU := Sum.elim ωR ω4
    let KU := Sum.elim KR K4
    ∃ b : IR ⊕ ProdIdx ωC ω3 → ℝ,
      ((∀ ι, (ωC ι).first.2 = 0) → (∀ ι, (ωR ι).first.2 = 0) → ∀ i, (ωU i).first.2 = 0) ∧
      ((∀ ι, (ωR ι).last.2 = 0) → ∀ i, (ωU i).last.2 = 0) ∧
      ((∃ R' : IR → Quad S N → Forms →L[ℂ] Forms, (∀ ι Φ, KR ι Φ = (R' ι Φ).comp (A Φ)) ∧
        (∀ ι Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωR ι).last.1 0 → x ∈ bondsOf Ω μ) → (R' ι Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = R' ι Φ)) →
        ∃ K' : IR ⊕ ProdIdx ωC ω3 → Quad S N → Forms →L[ℂ] Forms, (∀ i Φ, KU i Φ = (K' i Φ).comp (A Φ)) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωU i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
      (LieValued G KC → LieValued G KR → LieValued G KU) ∧
      ((∀ ι Φ f μ x, x ∉ enl (ωC ι).first.1 0 → KC ι Φ f μ x = 0) →
        (∀ ι Φ f μ x, x ∉ enl (ωR ι).first.1 0 → KR ι Φ f μ x = 0) → (∀ i Φ f μ x, x ∉ enl (ωU i).first.1 0 → KU i Φ f μ x = 0)) ∧
      IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 (BR + C4) 1 (δ / 2 / 2 / 2 / 2) ωU b KU ∧
      ∀ Φ, good Φ → IsWalkExpansion KU Φ ((cl (gtD hG DD Φ)).comp (A Φ)) := by
  intro c1 N2 C1 C2 C3 C4 ω1 K1 ω2 K2 ω3 K3 ω4 K4 ωU KU
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have hL0 : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have hRM0 : (0 : ℝ) ≤ RM := by positivity
  obtain ⟨hwi, -⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  have hlg : ∀ (d : ℝ) (p : ℤ), |(p : ℝ)| ≤ 2 → δ / 2 / 2 / 2 ≤ d → 4 * |(p : ℝ)| * Real.log S.L ≤ d * RM :=
    fun d p hp hd => by
      have h1 : 4 * |(p : ℝ)| * Real.log S.L ≤ 8 * Real.log S.L :=
        mul_le_mul_of_nonneg_right (by linarith) hL0
      have h2 : δ / 2 / 2 / 2 * RM ≤ d * RM := mul_le_mul_of_nonneg_right hd hRM0
      linarith
  -- `P₁ = Qh²·G_c`
  obtain ⟨-, ω1', hc1, hP1f, hP1x⟩ := hwi κ₁ (fieldKind1 β) (dataKind S) hκ₁ fk1 dk 𝔔 Clf BR 1 1 δ
    ωQ bQ KQ ωR bR KR hQf hRf hδ hr0 (hlg _ _ (by norm_num) (by linarith))
  obtain rfl : ω1' = ω1 := funext fun q => RWalk.ext_cubes (hc1 q)
  have hP1f' := hP1f.congr_params (show _ = C1 from rfl) (show (1 : ℤ) + 1 = 2 by norm_num) rfl
  -- `P₂ = Inv·P₁`
  have hIf2 := hIf.mono_rate dk.nonneg (show δ / 2 ≤ δ by linarith)
  obtain ⟨-, ω2', hc2, hP2f, hP2x⟩ := hwi κ₁ (dataKind S) (dataKind S) hκ₁ dk dk 𝔔 CI C1 (-2) 2 (δ / 2)
    ωI bI KI ω1 _ _ hIf2 hP1f' (by positivity) hr1 (hlg _ _ (by norm_num) (by linarith))
  obtain rfl : ω2' = ω2 := funext fun q => RWalk.ext_cubes (hc2 q)
  have hP2f' := hP2f.congr_params (show _ = C2 from rfl) (show (-2 : ℤ) + 2 = 0 by norm_num) rfl
  -- `P₃ = Q^*h̄²·P₂`
  have hQsf3 := hQsf.mono_rate dk.nonneg (show δ / 2 / 2 ≤ δ by linarith)
  obtain ⟨-, ω3', hc3, hP3f, hP3x⟩ := hwi κ₁ (dataKind S) sourceKind1 hκ₁ dk sk1 𝔔 Clf C2 0 0 (δ / 2 / 2)
    ωQs bQs KQs ω2 _ _ hQsf3 hP2f' (by positivity) hr2 (hlg _ _ (by norm_num) (by linarith))
  obtain rfl : ω3' = ω3 := funext fun q => RWalk.ext_cubes (hc3 q)
  have hP3f' := hP3f.congr_params (show _ = C3 from rfl) (show (0 : ℤ) + 0 = 0 by norm_num) rfl
  -- `P₄ = G_c·P₃`
  have hCf4 := hCf.mono_rate src1_nonneg (show δ / 2 / 2 / 2 ≤ δ by linarith)
  obtain ⟨-, ω4', hc4, hP4f, hP4x⟩ := hwi κ₁ sourceKind1 (fieldKind1 β) hκ₁ sk1 fk1 𝔔 BGc C3 1 0
    (δ / 2 / 2 / 2) ωC bC KC ω3 _ _ hCf4 hP3f' (by positivity) hr3 (hlg _ _ (by norm_num) le_rfl)
  obtain rfl : ω4' = ω4 := funext fun q => RWalk.ext_cubes (hc4 q)
  have hP4f' := (hP4f.neg_of_blockNorm fk1 (fieldKind1_act_neg β)).congr_params (show _ = C4 from rfl)
    (show (1 : ℤ) + 0 = 1 by norm_num) rfl
  have hRf5 := hRf.mono_rate hκ₁.nonneg (show δ / 2 / 2 / 2 / 2 ≤ δ by linarith)
  -- the ends: the first cube of a product is that of a term of `G_c`, the last that of a term of `R`
  have h4first : (∀ ι, (ωC ι).first.2 = 0) → ∀ q, (ω4 q).first.2 = 0 := fun hCr q => by
    rw [rw_first_app (hc4 q)]
    exact hCr _
  have h4last : (∀ ι, (ωR ι).last.2 = 0) → ∀ q, (ω4 q).last.2 = 0 := fun hRl q => by
    rw [rw_last_app (hc4 q), rw_last_app (hc3 _), rw_last_app (hc2 _), rw_last_app (hc1 _)]
    exact hRl _
  refine ⟨_, fun hCr hRr => by rintro (ι | q); exacts [hRr ι, h4first hCr q],
    fun hRl => by rintro (ι | q); exacts [hRl ι, h4last hRl q],
    fun ⟨R', hR', hRa⟩ => ⟨Sum.elim R' (fun q Φ => -((KC q.1.1 Φ).comp ((KQs q.1.2.1.1 Φ).comp ((KI q.1.2.1.2.1.1 Φ).comp
      ((KQ q.1.2.1.2.1.2.1.1 Φ).comp (R' q.1.2.1.2.1.2.1.2 Φ)))))), by
        rintro (ι | q) Φ
        · exact hR' ι Φ
        · show -((KC q.1.1 Φ).comp ((KQs q.1.2.1.1 Φ).comp ((KI q.1.2.1.2.1.1 Φ).comp
            ((KQ q.1.2.1.2.1.2.1.1 Φ).comp (KR q.1.2.1.2.1.2.1.2 Φ))))) = _
          rw [hR']
          rfl, by
        rintro (ι | q) Φ Ω hΩ
        · exact hRa ι Φ Ω hΩ
        · have hl : (ω4 q).last = (ωR q.1.2.1.2.1.2.1.2).last := by
            rw [rw_last_app (hc4 q), rw_last_app (hc3 _), rw_last_app (hc2 _), rw_last_app (hc1 _)]
          simp only [Sum.elim_inr, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]
          rw [hRa _ Φ Ω (by rw [← hl]; exact hΩ)]⟩,
    fun hCL hRL => by
      rintro (ι | q)
      exacts [hRL ι, fun Φ f μ x => (G.lieCSubmodule hG).neg_mem (hCL q.1.1 Φ _ μ x)],
    fun hCV hRV => by
      rintro (ι | q)
      exacts [hRV ι, fun Φ f μ x hx => neg_eq_zero.2 (hCV q.1.1 Φ _ μ x (by
        rw [← rw_first_app (hc4 q)]; exact hx))],
    hRf5.sum hP4f', fun Φ hg => ?_⟩
  have hadm := hgood Φ hg
  obtain ⟨Inv, hIx, hcinv⟩ := eI Φ hg
  have x4 := hP4x Φ _ _ hadm (eC Φ hg) (hP3x Φ _ _ hadm (eQs Φ hg) (hP2x Φ _ _ hadm hIx
    (hP1x Φ _ _ hadm (eQ Φ hg) (eR Φ hg))))
  rw [comp_qsig_comp hG hD (gcD hG DD Φ) (cinv_piF1_supp hG _).2 Φ.U,
    qsig_comp hG hD _ ((cl (gcD hG DD Φ)).comp (A Φ)) fun a => (cinv_piF1_supp hG _).1 (A Φ a)] at x4
  have hs := (eR Φ hg).sum x4.neg'
  convert hs using 1
  -- `G̃ = G_c - G_cQ^*·Inv·Q·G_c`: `π` fixes `QG_cx`
  refine ContinuousLinearMap.ext fun x₀ => ?_
  set x := A Φ x₀
  have hfix : BlockFormDirichlet.piRet hG S ΩD (Qseq S (fun _ => True) lgM Φ.U (gcD hG DD Φ x)) =
      Qseq S (fun _ => True) lgM Φ.U (gcD hG DD Φ x) := by
    funext c
    have hP : piF1 hG DD (gcD hG DD Φ x) = gcD hG DD Φ x := P_cinv (piF1_idem hG DD) x
    by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
    swap
    · rw [BlockFormDirichlet.piRet_of_notMem hG hc]
      exact (WalkLocal.retained_landau_Qseq_zero_off_layer hG ΩD
        ((by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))) Fact.out Φ.U _ hP c hc).symm
    have hmem := hQlie Φ hg (gcD hG DD Φ x) c
    rw [hP] at hmem
    rw [BlockFormDirichlet.piRet_of_mem hG hc]
    exact RelativeAverage.piProj_self hG hmem
  have hci : cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) lgM Φ.U) (Qseq S (fun _ => True) lgM Φ.U (gcD hG DD Φ x)) =
      Inv (Qseq S (fun _ => True) lgM Φ.U (gcD hG DD Φ x)) := by
    rw [LinearMap.congr_fun hcinv]
    show Inv (BlockFormDirichlet.piRet hG S ΩD _) = _
    rw [hfix]
  have hgt : gtD hG DD Φ (A Φ x₀) = gcD hG DD Φ (A Φ x₀) - gcD hG DD Φ (QseqStar S (fun _ => True) lgM Φ.U (cinv (BlockFormDirichlet.piRet hG S ΩD)
        (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ QseqStar S (fun _ => True) lgM Φ.U)
        (Qseq S (fun _ => True) lgM Φ.U (gcD hG DD Φ x)))) := by
    unfold gtD
    rw [BlockFormDirichlet.piRet_image]
    rfl
  refine hgt.trans (?_ : _ =
    gcD hG DD Φ x + -gcD hG DD Φ (QseqStar S (fun _ => True) lgM Φ.U
      (Inv (Qseq S (fun _ => True) lgM Φ.U (gcD hG DD Φ x)))))
  rw [hci, sub_eq_add_neg]

/-- **`lem:second-operator-walks`(iii) on one sequence** (see the module documentation). -/
theorem sow_iii_perS {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {good : Quad S N → Prop} (β : ℝ)
    {δ BGc Clf CI : ℝ} (hδ : 0 < δ)
    (hr0 : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hr1 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ RM)
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2) ≤ RM) (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2 / 2) ≤ RM)
    (hlog : 8 * Real.log S.L ≤ δ / 2 / 2 / 2 * RM)
    (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, good Φ → ∀ (x : Forms) (c : LBond S), Qseq S (fun _ => True) lgM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    {IC IQ IQs II : Type}
    {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → Forms →L[ℂ] Forms}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → Forms →L[ℂ] E}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → E →L[ℂ] Forms}
    {ωI : II → RWalk hD RW} {bI : II → ℝ} {KI : II → Quad S N → E →L[ℂ] E}
    (hCf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 BGc 1 δ ωC bC KC)
    (eC : ∀ Φ, good Φ → IsWalkExpansion KC Φ (cl (gcD hG DD Φ)))
    (hQf : IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 δ ωQ bQ KQ)
    (eQ : ∀ Φ, good Φ → IsWalkExpansion KQ Φ ((cl (Qseq S (fun _ => True) lgM Φ.U)).comp (sigF1 N hD)))
    (hQsf : IsWalkFamily G (dataKind S) (sourceKind1 (N := N) (S := S)) 𝔔 Clf 0 δ ωQs bQs KQs)
    (eQs : ∀ Φ, good Φ → IsWalkExpansion KQs Φ ((cl (QseqStar S (fun _ => True) lgM Φ.U)).comp (sigDat N hD)))
    (hIf : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CI (-2) δ ωI bI KI)
    (eI : ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E, IsWalkExpansion KI Φ Inv ∧
      cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ QseqStar S (fun _ => True) lgM Φ.U) =
        (Inv : E →ₗ[ℂ] E) * BlockFormDirichlet.piRet hG S ΩD) :
    let c1 := fun (α d : ℝ) => (S.toContSeq).c1 α d
    let N2 := countN2 S.L RW
    let C1 := c1 (1 / 4) δ * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * Clf * BGc
    let C2 := c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ ((2 : ℤ).natAbs) * N2 * CI * C1
    let C3 := c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * Clf * C2
    let C4 := c1 (1 / 4) (δ / 2 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * BGc * C3
    -- the products `Qh²·R`, `Inv·(⋯)`, `Q^*h̄²·(⋯)`, `-G_c·(⋯)`, and `R` with these
    let ω1 := prodW ωQ ωC
    let K1 := prodK (ω := ωQ) (ω' := ωC) KQ KC
    let ω2 := prodW ωI ω1
    let K2 := prodK (ω := ωI) (ω' := ω1) KI K1
    let ω3 := prodW ωQs ω2
    let K3 := prodK (ω := ωQs) (ω' := ω2) KQs K2
    let ω4 := prodW ωC ω3
    let K4 := fun (q : ProdIdx ωC ω3) (Φ : Quad S N) => -(prodK (ω := ωC) (ω' := ω3) KC K3 q Φ)
    let ωU := Sum.elim ωC ω4
    let KU := Sum.elim KC K4
    ∃ b : IC ⊕ ProdIdx ωC ω3 → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 (BGc + C4) 1 (δ / 2 / 2 / 2 / 2) ωU b KU ∧
      ∀ Φ, good Φ → IsWalkExpansion KU Φ (cl (gtD hG DD Φ)) := by
  intro c1 N2 C1 C2 C3 C4 ω1 K1 ω2 K2 ω3 K3 ω4 K4 ωU KU
  obtain ⟨b, -, -, -, -, -, hf, hx⟩ := sow_iii_gen hD hG h28 hsep β hδ hr0 hr1 hr2 hr3 hlog hgood hQlie hCf eC hQf eQ
    hQsf eQs hIf eI sourceKind1 sourceKind1_isBlockNorm (fun _ => ContinuousLinearMap.id ℂ Forms) hCf
    (fun Φ hΦ => by simpa using eC Φ hΦ)
  exact ⟨b, hf, fun Φ hΦ => by simpa using hx Φ hΦ⟩

end WalkFamilies
end CoreLean
