module

public import CoreLean.WalkSer
public import CoreLean.GD23
public import CoreLean.CinvPerturb
public import CoreLean.WalkFamilySum
public import CoreLean.WalkEnds0

@[expose] public section

/-!
# `lem:second-operator-walks`(i): the walks of `G_c`

BALABAN_CORE.tex, `lem:second-operator-walks`(i) (l. 10439) and its proof, on one sequence of the torus. With
`G = Δ_𝖺^{-1}` (`GsD`) and `G_c = (Δ_𝖺 - Δ^{(2)})^{-1}` (`gcD`), both compressed inverses on the forms with values in
`𝔤^c`, from a family of `G` (sources to fields, `(B_G, 1, δ)`) and a family of `Δ^{(2)}` (fields to sources,
`(C_Δ, -1, δ)`):

* the products `𝓡^c = GΔ^{(2)}` for the linked indices form a family `(θ_c, 0, δ/2)` (`lem:walk-expansion-product`(i));
* their chains form a family `(2θ_c, 0, δ/4)`, and at a quadruple where the two families are expansions `I - GΔ^{(2)}` is
  invertible, the chains expanding `(I - GΔ^{(2)})^{-1} - I` (part (ii), with `c₁(½, δ/4)N''θ_c ≤ ½`);
* the products of the chains with the terms of `G` form a family `(θ'_c, 1, δ/8)` which expands
  `((I - GΔ^{(2)})^{-1} - I)G = G_c - G`, since `G_c = (I - GΔ^{(2)})^{-1}G` (`cinv_sub_eq`; in particular
  `Δ_𝖺 - Δ^{(2)}` is invertible on these forms), and the union with the family of `G` expands `G_c`.
* `gcD`, `sow_i_perS`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

variable {hG} in
/-- **`G_c = (Δ_𝖺 - Δ^{(2)})^{-1}`**, the compressed inverse on the forms with values in `𝔤^c` in `D`. -/
def gcD (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) : Module.End ℂ Forms :=
  cinv (piF1 hG D) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
    delta2D hG D Φ)

/-- **`lem:second-operator-walks`(i) and (iv) on one sequence, with a general right factor**: from families of `G` and
of `Δ^{(2)}`, and a family `W` of a kind `κ₁` expanding `G∘A`, the families of `(G_c - G)∘A` and of `G_c∘A`, and the
invertibility of `Δ_𝖺 - Δ^{(2)}`; `A = id`, `W = G` is (i), `A = (𝔰 ↦ f_𝔰)` with the family of `lem:divergence-walks` is
(iv). -/
theorem sow_i_gen {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop} (β : ℝ)
    {δ BG CΔ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hlog1 : 4 * Real.log S.L ≤ δ * RM)
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 2 / 2) ≤ RM)
    (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2) ≤ RM) (hlog3 : 4 * Real.log S.L ≤ δ / 2 / 2 * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2 / 2) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * countN2 S.L RW * BG * CΔ) ≤ 1 / 2)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hKG : ∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))))
    {IG : Type} {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → Forms →L[ℂ] Forms}
    (hGf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 BG 1 δ ωG bG KG)
    (eG : ∀ Φ, P Φ → IsWalkExpansion KG Φ
      (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))))
    {IΔ : Type} {ωΔ : IΔ → RWalk hD RW} {bΔ : IΔ → ℝ} {KΔ : IΔ → Quad S N → Forms →L[ℂ] Forms}
    (hΔf : IsWalkFamily G (fieldKind1 β) (sourceKind1 (N := N) (S := S)) 𝔔 CΔ (-1) δ ωΔ bΔ KΔ)
    (eΔ : ∀ Φ, P Φ → IsWalkExpansion KΔ Φ (cl (delta2D hG DD Φ)))
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (hκ₁ : κ₁.IsBlockNorm) (A : Quad S N → E₁ →L[ℂ] Forms) {BW : ℝ}
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → E₁ →L[ℂ] Forms}
    (hWf : IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 BW 1 δ ωW bW KW)
    (eW : ∀ Φ, P Φ → IsWalkExpansion KW Φ
      ((cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))).comp (A Φ))) :
    let θc := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * countN2 S.L RW * BG * CΔ
    let θc' := (S.toContSeq).c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * countN2 S.L RW * (2 * θc) * BW
    -- the families: the products `𝓡 = GΔ^{(2)}`, their chains, the products of the chains with `W`, and `W` with these
    let ωR := prodW ωG ωΔ
    let KR := prodK (ω := ωG) (ω' := ωΔ) KG KΔ
    let ωC := serW ωR
    let KC := serK (ω := ωR) KR
    let ωP := prodW ωC ωW
    let KP := prodK (ω := ωC) (ω' := ωW) KC KW
    let ωU := Sum.elim ωW ωP
    let KU := Sum.elim KW KP
    (∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S) - delta2D hG DD Φ))) ∧
    (∃ b : ProdIdx ωC ωW → ℝ,
      ((∀ ι, (ωG ι).first.2 = 0) → ∀ i, (ωP i).first.2 = 0) ∧ ((∀ ι, (ωW ι).last.2 = 0) → ∀ i, (ωP i).last.2 = 0) ∧
      ((∃ W' : IW → Quad S N → Forms →L[ℂ] Forms, (∀ ι Φ, KW ι Φ = (W' ι Φ).comp (A Φ)) ∧
        (∀ ι Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωW ι).last.1 0 → x ∈ bondsOf Ω μ) → (W' ι Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = W' ι Φ)) →
        ∃ K' : ProdIdx ωC ωW → Quad S N → Forms →L[ℂ] Forms, (∀ i Φ, KP i Φ = (K' i Φ).comp (A Φ)) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωP i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
      (LieValued G KG → LieValued G KP) ∧
      ((∀ ι Φ f μ x, x ∉ enl (ωG ι).first.1 0 → KG ι Φ f μ x = 0) → (∀ i Φ f μ x, x ∉ enl (ωP i).first.1 0 → KP i Φ f μ x = 0)) ∧
      IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 θc' 1 (δ / 2 / 2 / 2) ωP b KP ∧
      ∀ Φ, P Φ → IsWalkExpansion KP Φ ((cl (gcD hG DD Φ) -
        cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))).comp (A Φ))) ∧
    ∃ b : IW ⊕ ProdIdx ωC ωW → ℝ,
      ((∀ ι, (ωG ι).first.2 = 0) → (∀ ι, (ωW ι).first.2 = 0) → ∀ i, (ωU i).first.2 = 0) ∧
      ((∀ ι, (ωW ι).last.2 = 0) → ∀ i, (ωU i).last.2 = 0) ∧
      ((∃ W' : IW → Quad S N → Forms →L[ℂ] Forms, (∀ ι Φ, KW ι Φ = (W' ι Φ).comp (A Φ)) ∧
        (∀ ι Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωW ι).last.1 0 → x ∈ bondsOf Ω μ) → (W' ι Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = W' ι Φ)) →
        ∃ K' : IW ⊕ ProdIdx ωC ωW → Quad S N → Forms →L[ℂ] Forms, (∀ i Φ, KU i Φ = (K' i Φ).comp (A Φ)) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωU i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
      (LieValued G KG → LieValued G KW → LieValued G KU) ∧
      ((∀ ι Φ f μ x, x ∉ enl (ωG ι).first.1 0 → KG ι Φ f μ x = 0) →
        (∀ ι Φ f μ x, x ∉ enl (ωW ι).first.1 0 → KW ι Φ f μ x = 0) → (∀ i Φ f μ x, x ∉ enl (ωU i).first.1 0 → KU i Φ f μ x = 0)) ∧
      IsWalkFamily G κ₁ (fieldKind1 β) 𝔔 (BW + θc') 1 (δ / 2 / 2 / 2) ωU b KU ∧
      ∀ Φ, P Φ → IsWalkExpansion KU Φ ((cl (gcD hG DD Φ)).comp (A Φ)) := by
  intro θc θc' ωR KR ωC KC ωP KP ωU KU
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  obtain ⟨hwi, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  -- the products `𝓡^c = GΔ^{(2)}`
  obtain ⟨-, ωR', hcR, hRf, hRx⟩ := hwi (fieldKind1 β) sourceKind1 (fieldKind1 β) fk1 sk1 fk1 𝔔 BG CΔ 1 (-1) δ
    ωG bG KG ωΔ bΔ KΔ hGf hΔf hδ hr1 (by
      rw [show |((-1 : ℤ) : ℝ)| = 1 by norm_num, mul_one]
      exact hlog1)
  obtain rfl : ωR' = ωR := funext fun q => RWalk.ext_cubes (hcR q)
  have hRf' := hRf.congr_params (show _ = θc from rfl) (show (1 : ℤ) + -1 = 0 by norm_num) rfl
  -- their chains
  obtain ⟨ωC', hcC, hCf, hCx⟩ := hwii (fieldKind1 β) fk1 𝔔 θc (δ / 2) ωR _ _ hRf' (by positivity) hr2 hsmall
  obtain rfl : ωC' = ωC := funext fun j => RWalk.ext_cubes (hcC j)
  -- the products of the chains with the terms of `G`
  have hWf2 := hWf.mono_rate hκ₁.nonneg (show δ / 2 / 2 ≤ δ by linarith)
  obtain ⟨-, ωP', hcP, hPf, hPx⟩ := hwi κ₁ (fieldKind1 β) (fieldKind1 β) hκ₁ fk1 fk1 𝔔 (2 * θc) BW 0 1
    (δ / 2 / 2) ωC _ _ ωW bW KW hCf hWf2 (by positivity) hr3 (by
      rw [show |((1 : ℤ) : ℝ)| = 1 by norm_num, mul_one]
      exact hlog3)
  obtain rfl : ωP' = ωP := funext fun q => RWalk.ext_cubes (hcP q)
  have hPf' := hPf.congr_params (show _ = θc' from rfl) (show (0 : ℤ) + 1 = 1 by norm_num) rfl
  have hWf3 := hWf.mono_rate hκ₁.nonneg (show δ / 2 / 2 / 2 ≤ δ by linarith)
  -- at a quadruple: for a two-sided inverse of `I - GΔ^{(2)}`, `G_c = (I - GΔ^{(2)})^{-1}G`
  have hgc : ∀ Φ, P Φ → ∀ Inv : Forms →L[ℂ] Forms,
      (ContinuousLinearMap.id ℂ Forms - (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (PairConcrete.aC_ne S))).comp (cl (delta2D hG DD Φ))).comp Inv = ContinuousLinearMap.id ℂ Forms →
      Inv.comp (ContinuousLinearMap.id ℂ Forms - (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (PairConcrete.aC_ne S))).comp (cl (delta2D hG DD Φ))) = ContinuousLinearMap.id ℂ Forms →
      IsUnit (ckern (piF1 hG DD)
        (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S) - delta2D hG DD Φ)) ∧
      cl (gcD hG DD Φ) - cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S)) =
        (Inv - ContinuousLinearMap.id ℂ Forms).comp
          (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))) := by
    intro Φ hΦ Inv h1 h2
    have e1 : (1 - GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S) *
        delta2D hG DD Φ) * (Inv : Module.End ℂ Forms) = 1 := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun T : Forms →L[ℂ] Forms => T x) h1
      simpa using this
    have e2 : (Inv : Module.End ℂ Forms) * (1 - GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (PairConcrete.aC_ne S) * delta2D hG DD Φ) = 1 := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun T : Forms →L[ℂ] Forms => T x) h2
      simpa using this
    obtain ⟨hU, hgc⟩ := cinv_sub_eq (piF1_idem hG DD) (hKG Φ hΦ) (delta2D hG DD Φ) (Inv : Module.End ℂ Forms) e1 e2
    refine ⟨hU, ContinuousLinearMap.ext fun x => ?_⟩
    have hx' : gcD hG DD Φ x = Inv (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (PairConcrete.aC_ne S) x) := LinearMap.congr_fun hgc x
    simp only [sub_apply, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, hx']
  -- the ends of the walks: the first cube of a product is that of a term of `G`, the last that of a term of `W`
  have hPfirst : (∀ ι, (ωG ι).first.2 = 0) → ∀ q, (ωP q).first.2 = 0 := fun hGr q => by
    rw [rw_first_app (hcP q), rw_first_flatten _ q.1.1.2.1 (hcC q.1.1), rw_first_app (hcR _)]
    exact hGr _
  have hPlast : (∀ ι, (ωW ι).last.2 = 0) → ∀ q, (ωP q).last.2 = 0 := fun hWl q => by
    rw [rw_last_app (hcP q)]
    exact hWl _
  -- the factorization through `A`: the products keep the right factor
  have hPfac : ∀ W' : IW → Quad S N → Forms →L[ℂ] Forms, (∀ ι Φ, KW ι Φ = (W' ι Φ).comp (A Φ)) →
      (∀ ι Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωW ι).last.1 0 → x ∈ bondsOf Ω μ) → (W' ι Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = W' ι Φ) →
      ∃ P' : {q : {l : List {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)} // l ≠ [] ∧
          l.IsChain fun ι ι' => (ωR ι).Linked (ωR ι')} × IW // (ωC q.1).Linked (ωW q.2)} →
        Quad S N → Forms →L[ℂ] Forms, (∀ q Φ,
        (q.1.1.1.foldr (fun (ι : {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)}) T =>
            ((KG ι.1.1 Φ).comp (KΔ ι.1.2 Φ)).comp T)
          (ContinuousLinearMap.id ℂ Forms)).comp (KW q.1.2 Φ) = (P' q Φ).comp (A Φ)) ∧
        (∀ q Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωP q).last.1 0 → x ∈ bondsOf Ω μ) → (P' q Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = P' q Φ) := fun W' hW' hWa =>
    ⟨fun q Φ => (q.1.1.1.foldr (fun (ι : {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)}) T =>
        ((KG ι.1.1 Φ).comp (KΔ ι.1.2 Φ)).comp T) (ContinuousLinearMap.id ℂ Forms)).comp (W' q.1.2 Φ),
      fun q Φ => by rw [hW']; rfl, fun q Φ Ω hΩ => by
        rw [ContinuousLinearMap.comp_assoc, hWa q.1.2 Φ Ω (by rw [← rw_last_app (hcP q)]; exact hΩ)]⟩
  -- the values: the first factor of a product is a term of `G`
  have hPlie : LieValued G KG → ∀ (q : {q : {l : List {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)} // l ≠ [] ∧
          l.IsChain fun ι ι' => (ωR ι).Linked (ωR ι')} × IW // (ωC q.1).Linked (ωW q.2)}) (Φ : Quad S N) (f : E₁)
      (μ : Fin 4) (x : Site (SequenceAverages.N0 S)),
      ((q.1.1.1.foldr (fun (ι : {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)}) T =>
        ((KG ι.1.1 Φ).comp (KΔ ι.1.2 Φ)).comp T) (ContinuousLinearMap.id ℂ Forms)).comp (KW q.1.2 Φ)) f μ x ∈
        G.lieC := fun hGL q Φ f μ x =>
    lie_foldr G (fun (ι : {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)}) => (KG ι.1.1 Φ).comp (KΔ ι.1.2 Φ))
      (fun ι _ μ x => hGL ι.1.1 Φ _ μ x) q.1.1.1 q.1.1.2.1 _ μ x
  -- the vanishing: the values of a product are values of a term of `G` with the same first cube
  have hPvan : (∀ ι Φ f μ x, x ∉ enl (ωG ι).first.1 0 → KG ι Φ f μ x = 0) → ∀ (q : {q : {l : List {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)} // l ≠ [] ∧
          l.IsChain fun ι ι' => (ωR ι).Linked (ωR ι')} × IW // (ωC q.1).Linked (ωW q.2)})
      (Φ : Quad S N) (f : E₁) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∉ enl (ωP q).first.1 0 →
      ((q.1.1.1.foldr (fun (ι : {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)}) T =>
        ((KG ι.1.1 Φ).comp (KΔ ι.1.2 Φ)).comp T) (ContinuousLinearMap.id ℂ Forms)).comp (KW q.1.2 Φ)) f μ x = 0 :=
    fun hGV q Φ f μ x hx => by
      obtain ⟨y, hy⟩ := foldr_head_eq
        (fun (ι : {q : IG × IΔ // (ωG q.1).Linked (ωΔ q.2)}) => (KG ι.1.1 Φ).comp (KΔ ι.1.2 Φ)) q.1.1.1 q.1.1.2.1
        (KW q.1.2 Φ f)
      have hf : (ωP q).first = (ωG (q.1.1.1.head q.1.1.2.1).1.1).first := by
        rw [rw_first_app (hcP q), rw_first_flatten _ q.1.1.2.1 (hcC q.1.1), rw_first_app (hcR _)]
      rw [ContinuousLinearMap.comp_apply, hy]
      exact hGV _ Φ _ μ x (by rw [← hf]; exact hx)
  refine ⟨fun Φ hΦ => ?_, ⟨_, hPfirst, hPlast, fun ⟨W', hW', hWa⟩ => hPfac W' hW' hWa, hPlie, hPvan,
      hPf', fun Φ hΦ => ?_⟩,
    ⟨_, fun hGr hWr => by rintro (ι | q); exacts [hWr ι, hPfirst hGr q],
      fun hWl => by rintro (ι | q); exacts [hWl ι, hPlast hWl q], fun ⟨W', hW', hWa⟩ => by
      obtain ⟨P', hP', hPa⟩ := hPfac W' hW' hWa
      exact ⟨Sum.elim W' P', by rintro (ι | q) Φ; exacts [hW' ι Φ, hP' q Φ],
        by rintro (ι | q) Φ Ω hΩ; exacts [hWa ι Φ Ω hΩ, hPa q Φ Ω hΩ]⟩,
      fun hGL hWL => by rintro (ι | q); exacts [hWL ι, hPlie hGL q],
      fun hGV hWV => by rintro (ι | q); exacts [hWV ι, hPvan hGV q],
      (hWf3.sum hPf').congr_params rfl rfl rfl, fun Φ hΦ => ?_⟩⟩
  · have hadm := hP Φ hΦ
    obtain ⟨Inv, h1, h2, -⟩ := hCx Φ _ hadm (hRx Φ _ _ hadm (eG Φ hΦ) (eΔ Φ hΦ))
    exact (hgc Φ hΦ Inv h1 h2).1
  · have hadm := hP Φ hΦ
    obtain ⟨Inv, h1, h2, hx⟩ := hCx Φ _ hadm (hRx Φ _ _ hadm (eG Φ hΦ) (eΔ Φ hΦ))
    rw [(hgc Φ hΦ Inv h1 h2).2, ContinuousLinearMap.comp_assoc]
    exact hPx Φ _ _ hadm hx (eW Φ hΦ)
  · have hadm := hP Φ hΦ
    obtain ⟨Inv, h1, h2, hx⟩ := hCx Φ _ hadm (hRx Φ _ _ hadm (eG Φ hΦ) (eΔ Φ hΦ))
    have hs := (eW Φ hΦ).sum (hPx Φ _ _ hadm hx (eW Φ hΦ))
    have he := (hgc Φ hΦ Inv h1 h2).2
    convert hs using 1
    refine ContinuousLinearMap.ext fun x => ?_
    have hx' := congrArg (fun T : Forms →L[ℂ] Forms => T (A Φ x)) he
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    rw [← hx']
    abel

/-- **`lem:second-operator-walks`(i) on one sequence**: from families of `G` and of `Δ^{(2)}`, the families of `G_c - G`
and of `G_c`, and the invertibility of `Δ_𝖺 - Δ^{(2)}` (see the module documentation). -/
theorem sow_i_perS {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop} (β : ℝ)
    {δ BG CΔ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hlog1 : 4 * Real.log S.L ≤ δ * RM)
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 2 / 2) ≤ RM)
    (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2) ≤ RM) (hlog3 : 4 * Real.log S.L ≤ δ / 2 / 2 * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2 / 2) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * countN2 S.L RW * BG * CΔ) ≤ 1 / 2)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hKG : ∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))))
    {IG : Type} {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → Forms →L[ℂ] Forms}
    (hGf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 BG 1 δ ωG bG KG)
    (eG : ∀ Φ, P Φ → IsWalkExpansion KG Φ
      (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S))))
    {IΔ : Type} {ωΔ : IΔ → RWalk hD RW} {bΔ : IΔ → ℝ} {KΔ : IΔ → Quad S N → Forms →L[ℂ] Forms}
    (hΔf : IsWalkFamily G (fieldKind1 β) (sourceKind1 (N := N) (S := S)) 𝔔 CΔ (-1) δ ωΔ bΔ KΔ)
    (eΔ : ∀ Φ, P Φ → IsWalkExpansion KΔ Φ (cl (delta2D hG DD Φ))) :
    let θc := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * countN2 S.L RW * BG * CΔ
    let θc' := (S.toContSeq).c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * countN2 S.L RW * (2 * θc) * BG
    let ωC := serW (prodW ωG ωΔ)
    let KC := serK (ω := prodW ωG ωΔ) (prodK (ω := ωG) (ω' := ωΔ) KG KΔ)
    let ωP := prodW ωC ωG
    let KP := prodK (ω := ωC) (ω' := ωG) KC KG
    (∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S) - delta2D hG DD Φ))) ∧
    (∃ b : ProdIdx ωC ωG → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 θc' 1 (δ / 2 / 2 / 2) ωP b KP ∧
      ∀ Φ, P Φ → IsWalkExpansion KP Φ (cl (gcD hG DD Φ) -
        cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S)))) ∧
    ∃ b : IG ⊕ ProdIdx ωC ωG → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 (BG + θc') 1 (δ / 2 / 2 / 2) (Sum.elim ωG ωP) b (Sum.elim KG KP) ∧
      ∀ Φ, P Φ → IsWalkExpansion (Sum.elim KG KP) Φ (cl (gcD hG DD Φ)) := by
  intro θc θc' ωC KC ωP KP
  obtain ⟨h1, ⟨b, -, -, -, -, -, hf, hx⟩, ⟨b', -, -, -, -, -, hf', hx'⟩⟩ := sow_i_gen hD hG h28 hsep β hδ hr1 hlog1 hr2 hr3
    hlog3 hsmall hP hKG hGf eG hΔf eΔ sourceKind1 sourceKind1_isBlockNorm (fun _ => ContinuousLinearMap.id ℂ Forms)
    hGf (fun Φ hΦ => by simpa using eG Φ hΦ)
  exact ⟨h1, ⟨b, hf, fun Φ hΦ => by simpa using hx Φ hΦ⟩, ⟨b', hf', fun Φ hΦ => by
    simpa using hx' Φ hΦ⟩⟩

end WalkFamilies
end CoreLean
