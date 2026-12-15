import CoreLean.GD23
import CoreLean.CinvPerturb
import CoreLean.WalkFamilySum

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
    (∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD)
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S) - delta2D hG DD Φ))) ∧
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → Forms →L[ℂ] Forms),
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 θc' 1 (δ / 2 / 2 / 2) ω b K ∧
      ∀ Φ, P Φ → IsWalkExpansion K Φ (cl (gcD hG DD Φ) -
        cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (PairConcrete.aC_ne S)))) ∧
    ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → Forms →L[ℂ] Forms),
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 (BG + θc') 1 (δ / 2 / 2 / 2) ω b K ∧
      ∀ Φ, P Φ → IsWalkExpansion K Φ (cl (gcD hG DD Φ)) := by
  intro θc θc'
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  obtain ⟨hwi, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  -- the products `𝓡^c = GΔ^{(2)}`
  obtain ⟨-, ωR, -, hRf, hRx⟩ := hwi (fieldKind1 β) sourceKind1 (fieldKind1 β) fk1 sk1 fk1 𝔔 BG CΔ 1 (-1) δ
    ωG bG KG ωΔ bΔ KΔ hGf hΔf hδ hr1 (by
      rw [show |((-1 : ℤ) : ℝ)| = 1 by norm_num, mul_one]
      exact hlog1)
  have hRf' := hRf.congr_params (show _ = θc from rfl) (show (1 : ℤ) + -1 = 0 by norm_num) rfl
  -- their chains
  obtain ⟨ωC, -, hCf, hCx⟩ := hwii (fieldKind1 β) fk1 𝔔 θc (δ / 2) ωR _ _ hRf' (by positivity) hr2 hsmall
  -- the products of the chains with the terms of `G`
  have hGf2 := hGf.mono_rate src1_nonneg (show δ / 2 / 2 ≤ δ by linarith)
  obtain ⟨-, ωP, -, hPf, hPx⟩ := hwi sourceKind1 (fieldKind1 β) (fieldKind1 β) sk1 fk1 fk1 𝔔 (2 * θc) BG 0 1
    (δ / 2 / 2) ωC _ _ ωG bG KG hCf hGf2 (by positivity) hr3 (by
      rw [show |((1 : ℤ) : ℝ)| = 1 by norm_num, mul_one]
      exact hlog3)
  have hPf' := hPf.congr_params (show _ = θc' from rfl) (show (0 : ℤ) + 1 = 1 by norm_num) rfl
  have hGf3 := hGf.mono_rate src1_nonneg (show δ / 2 / 2 / 2 ≤ δ by linarith)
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
  refine ⟨fun Φ hΦ => ?_, ⟨_, ωP, _, _, hPf', fun Φ hΦ => ?_⟩,
    ⟨_, _, _, _, (hGf3.sum hPf').congr_params rfl rfl rfl, fun Φ hΦ => ?_⟩⟩
  · have hadm := hP Φ hΦ
    obtain ⟨Inv, h1, h2, -⟩ := hCx Φ _ hadm (hRx Φ _ _ hadm (eG Φ hΦ) (eΔ Φ hΦ))
    exact (hgc Φ hΦ Inv h1 h2).1
  · have hadm := hP Φ hΦ
    obtain ⟨Inv, h1, h2, hx⟩ := hCx Φ _ hadm (hRx Φ _ _ hadm (eG Φ hΦ) (eΔ Φ hΦ))
    rw [(hgc Φ hΦ Inv h1 h2).2]
    exact hPx Φ _ _ hadm hx (eG Φ hΦ)
  · have hadm := hP Φ hΦ
    obtain ⟨Inv, h1, h2, hx⟩ := hCx Φ _ hadm (hRx Φ _ _ hadm (eG Φ hΦ) (eΔ Φ hΦ))
    have hs := (eG Φ hΦ).sum (hPx Φ _ _ hadm hx (eG Φ hΦ))
    rw [← (hgc Φ hΦ Inv h1 h2).2] at hs
    convert hs using 1
    abel

end WalkFamilies
end CoreLean
