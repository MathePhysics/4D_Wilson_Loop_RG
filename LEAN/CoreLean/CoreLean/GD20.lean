module

public import CoreLean.GD19

@[expose] public section

/-! # `lem:g-walks`: the family of `R_G`, all directions

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9958–9984): the summand of `R_G` of a cube is
`K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D(gwTerms)𝒢_□` (`gw_cube`), and `D = Σ_κ ι_κ a₀^{-1}D_κ` on `0`-forms (`D0L_sum`).
The families of the directions, followed by `a₀^{-1}ι_κ` (`ciota_family`: the block norm of the `1`-form `cι_κg` is at
most `|c|` times that of `g`, and `cι_κ` commutes with the adjoint action), and the families (G1), (G2) of `K(h_□)G_□h_□`
and `P_{□,1}(h_□)G_□h_□` are united into a family of `1`-forms whose sum is `Σ_□(gwK + gwC + D gwTerms 𝒢_□)`
(`gw_RG_family`).
* `ciota_blk`, `ciota_act`, `ciota_family`, `D0L_sum`, `gw_RG_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap

omit [NeZero N] in
/-- **`‖cι_κg‖_{∞,Δ(y)} ≤ |c|‖g‖_{∞,Δ(y)}`.** -/
lemma ciota_blk (c : ℂ) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (y : Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U ((c • iotaL S N κ) g) y ≤
      ‖c‖ * (sourceKind (N := N) (S := S)).blk U g y := by
  rw [src1_eq]
  refine supSet_comp_le _ _ _ (norm_nonneg _) fun x _ => ?_
  rw [norm_unit]
  have h : (fun i => ((c • iotaL S N κ) g) i x) = c • fun i => iotaL S N κ g i x := by
    funext i
    rfl
  rw [h, norm_smul, norm_iota]

omit [NeZero N] in
/-- **`cι_κ` commutes with the adjoint action.** -/
lemma ciota_act (c : ℂ) (κ : Fin 4) (u : Fine → GLN) (g : Fine → Mat) :
    (c • iotaL S N κ) ((sourceKind (N := N) (S := S)).act u g) =
      (sourceKind1 (N := N) (S := S)).act u ((c • iotaL S N κ) g) := by
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, iota_act]
  funext ν x
  show c • Ad (u x) (iotaL S N κ g ν x) = Ad (u x) (c • iotaL S N κ g ν x)
  simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {P : Quad S N → Prop}

/-- **An explicit family of sources followed by `cι_κ`.** -/
lemma HasFamE.ciota {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → Forms →L[ℂ] (Fine → Mat)} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFamE G sourceKind1 sourceKind 𝔔 B p δ P ω K A) (c : ℂ) (κ : Fin 4) :
    HasFamE G sourceKind1 sourceKind1 𝔔 (‖c‖ * B) p δ P ω (fun ι Φ => (c • iotaL S N κ).comp (K ι Φ))
      (fun Φ => (c • iotaL S N κ).comp (A Φ)) := by
  obtain ⟨b, hf, hx⟩ := h
  exact ⟨_, hf.comp_left (c • iotaL S N κ) (norm_nonneg c) (ciota_blk c κ) src1_nonneg
    (fun u _ g => ciota_act c κ u g), fun Φ hΦ => (hx Φ hΦ).comp_left _⟩

omit [NeZero N] in
/-- **`D = Σ_κ ι_κ a^{-1}D_κ`** on `0`-forms. -/
lemma D0L_sum (a : ℂ) (U : Config N (SequenceAverages.N0 S)) :
    cl (D0L a U) = ∑ κ : Fin 4, (a⁻¹ • iotaL S N κ).comp (cl (DdL true U κ)) := by
  refine ContinuousLinearMap.ext fun g => funext fun μ => funext fun x => ?_
  simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, iotaL_apply]
  rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [if_neg (Ne.symm hν), smul_zero]) (by simp), if_pos rfl]
  show Dfw a U μ g x = a⁻¹ • Dd true U μ g x
  simp only [Dd, if_true, Dfw, inv_one, one_smul]

section RG

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD' : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
variable (G) (hG : G.LieInput) (RW) (cw : ℝ)

set_option quotPrecheck false in
local notation "QD" => {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD').InD q}
local notation "QW" => Qw (hM := hM) (hR := hR) (N := N) G cw
local notation "a0c" => (((SequenceAverages.a0 S : ℝ) : ℂ))

/-- **The walks of the family of `R_G`'s summands**: those of `𝒦_□`, `𝒞_□` and of the four directions. -/
abbrev rgW {Id : Fin 4 → Type} (ωd : ∀ κ, Id κ → RWalk hD' RW) (ωK ωC : QD → RWalk hD' RW) :
    (QD ⊕ QD) ⊕ (((Id 0 ⊕ Id 1) ⊕ Id 2) ⊕ Id 3) → RWalk hD' RW :=
  Sum.elim (Sum.elim ωK ωC) (Sum.elim (Sum.elim (Sum.elim (ωd 0) (ωd 1)) (ωd 2)) (ωd 3))

/-- **The terms of the family of `R_G`'s summands.** -/
abbrev rgK {Id : Fin 4 → Type} (Kd : ∀ κ, Id κ → Quad S N → Forms →L[ℂ] (Fine → Mat)) :
    (QD ⊕ QD) ⊕ (((Id 0 ⊕ Id 1) ⊕ Id 2) ⊕ Id 3) → Quad S N → Forms →L[ℂ] Forms :=
  Sum.elim (Sum.elim (fun q Φ => oneCubeG hD' (fun q _ U => gwK hG hM hR hme heM hD' U q) q.1 Φ)
      (fun q Φ => oneCubeG hD' (fun q _ U => gwC hG hM hR hme heM hD' U q) q.1 Φ))
    (Sum.elim (Sum.elim (Sum.elim (fun ι Φ => (a0c⁻¹ • iotaL S N 0).comp (Kd 0 ι Φ))
      (fun ι Φ => (a0c⁻¹ • iotaL S N 1).comp (Kd 1 ι Φ))) (fun ι Φ => (a0c⁻¹ • iotaL S N 2).comp (Kd 2 ι Φ)))
      (fun ι Φ => (a0c⁻¹ • iotaL S N 3).comp (Kd 3 ι Φ)))

/-- **The family of `Σ_□ (K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D gwTerms 𝒢_□)`**, from the families of the four
directions and of (G1), (G2). -/
theorem gw_RG_family {P : Quad S N → Prop} {δ : ℝ} (Bd : Fin 4 → ℝ) {Id : Fin 4 → Type}
    {ωd : ∀ κ, Id κ → RWalk hD' RW} {Kd : ∀ κ, Id κ → Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (hdir : ∀ κ : Fin 4, HasFamE G sourceKind1 sourceKind (QW) (Bd κ) 0 δ P (ωd κ) (Kd κ) (fun Φ => ∑ q : QD,
      (cl (DdL true Φ.U κ * gwTerms hG hM hR hme heM hD' Φ.U q.2)).comp
        (cl (gwG hG hM hR hme heM hD' Φ.U q.1))))
    {ωK : QD → RWalk hD' RW} {bK : QD → ℝ} {BK : ℝ}
    (hK : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BK 0 δ ωK bK
      (fun q Φ => oneCubeG hD' (fun q _ U => gwK hG hM hR hme heM hD' U q) q.1 Φ))
    {ωC : QD → RWalk hD' RW} {bC : QD → ℝ} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BC 0 δ ωC bC
      (fun q Φ => oneCubeG hD' (fun q _ U => gwC hG hM hR hme heM hD' U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind1 (QW)
      (BK + BC + (‖a0c⁻¹‖ * Bd 0 + ‖a0c⁻¹‖ * Bd 1 + ‖a0c⁻¹‖ * Bd 2 + ‖a0c⁻¹‖ * Bd 3)) 0 δ P (rgW (hD' := hD') (RW := RW) ωd ωK ωC)
      (rgK (G := G) (hme := hme) (heM := heM) (hD' := hD') (hG := hG) Kd)
      (fun Φ => ∑ q : QD, (cl (gwK hG hM hR hme heM hD' Φ.U q.1) + cl (gwC hG hM hR hme heM hD' Φ.U q.1) +
        (cl (D0L a0c Φ.U)).comp ((cl (gwTerms hG hM hR hme heM hD' Φ.U q.2)).comp
          (cl (gwG hG hM hR hme heM hD' Φ.U q.1))))) := by
  have hKf : HasFamE G sourceKind1 sourceKind1 (QW) BK 0 δ P ωK
      (fun q Φ => oneCubeG hD' (fun q _ U => gwK hG hM hR hme heM hD' U q) q.1 Φ)
      (fun Φ => ∑ q : QD, cl (gwK hG hM hR hme heM hD' Φ.U q.1)) := by
    refine ⟨bK, hK, fun Φ _ f => ?_⟩
    have h := hasSum_fintype (fun q : QD =>
      (oneCubeG hD' (fun q _ U => gwK hG hM hR hme heM hD' U q) q.1 Φ) f)
    simpa only [oneCubeG_sub, ContinuousLinearMap.sum_apply] using h
  have hCf : HasFamE G sourceKind1 sourceKind1 (QW) BC 0 δ P ωC
      (fun q Φ => oneCubeG hD' (fun q _ U => gwC hG hM hR hme heM hD' U q) q.1 Φ)
      (fun Φ => ∑ q : QD, cl (gwC hG hM hR hme heM hD' Φ.U q.1)) := by
    refine ⟨bC, hC, fun Φ _ f => ?_⟩
    have h := hasSum_fintype (fun q : QD =>
      (oneCubeG hD' (fun q _ U => gwC hG hM hR hme heM hD' U q) q.1 Φ) f)
    simpa only [oneCubeG_sub, ContinuousLinearMap.sum_apply] using h
  have hd := fun κ : Fin 4 => (hdir κ).ciota a0c⁻¹ κ
  refine ((hKf.union hCf).union ((((hd 0).union (hd 1)).union (hd 2)).union (hd 3))).congr rfl fun Φ _ => ?_
  rw [D0L_sum]
  refine ContinuousLinearMap.ext fun J => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, map_sum, Fin.sum_univ_four, Finset.sum_add_distrib, LinearMap.coe_toContinuousLinearMap',
    Module.End.mul_apply]

end RG

end WalkFamilies
end CoreLean

end
