import CoreLean.GD19

/-! # `lem:g-walks`: the family of `R_G`, all directions

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9958–9984): the summand of `R_G` of a cube is
`K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D(gwTerms)𝒢_□` (`gw_cube`), and `D = Σ_κ ι_κ a₀^{-1}D_κ` on `0`-forms (`D0L_sum`).
The families of the directions, followed by `a₀^{-1}ι_κ` (`ciota_family`: the block norm of the `1`-form `cι_κg` is at
most `|c|` times that of `g`, and `cι_κ` commutes with the adjoint action), and the families (G1), (G2) of `K(h_□)G_□h_□`
and `P_{□,1}(h_□)G_□h_□` are united into a family of `1`-forms whose sum is `Σ_□(gwK + gwC + D gwTerms 𝒢_□)`
(`gw_RG_family`).
* `ciota_blk`, `ciota_act`, `ciota_family`, `HasFam11`, `D0L_sum`, `gw_RG_family`. -/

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

/-- **A family of `1`-forms with an expansion of `A(Φ)` at the configurations of `P`.** -/
def HasFam11 {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (G : GaugeGroup N) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (B : ℝ) (p : ℤ) (δ : ℝ) (P : Quad S N → Prop) (A : Quad S N → Forms →L[ℂ] Forms) : Prop :=
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → Forms →L[ℂ] Forms),
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 𝔔 B p δ ω b K ∧ ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {P : Quad S N → Prop}

omit [NeZero N] in
lemma HasFam11.add {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {A₁ A₂ : Quad S N → Forms →L[ℂ] Forms}
    (h₁ : HasFam11 hD RW G 𝔔 B₁ p δ P A₁) (h₂ : HasFam11 hD RW G 𝔔 B₂ p δ P A₂) :
    HasFam11 hD RW G 𝔔 (B₁ + B₂) p δ P (fun Φ => A₁ Φ + A₂ Φ) := by
  obtain ⟨I₁, ω₁, b₁, K₁, hf₁, hx₁⟩ := h₁
  obtain ⟨I₂, ω₂, b₂, K₂, hf₂, hx₂⟩ := h₂
  exact ⟨I₁ ⊕ I₂, _, _, _, hf₁.sum hf₂, fun Φ hΦ => (hx₁ Φ hΦ).sum (hx₂ Φ hΦ)⟩

lemma HasFam11.mono_rate {B : ℝ} {p : ℤ} {δ δ' : ℝ} {A : Quad S N → Forms →L[ℂ] Forms}
    (h : HasFam11 hD RW G 𝔔 B p δ P A) (hδ : δ' ≤ δ) : HasFam11 hD RW G 𝔔 B p δ' P A := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  exact ⟨I, ω, b, K, hf.mono_rate src1_nonneg hδ, hx⟩

omit [NeZero N] in
lemma HasFam11.congr {B B' : ℝ} {p : ℤ} {δ : ℝ} {A A' : Quad S N → Forms →L[ℂ] Forms}
    (h : HasFam11 hD RW G 𝔔 B p δ P A) (hB : B = B') (hA : ∀ Φ, P Φ → A Φ = A' Φ) :
    HasFam11 hD RW G 𝔔 B' p δ P A' := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  subst hB
  exact ⟨I, ω, b, K, hf, fun Φ hΦ => hA Φ hΦ ▸ hx Φ hΦ⟩

/-- **A family of sources followed by `cι_κ`.** -/
lemma HasFam1.ciota {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (h : HasFam1 hD RW G 𝔔 B p δ P A) (c : ℂ) (κ : Fin 4) :
    HasFam11 hD RW G 𝔔 (‖c‖ * B) p δ P (fun Φ => (c • iotaL S N κ).comp (A Φ)) := by
  obtain ⟨I, ω, b, K, hf, hx⟩ := h
  exact ⟨I, ω, _, _, hf.comp_left (c • iotaL S N κ) (norm_nonneg c) (ciota_blk c κ) src1_nonneg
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

/-- **The family of `Σ_□ (K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D gwTerms 𝒢_□)`**, from the families of the four
directions and of (G1), (G2). -/
theorem gw_RG_family {P : Quad S N → Prop} {δ : ℝ} (Bd : Fin 4 → ℝ)
    (hdir : ∀ κ : Fin 4, HasFam1 hD' RW G (QW) (Bd κ) 0 δ P (fun Φ => ∑ q : QD,
      (cl (DdL true Φ.U κ * gwTerms hG hM hR hme heM hD' Φ.U q.2)).comp
        (cl (gwG hG hM hR hme heM hD' Φ.U q.1))))
    {ωK : QD → RWalk hD' RW} {bK : QD → ℝ} {BK : ℝ}
    (hK : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BK 0 δ ωK bK
      (fun q Φ => oneCubeG hD' (fun q _ U => gwK hG hM hR hme heM hD' U q) q.1 Φ))
    {ωC : QD → RWalk hD' RW} {bC : QD → ℝ} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BC 0 δ ωC bC
      (fun q Φ => oneCubeG hD' (fun q _ U => gwC hG hM hR hme heM hD' U q) q.1 Φ)) :
    HasFam11 hD' RW G (QW)
      (BK + BC + (‖a0c⁻¹‖ * Bd 0 + ‖a0c⁻¹‖ * Bd 1 + ‖a0c⁻¹‖ * Bd 2 + ‖a0c⁻¹‖ * Bd 3)) 0 δ P
      (fun Φ => ∑ q : QD, (cl (gwK hG hM hR hme heM hD' Φ.U q.1) + cl (gwC hG hM hR hme heM hD' Φ.U q.1) +
        (cl (D0L a0c Φ.U)).comp ((cl (gwTerms hG hM hR hme heM hD' Φ.U q.2)).comp
          (cl (gwG hG hM hR hme heM hD' Φ.U q.1))))) := by
  have hKf : HasFam11 hD' RW G (QW) BK 0 δ P
      (fun Φ => ∑ q : QD, cl (gwK hG hM hR hme heM hD' Φ.U q.1)) := by
    refine ⟨QD, ωK, bK, _, hK, fun Φ _ f => ?_⟩
    have h := hasSum_fintype (fun q : QD =>
      (oneCubeG hD' (fun q _ U => gwK hG hM hR hme heM hD' U q) q.1 Φ) f)
    simpa only [oneCubeG_sub, ContinuousLinearMap.sum_apply] using h
  have hCf : HasFam11 hD' RW G (QW) BC 0 δ P
      (fun Φ => ∑ q : QD, cl (gwC hG hM hR hme heM hD' Φ.U q.1)) := by
    refine ⟨QD, ωC, bC, _, hC, fun Φ _ f => ?_⟩
    have h := hasSum_fintype (fun q : QD =>
      (oneCubeG hD' (fun q _ U => gwC hG hM hR hme heM hD' U q) q.1 Φ) f)
    simpa only [oneCubeG_sub, ContinuousLinearMap.sum_apply] using h
  have hd := fun κ : Fin 4 => (hdir κ).ciota a0c⁻¹ κ
  refine ((hKf.add hCf).add ((((hd 0).add (hd 1)).add (hd 2)).add (hd 3))).congr rfl fun Φ _ => ?_
  rw [D0L_sum]
  refine ContinuousLinearMap.ext fun J => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, map_sum, Fin.sum_univ_four, Finset.sum_add_distrib, LinearMap.coe_toContinuousLinearMap',
    Module.End.mul_apply]

end RG

end WalkFamilies
end CoreLean

end
