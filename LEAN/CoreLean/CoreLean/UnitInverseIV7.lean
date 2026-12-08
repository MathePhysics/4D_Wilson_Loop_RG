import CoreLean.UnitInverseIV6

/-! # `lem:unit-inverse-walks`(iv): the inverse on the `𝔤^c`-valued functions on `S`

BALABAN_CORE.tex, l. 10768. Let `V` be the space of the functions with values in `𝔤^c` which vanish off `S`, and `P = π1_S`
the projection onto `V`. With `Σ_□𝒵^U_□ = 1 − P` (`zsumU_apply`, `Ω_D = 𝕋`), `1_SΓ_S = Γ_S = Γ_S1_S`, and `πΓ_S = Γ_S`,
the operator `𝒜 = x + Γ_Sπ + (1 − P)` acts on `V` as `x + Γ_S`, and `(1 − P)𝒜 = (x + 1)(1 − P)` (`zsumU_shift`). Hence its
inverse maps `V` into `V`, and `1_S𝒜^{-1}1_S` inverts `x1_S + Γ_S` on the `𝔤^c`-valued functions (`restrict_inverse`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The functions with values in `𝔤^c` which vanish off `S`. -/
def InV (Sbs : Set (LBond S)) (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ c, f c ∈ G.lieC ∧ (c ∉ Sbs → f c = 0)

include hG in
lemma zero_mem_lieC : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC :=
  (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)

/-- `Σ𝒵^U = 1 − P`, pointwise. -/
lemma zsumU_eq (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (Sbs : Set (LBond S))
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) (c : LBond S) :
    zsumU hG hD Sbs f c = f c - if c ∈ Sbs then piProj hG (f c) else 0 := by
  rw [zsumU_apply hG hD Sbs f (hΩ c), shiftU]

/-- `(1 − P)f = 0` exactly for `f ∈ V`. -/
lemma zsumU_eq_zero_iff (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (Sbs : Set (LBond S))
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : zsumU hG hD Sbs f = 0 ↔ InV (G := G) Sbs f := by
  constructor
  · intro h c
    have hc := congrFun h c
    rw [zsumU_eq hG hD hΩ, Pi.zero_apply, sub_eq_zero] at hc
    by_cases hcS : c ∈ Sbs
    · rw [if_pos hcS] at hc
      exact ⟨hc ▸ proj_mem hG _, fun h' => absurd hcS h'⟩
    · rw [if_neg hcS] at hc
      exact ⟨hc ▸ zero_mem_lieC hG, fun _ => hc⟩
  · intro h
    funext c
    rw [zsumU_eq hG hD hΩ, Pi.zero_apply]
    by_cases hcS : c ∈ Sbs
    · rw [if_pos hcS, proj_of_mem hG (h c).1, sub_self]
    · rw [if_neg hcS, (h c).2 hcS, sub_zero]

/-- `(1 − P)² = 1 − P`. -/
lemma zsumU_idem (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (Sbs : Set (LBond S))
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : zsumU hG hD Sbs (zsumU hG hD Sbs f) = zsumU hG hD Sbs f := by
  funext c
  rw [zsumU_eq hG hD hΩ, zsumU_eq hG hD hΩ]
  by_cases hcS : c ∈ Sbs
  · have h := congrFun (map_sub (projD hG S) f (projD hG S f)) c
    simp only [Pi.sub_apply, projD_apply, proj_idem, sub_self] at h
    rw [if_pos hcS, if_pos hcS, h, sub_zero]
  · rw [if_neg hcS, if_neg hcS, sub_zero, sub_zero]

/-- The values of `Γ_S` lie in `V`. -/
lemma inV_of_Γs (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hπ : (projD hG S).comp Γs = Γs)
    (g : LBond S → Matrix (Fin N) (Fin N) ℂ) : InV (G := G) Sbs (Γs g) := fun c => by
  refine ⟨?_, fun hc => ?_⟩
  · rw [← hπ, ContinuousLinearMap.comp_apply, projD_apply]
    exact proj_mem hG _
  · rw [← hΓl, ContinuousLinearMap.comp_apply, restr_apply, if_neg hc]

/-- **`(1 − P)𝒜 = (x + 1)(1 − P)`** for `𝒜 = x + Γ_Sπ + (1 − P)`. -/
lemma zsumU_shift (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hπ : (projD hG S).comp Γs = Γs) (x : ℝ)
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    zsumU hG hD Sbs ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + zsumU hG hD Sbs)) f) = (((x : ℝ) : ℂ) + 1) • zsumU hG hD Sbs f := by
  have h0 : zsumU hG hD Sbs (Γs (projD hG S f)) = 0 :=
    (zsumU_eq_zero_iff hG hD hΩ Sbs _).2 (inV_of_Γs hG Sbs Γs hΓl hπ _)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, h0, zsumU_idem hG hD hΩ, zero_add, add_smul, one_smul]

/-- On `V`, `𝒜 = x + Γ_S`. -/
lemma A_on_V (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) (x : ℝ)
    {ν : LBond S → Matrix (Fin N) (Fin N) ℂ} (hν : InV (G := G) Sbs ν) :
    (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + zsumU hG hD Sbs)) ν = ((x : ℝ) : ℂ) • ν + Γs ν := by
  have hπν : projD hG S ν = ν := funext fun c => by rw [projD_apply, proj_of_mem hG (hν c).1]
  have hz : zsumU hG hD Sbs ν = 0 := (zsumU_eq_zero_iff hG hD hΩ Sbs ν).2 hν
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, hπν, hz, add_zero]

lemma restr_of_inV (Sbs : Set (LBond S)) {ν : LBond S → Matrix (Fin N) (Fin N) ℂ} (hν : InV (G := G) Sbs ν) :
    restrBonds Sbs ν = ν := funext fun c => by
  rw [restr_apply]
  split_ifs with hc
  · rfl
  · exact ((hν c).2 hc).symm

/-- **The inverse on the `𝔤^c`-valued functions on `S`**: if `𝒜 = x + Γ_Sπ + Σ𝒵^U` is invertible, `x ≥ 0`, then
`1_S𝒜^{-1}1_S` maps them into themselves and inverts `x1_S + Γ_S` there. -/
theorem restrict_inverse (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hΓr : Γs.comp (restrBonds Sbs) = Γs) (hπ : (projD hG S).comp Γs = Γs)
    {x : ℝ} (hx : 0 ≤ x) (Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (h1 : ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + zsumU hG hD Sbs))).comp Inv = ContinuousLinearMap.id ℂ _)
    (h2 : Inv.comp (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + zsumU hG hD Sbs)) = ContinuousLinearMap.id ℂ _) :
    (restrBonds Sbs).comp (Inv.comp (restrBonds Sbs)) =
        (restrBonds Sbs).comp (((restrBonds Sbs).comp (Inv.comp (restrBonds Sbs))).comp (restrBonds Sbs)) ∧
      ∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) →
        (∀ c, (restrBonds Sbs).comp (Inv.comp (restrBonds Sbs)) μ c ∈ G.lieC) ∧
        ((x : ℂ) • restrBonds Sbs + Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          (LBond S → Matrix (Fin N) (Fin N) ℂ)) ((restrBonds Sbs).comp (Inv.comp (restrBonds Sbs)) μ) =
          restrBonds Sbs μ ∧
        (restrBonds Sbs).comp (Inv.comp (restrBonds Sbs)) (((x : ℂ) • restrBonds Sbs + Γs :
          (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) μ) =
          restrBonds Sbs μ := by
  set A := ((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
    (Γs.comp (projD hG S) + zsumU hG hD Sbs) with hA
  have hs : ((x : ℝ) : ℂ) + 1 ≠ 0 := by
    have e : ((x : ℝ) : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast (by linarith : x + 1 ≠ 0)
  -- the inverse maps `V` into `V`
  have hInvV : ∀ ν, InV (G := G) Sbs ν → InV (G := G) Sbs (Inv ν) := fun ν hν => by
    have hAρ : A (Inv ν) = ν := by rw [← ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.id_apply]
    have h := zsumU_shift hG hD hΩ Sbs Γs hΓl hπ x (Inv ν)
    rw [hAρ, (zsumU_eq_zero_iff hG hD hΩ Sbs ν).2 hν] at h
    exact (zsumU_eq_zero_iff hG hD hΩ Sbs _).1 (smul_eq_zero.mp h.symm |>.resolve_left hs)
  have hRμ : ∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → InV (G := G) Sbs (restrBonds Sbs μ) :=
    fun μ hμ c => by
      rw [restr_apply]
      split_ifs with hc
      · exact ⟨hμ c, fun h' => absurd hc h'⟩
      · exact ⟨zero_mem_lieC hG, fun _ => rfl⟩
  refine ⟨?_, fun μ hμ => ?_⟩
  · ext1 f
    simp only [ContinuousLinearMap.comp_apply, restr_idem']
  set ν := restrBonds Sbs μ with hν
  have hνV := hRμ μ hμ
  have hρV := hInvV ν hνV
  have hInvS : (restrBonds Sbs).comp (Inv.comp (restrBonds Sbs)) μ = Inv ν := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hν, restr_of_inV Sbs hρV]
  have hxR : ∀ f, InV (G := G) Sbs f → ((x : ℂ) • restrBonds Sbs + Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)) f = A f := fun f hf => by
    rw [hA, A_on_V hG hD hΩ Sbs Γs x hf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      restr_of_inV Sbs hf]
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [hInvS]
    exact (hρV c).1
  · rw [hInvS, hxR _ hρV, ← ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.id_apply]
  · have hμν : ((x : ℂ) • restrBonds Sbs + Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond S → Matrix (Fin N) (Fin N) ℂ)) μ = A ν := by
      rw [← hxR ν hνV, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, hν, restr_idem' Sbs μ, ← ContinuousLinearMap.comp_apply Γs, hΓr]
    have hAνV : InV (G := G) Sbs (A ν) := by
      refine (zsumU_eq_zero_iff hG hD hΩ Sbs _).1 ?_
      rw [hA, zsumU_shift hG hD hΩ Sbs Γs hΓl hπ x ν, (zsumU_eq_zero_iff hG hD hΩ Sbs ν).2 hνV, smul_zero]
    rw [hμν, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, restr_of_inV Sbs hAνV,
      ← ContinuousLinearMap.comp_apply Inv, h2, ContinuousLinearMap.id_apply]
    exact restr_of_inV Sbs hνV

end WalkFamilies
end CoreLean

end
