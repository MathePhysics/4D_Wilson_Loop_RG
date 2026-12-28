module

public import CoreLean.UnitInverseIV6

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the inverse on the `𝔤^c`-valued functions on `S`

BALABAN_CORE.tex, l. 10768. Let `V` be the space of the functions with values in `𝔤^c` which vanish off `S`, and `P = π1_S`
the projection onto `V`. With `Σ_□𝒵^U_□ = 1 − P` on the bonds retained in `Ω_D` (`zsumU_apply`), `1_SΓ_S = Γ_S = Γ_S1_S`, and `πΓ_S = Γ_S`,
the operator `𝒜 = x + Γ_Sπ + (1 − P)` acts on `V` as `x + Γ_S`, and `(1 − P)𝒜 = (x + 1)(1 − P)` (`oneSubP_shift`). Hence its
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

/-- `1 − P`, where `P = π1_S` is the projection onto `V`. -/
def oneSubP (Sbs : Set (LBond S)) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f c => shiftU hG Sbs c (f c)
      map_add' := fun f g => funext fun c => shiftU_add hG Sbs c (f c) (g c)
      map_smul' := fun a f => funext fun c => shiftU_smul hG Sbs c a (f c) }

lemma oneSubP_eq (Sbs : Set (LBond S)) (f : LBond S → Matrix (Fin N) (Fin N) ℂ) (c : LBond S) :
    oneSubP hG Sbs f c = f c - if c ∈ Sbs then piProj hG (f c) else 0 := by
  simp only [oneSubP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, shiftU]

/-- `(1 − P)f = 0` exactly for `f ∈ V`. -/
lemma oneSubP_eq_zero_iff (Sbs : Set (LBond S))
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : oneSubP hG Sbs f = 0 ↔ InV (G := G) Sbs f := by
  constructor
  · intro h c
    have hc := congrFun h c
    rw [oneSubP_eq hG, Pi.zero_apply, sub_eq_zero] at hc
    by_cases hcS : c ∈ Sbs
    · rw [if_pos hcS] at hc
      exact ⟨hc ▸ proj_mem hG _, fun h' => absurd hcS h'⟩
    · rw [if_neg hcS] at hc
      exact ⟨hc ▸ CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG, fun _ => hc⟩
  · intro h
    funext c
    rw [oneSubP_eq hG, Pi.zero_apply]
    by_cases hcS : c ∈ Sbs
    · rw [if_pos hcS, proj_of_mem hG (h c).1, sub_self]
    · rw [if_neg hcS, (h c).2 hcS, sub_zero]

/-- `(1 − P)² = 1 − P`. -/
lemma oneSubP_idem (Sbs : Set (LBond S))
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : oneSubP hG Sbs (oneSubP hG Sbs f) = oneSubP hG Sbs f := by
  funext c
  rw [oneSubP_eq hG, oneSubP_eq hG]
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
lemma oneSubP_shift (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hπ : (projD hG S).comp Γs = Γs) (x : ℝ)
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    oneSubP hG Sbs ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + oneSubP hG Sbs)) f) = (((x : ℝ) : ℂ) + 1) • oneSubP hG Sbs f := by
  have h0 : oneSubP hG Sbs (Γs (projD hG S f)) = 0 :=
    (oneSubP_eq_zero_iff hG Sbs _).2 (inV_of_Γs hG Sbs Γs hΓl hπ _)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, h0, oneSubP_idem hG, zero_add, add_smul, one_smul]

/-- On `V`, `𝒜 = x + Γ_S`. -/
lemma A_on_V (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) (x : ℝ)
    {ν : LBond S → Matrix (Fin N) (Fin N) ℂ} (hν : InV (G := G) Sbs ν) :
    (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + oneSubP hG Sbs)) ν = ((x : ℝ) : ℂ) • ν + Γs ν := by
  have hπν : projD hG S ν = ν := funext fun c => by rw [projD_apply, proj_of_mem hG (hν c).1]
  have hz : oneSubP hG Sbs ν = 0 := (oneSubP_eq_zero_iff hG Sbs ν).2 hν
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
theorem restrict_inverse (Sbs : Set (LBond S))
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hΓr : Γs.comp (restrBonds Sbs) = Γs) (hπ : (projD hG S).comp Γs = Γs)
    {x : ℝ} (hx : 0 ≤ x) (Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (h1 : ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + oneSubP hG Sbs))).comp Inv = ContinuousLinearMap.id ℂ _)
    (h2 : Inv.comp (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
      (Γs.comp (projD hG S) + oneSubP hG Sbs)) = ContinuousLinearMap.id ℂ _) :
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
    (Γs.comp (projD hG S) + oneSubP hG Sbs) with hA
  have hs : ((x : ℝ) : ℂ) + 1 ≠ 0 := by
    have e : ((x : ℝ) : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast (by linarith : x + 1 ≠ 0)
  -- the inverse maps `V` into `V`
  have hInvV : ∀ ν, InV (G := G) Sbs ν → InV (G := G) Sbs (Inv ν) := fun ν hν => by
    have hAρ : A (Inv ν) = ν := by rw [← ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.id_apply]
    have h := oneSubP_shift hG Sbs Γs hΓl hπ x (Inv ν)
    rw [hAρ, (oneSubP_eq_zero_iff hG Sbs ν).2 hν] at h
    exact (oneSubP_eq_zero_iff hG Sbs _).1 (smul_eq_zero.mp h.symm |>.resolve_left hs)
  have hRμ : ∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → InV (G := G) Sbs (restrBonds Sbs μ) :=
    fun μ hμ c => by
      rw [restr_apply]
      split_ifs with hc
      · exact ⟨hμ c, fun h' => absurd hc h'⟩
      · exact ⟨CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG, fun _ => rfl⟩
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
    rw [hA, A_on_V hG Sbs Γs x hf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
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
      refine (oneSubP_eq_zero_iff hG Sbs _).1 ?_
      rw [hA, oneSubP_shift hG Sbs Γs hΓl hπ x ν, (oneSubP_eq_zero_iff hG Sbs ν).2 hνV, smul_zero]
    rw [hμν, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, restr_of_inV Sbs hAνV,
      ← ContinuousLinearMap.comp_apply Inv, h2, ContinuousLinearMap.id_apply]
    exact restr_of_inV Sbs hνV

/-- **The inverse on the retained bonds and the inverse on `S`**: if `Inv` inverts `x + Γ_Sπ + Σ𝒵^U` on the retained bonds of
`Ω_D` and `S` consists of retained bonds, then `1_S⋅Inv⋅1_S` maps the `𝔤^c`-valued functions on `S` into themselves and
inverts `x1_S + Γ_S` there. The operator `Inv + (x + 1)^{-1}1` with the last term on the other bonds inverts
`x + Γ_Sπ + (1 − P)` on all the bonds. -/
theorem restrict_inverse_retained (Sbs : Set (LBond S)) (hSR : Sbs ⊆ retainedLayerBonds S ΩD)
    (Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΓl : (restrBonds Sbs).comp Γs = Γs) (hΓr : Γs.comp (restrBonds Sbs) = Γs) (hπ : (projD hG S).comp Γs = Γs)
    {x : ℝ} (hx : 0 ≤ x) (Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (h1 : ((restrBonds (retainedLayerBonds S ΩD)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ +
      (Γs.comp (projD hG S) + zsumU hG hD Sbs)).comp (restrBonds (retainedLayerBonds S ΩD)))).comp Inv =
        restrBonds (retainedLayerBonds S ΩD))
    (h2 : Inv.comp ((restrBonds (retainedLayerBonds S ΩD)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ +
      (Γs.comp (projD hG S) + zsumU hG hD Sbs)).comp (restrBonds (retainedLayerBonds S ΩD)))) =
        restrBonds (retainedLayerBonds S ΩD))
    (h3 : Inv = (restrBonds (retainedLayerBonds S ΩD)).comp (Inv.comp (restrBonds (retainedLayerBonds S ΩD)))) :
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
  set R : Set (LBond S) := retainedLayerBonds S ΩD with hR
  set F := (restrBonds R).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
    (Γs.comp (projD hG S) + zsumU hG hD Sbs)).comp (restrBonds R)) with hF
  have hs : ((x : ℝ) : ℂ) + 1 ≠ 0 := by
    have e : ((x : ℝ) : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast (by linarith : x + 1 ≠ 0)
  have hdis : ∀ c, c ∈ R → c ∉ Rᶜ := fun c hc hc' => hc' hc
  have hRR : (restrBonds (N := N) R).comp (restrBonds R) = restrBonds R := by
    ext1 f
    exact restr_idem' R f
  have hFl : (restrBonds R).comp F = F := by rw [hF, ← ContinuousLinearMap.comp_assoc, hRR]
  have hFr : F.comp (restrBonds R) = F := by
    rw [hF, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hRR]
  have hIr : Inv.comp (restrBonds R) = Inv := by
    conv_lhs => rw [h3]
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hRR]
    exact h3.symm
  have hIl : (restrBonds R).comp Inv = Inv := by
    conv_lhs => rw [h3]
    rw [← ContinuousLinearMap.comp_assoc, hRR]
    exact h3.symm
  obtain ⟨j1, j2, -, -⟩ := FA_inverse R Rᶜ hdis F Inv hFl hFr h1 h2 hIr hIl _ hs
  rw [Set.union_compl_self, restr_univ] at j1 j2
  -- `x + Γ_Sπ + (1 − P)` is the sum of the two blocks
  have hA : F + (((x : ℝ) : ℂ) + 1) • restrBonds Rᶜ =
      ((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
        (Γs.comp (projD hG S) + oneSubP hG Sbs) := by
    ext1 f
    funext c
    have hΓf : Γs (projD hG S (restrBonds R f)) = Γs (projD hG S f) := by
      have h : ∀ g, Γs g = Γs (restrBonds Sbs g) := fun g => by
        conv_lhs => rw [← hΓr]
        rfl
      rw [h, h (projD hG S f)]
      congr 1
      funext c'
      simp only [restr_apply, projD_apply]
      by_cases hc' : c' ∈ Sbs
      · rw [if_pos hc', if_pos hc', if_pos (hSR hc')]
      · rw [if_neg hc', if_neg hc']
    simp only [hF, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply, hΓf]
    by_cases hc : c ∈ R
    · rw [restr_apply, if_pos hc, restr_apply Rᶜ, if_neg (hdis c hc), smul_zero, add_zero]
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [zsumU_apply hG hD Sbs _ (cm_mem_of_retained hc), restr_apply, if_pos hc, oneSubP_eq, shiftU]
    · have hcS : c ∉ Sbs := fun h => hc (hSR h)
      have h0 : Γs (projD hG S f) c = 0 := by
        rw [← hΓl, ContinuousLinearMap.comp_apply, restr_apply, if_neg hcS]
      rw [restr_apply, if_neg hc, restr_apply Rᶜ, if_pos (show c ∈ Rᶜ from hc), h0, oneSubP_eq, if_neg hcS, sub_zero, zero_add, zero_add,
        add_smul, one_smul]
  rw [hA] at j1 j2
  have h := restrict_inverse hG Sbs Γs hΓl hΓr hπ hx _ j1 j2
  have hS0 : (Inv + (((x : ℝ) : ℂ) + 1)⁻¹ • restrBonds Rᶜ).comp (restrBonds Sbs) = Inv.comp (restrBonds Sbs) := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      restr_comp_disj Rᶜ Sbs (fun c hc hcS => hc (hSR hcS))]
    exact (congrArg (Inv.comp (restrBonds Sbs) + ·) (smul_zero (((x : ℝ) : ℂ) + 1)⁻¹)).trans (add_zero _)
  rw [hS0] at h
  exact h

end WalkFamilies
end CoreLean

end
