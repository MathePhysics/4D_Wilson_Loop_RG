module

public import CoreLean.UnitInverseIV3

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the families of the local inverses of the parametrix

BALABAN_CORE.tex, l. 10768. On `S'_□` the local operator of the parametrix is `F''_□ = F'_{S_□} + (x + 1)1_{S'_□ \ S}`,
`S_□ = S ∩ S'_□` (`FA_decomp`). We define it in this block form (`FAU`) at every pair, invert it at the pairs
admissible for `𝔔'_Γ` by `Γ^U_□ + (x + 1)^{-1}1_{S'_□ \ S}` (`FA_inverse`), and obtain the families of
`lem:parametrix-walks`(c) from `gamU_family` (`unit_inverse_par`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

/-- `1_T1_A = 1_A = 1_A1_T` for `A ⊆ T`. -/
lemma restr_comp_of_sub {A T : Set (LBond S)} (h : A ⊆ T) :
    (restrBonds (N := N) T).comp (restrBonds A) = restrBonds A ∧
      (restrBonds (N := N) A).comp (restrBonds T) = restrBonds A := by
  rw [restr_comp, restr_comp]
  constructor
  · congr 1
    ext c
    exact ⟨fun hc => hc.2, fun hc => ⟨h hc, hc⟩⟩
  · congr 1
    ext c
    exact ⟨fun hc => hc.1, fun hc => ⟨hc, h hc⟩⟩

/-- **The local operator of the parametrix in block form**: `F'_{S ∩ T_□} + (x + 1)1_{T_□ \ S}`. -/
def FAU {I : Type} (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) (T : Cube S hM hR → Set (LBond S)) (x : ℝ)
    (q : Cube S hM hR) (Φ : Quad S N) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  FSqG hG {c | c ∈ Sbs ∧ c ∈ T q} (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x +
    (((x : ℝ) : ℂ) + 1) • restrBonds {c | c ∈ T q ∧ c ∉ Sbs}

/-- `‖(x + 1)^{-1}‖ ≤ 1` for `x ≥ 0`. -/
lemma norm_inv_succ_le {x : ℝ} (hx : 0 ≤ x) : ‖(((x : ℝ) : ℂ) + 1)⁻¹‖ ≤ 1 := by
  have e : ((x : ℝ) : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- **The families of the local inverses of the parametrix** (`lem:parametrix-walks`(c)): `a_□Γ''_□b_□`,
`Γ''_□ = gamU 𝔔'_Γ R_W S'_□ F''_□`, with the walks `((□, R_W))` form families on `𝔔'_Γ` with `(8C, 0, θ)`, from the
inverses of (i) at the pairs admissible for `𝔔'_Γ` (`C ≥ 1`, `x ≥ 0`). -/
theorem unit_inverse_par (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    (h𝔔' : IsLocalDomains G 𝔔') (hadm : ∀ Y Φ, Admissible hD RW 𝔔' Y Φ → Admissible hD RW 𝔔 Y Φ)
    {CU δU : ℝ} (hδU : 0 ≤ δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K) {KΓ : ℕ} (hKW : KΓ ≤ RW + 9)
    (Sbs : Set (LBond S)) (T : Cube S hM hR → Set (LBond S)) (hTR : ∀ q, T q ⊆ retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hT0 : ∀ q c, c ∈ T q → cm c ∈ enl q 0) {x : ℝ} (hx : 0 ≤ x) {Cent θ : ℝ} (hCent : 1 ≤ Cent) (hθ : 0 ≤ θ)
    (hpair : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → {c | c ∈ Sbs ∧ c ∈ T q}.Nonempty →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      let Sq := {c | c ∈ Sbs ∧ c ∈ T q}
      let F' := FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
      F'.comp (gamOf Sq F') = restrBonds Sq ∧ (gamOf Sq F').comp F' = restrBonds Sq ∧
        gamOf Sq F' = (gamOf Sq F').comp (restrBonds Sq) ∧ gamOf Sq F' = (restrBonds Sq).comp (gamOf Sq F') ∧
        ∀ c c' Z, ‖entry (gamOf Sq F') c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (a b' : Cube S hM hR → LBond S → ℝ) (ha : ∀ q c, |a q c| ≤ 1) (hb : ∀ q c, |b' q c| ≤ 1)
    (ω₁ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, RW)]) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔' (8 * Cent) 0 θ ω₁ (fun _ => 8 * Cent)
      (fun q Φ => (hMul (a q.1)).comp ((gamU (hD := hD) (RW := RW) 𝔔' RW T
        (FAU hG hD K ω KΓ Sbs T x) q.1 Φ).comp (hMul (b' q.1)))) := by
  have hsub : ∀ q : Cube S hM hR, enl q KΓ ⊆ enl q (RW + 9) := fun q => enl_mono q hKW
  have hAT : ∀ q, {c | c ∈ Sbs ∧ c ∈ T q} ⊆ T q := fun q c hc => hc.2
  have hBT : ∀ q, {c | c ∈ T q ∧ c ∉ Sbs} ⊆ T q := fun q c hc => hc.1
  have hAB : ∀ q c, c ∈ {c | c ∈ Sbs ∧ c ∈ T q} → c ∉ {c | c ∈ T q ∧ c ∉ Sbs} := fun q c hA hB => hB.2 hA.1
  have hU : ∀ q, {c | c ∈ Sbs ∧ c ∈ T q} ∪ {c | c ∈ T q ∧ c ∉ Sbs} = T q := fun q => by
    ext c
    simp only [Set.mem_union, Set.mem_setOf_eq]
    by_cases hc : c ∈ Sbs <;> tauto
  have hs : ((x : ℝ) : ℂ) + 1 ≠ 0 := by
    have e : ((x : ℝ) : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast (by linarith : x + 1 ≠ 0)
  have hsC : ‖(((x : ℝ) : ℂ) + 1)⁻¹‖ ≤ Cent := (norm_inv_succ_le hx).trans hCent
  refine gamU_family (hD := hD) (RW := RW) G 𝔔' h𝔔' hRM T hTR hT0 _ (by linarith) hθ (fun q Φ => ?_)
    (fun q Φ => ?_) (fun q Φ hq hΦ => ?_) (fun q Φ Φ' h => ?_) (fun q U v W _ _ φ hq hv hΦ => ?_)
    (fun q Φ u hq hu hΦ hΦu f => ?_) a b' ha hb ω₁ hω₁
  · -- `1_{T_□}F''_□ = F''_□`
    simp only [FAU, FSqG]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
      (restr_comp_of_sub (hAT q)).1, (restr_comp_of_sub (hBT q)).1]
  · -- `F''_□1_{T_□} = F''_□`
    simp only [FAU, FSqG]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, (restr_comp_of_sub (hAT q)).2, (restr_comp_of_sub (hBT q)).2]
  · -- the inverse `Γ^U_□ + (x + 1)^{-1}1_{T_□ \ S}`
    set A := {c | c ∈ Sbs ∧ c ∈ T q} with hAdef
    set B := {c | c ∈ T q ∧ c ∉ Sbs} with hBdef
    set F' := FSqG hG A (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x with hF'
    obtain ⟨hFl, hFr⟩ := fsq_restr hG A (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
    have hinvA : ∃ Γ₀ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
        F'.comp Γ₀ = restrBonds A ∧ Γ₀.comp F' = restrBonds A ∧ Γ₀.comp (restrBonds A) = Γ₀ ∧
          (restrBonds A).comp Γ₀ = Γ₀ ∧
          ∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
      by_cases hne : A.Nonempty
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hpair q Φ hq hne hΦ
        exact ⟨_, h1, h2, h3.symm, h4.symm, h5⟩
      · have h0 := restr_of_not_nonempty (N := N) hne
        refine ⟨0, ?_, ?_, ?_, ?_, fun c c' Z => ?_⟩
        · rw [h0, ContinuousLinearMap.comp_zero]
        · rw [h0, ContinuousLinearMap.zero_comp]
        · rw [ContinuousLinearMap.zero_comp]
        · rw [ContinuousLinearMap.comp_zero]
        · have e : entry (0 : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
              c c' Z = 0 := rfl
          rw [e, norm_zero]
          exact mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (norm_nonneg _)
    obtain ⟨Γ₀, i1, i2, i3, i4, i5⟩ := hinvA
    obtain ⟨j1, j2, j3, j4⟩ := FA_inverse A B (hAB q) F' Γ₀ hFl hFr i1 i2 i3 i4 _ hs
    rw [hU q] at j1 j2 j3 j4
    exact ⟨_, j1, j2, j3, j4, FA_inverse_entry A B (hAB q) Γ₀ i4 _ hsC i5⟩
  · -- locality
    simp only [FAU]
    rw [fsq_local hG hK (enl q KΓ) _ x Φ Φ' (h.mono (hsub q))]
  · -- holomorphy
    exact (fsq_analytic hG hRM hδU hK h𝔔 (enl q KΓ) _ x U v φ hv ((hadm _ _ hΦ).mono (hsub q))).add
      analyticAt_const
  · -- covariance
    simp only [FAU, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    rw [fsq_cov hG hRM hδU hK (enl q KΓ) _ x Φ u hu ((hadm _ _ hΦ).mono (hsub q))
      ((hadm _ _ hΦu).mono (hsub q)) f, restr_act, ← actL_apply, ← actL_apply, ← actL_apply, map_add, map_smul]

end WalkFamilies
end CoreLean

end
