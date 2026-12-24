module

public import CoreLean.UnitInverseIV4

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the local operator of the parametrix at the admissible pairs

BALABAN_CORE.tex, l. 10768. At a pair admissible on `□̃^{K_Γ}` the local operator of `lem:parametrix-walks` for the
family `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)` on `S'_□` is the block form `FAU` (`Fpar_eq_FAU`, from `FA_eq_split` and `FA_decomp`,
the series `Σ_{I_□}𝒦_ι` converging by `trunc_summable` and satisfying `1_SΣ𝒦_ι = Σ𝒦_ι = Σ𝒦_ι1_S`). At the pairs where
(i) gives the inverse `Γ^U_□` of `F'_□`, the block form has the inverse `Γ^U_□ + (x + 1)^{-1}1_{S'_□ \ S}` with the
entries of (i) (`FAU_inv`). The products of `lem:parametrix-walks`(ii) are continuous in `x` when the local inverses
are (`foldr_continuousOn`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

/-- **`1_SΣ𝒦_ι = Σ𝒦_ι = Σ𝒦_ι1_S`** for a summable series of terms with this property. -/
lemma tsum_restr {ι : Type*} {K : ι → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)} (T : Set (LBond S))
    (hKT : ∀ i, (restrBonds T).comp (K i) = K i ∧ (K i).comp (restrBonds T) = K i) (hs : Summable K) :
    (restrBonds T).comp (∑' i, K i) = ∑' i, K i ∧ (∑' i, K i).comp (restrBonds T) = ∑' i, K i := by
  constructor
  · have h := ((ContinuousLinearMap.compL ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ)
      (LBond S → Matrix (Fin N) (Fin N) ℂ) (LBond S → Matrix (Fin N) (Fin N) ℂ)) (restrBonds T)).map_tsum hs
    simp only [ContinuousLinearMap.compL_apply] at h
    rw [h]
    exact tsum_congr fun i => (hKT i).1
  · have h := ((ContinuousLinearMap.compL ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ)
      (LBond S → Matrix (Fin N) (Fin N) ℂ) (LBond S → Matrix (Fin N) (Fin N) ℂ)).flip (restrBonds T)).map_tsum hs
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at h
    rw [h]
    exact tsum_congr fun i => (hKT i).2

/-- **The local operator of the parametrix is the block form** at a pair admissible on `□̃^{K_Γ}`, `□ ∈ 𝒟`, on a set
`T` of bonds with the first ends in `□̃⁰`. -/
theorem Fpar_eq_FAU (hΩ : ∀ c : LBond S, S.ef (cm c) ∈ ΩD) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {CU δU : ℝ} (hδU : 0 ≤ δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K) (Sbs : Set (LBond S))
    (hKS : ∀ ι Φ, (restrBonds Sbs).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrBonds Sbs) = K ι Φ)
    {KΓ : ℕ} (h32 : 32 * S.L ≤ KΓ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (T : Set (LBond S)) (hT : ∀ c ∈ T, cm c ∈ enl q 0) (x : ℝ) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 (enl q KΓ) Φ) :
    (restrBonds T).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
        ∑' ι : ↥{ι : I ⊕ DCube hD | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl q KΓ},
          termA hG hD K Sbs ι.1 Φ).comp (restrBonds T)) =
      FSqG hG {c | c ∈ Sbs ∧ c ∈ T} (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x +
        (((x : ℝ) : ℂ) + 1) • restrBonds {c | c ∈ T ∧ c ∉ Sbs} := by
  have hsum := trunc_summable hRM hδU hK {ι | (ω ι).X ⊆ enl q KΓ} (enl q KΓ) (fun ι h => h) Φ hΦ
  rw [FA_eq_split hG hD hsepR K ω Sbs h32 hq T hT _ Φ hsum]
  exact FA_decomp hG hD hΩ Sbs T _ (tsum_restr Sbs (fun t => hKS t.1 Φ) hsum) x

/-- **The inverse of the block form** at a pair where `Γ^U_□` inverts `F'_□` on `S_□ = S ∩ T_□` (or `S_□ = ∅`),
with the entries of (i), for `x ≥ 0` and `C ≥ 1`. -/
theorem FAU_inv {I : Type} (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) (T : Cube S hM hR → Set (LBond S)) {x : ℝ} (hx : 0 ≤ x)
    {Cent θ : ℝ} (hCent : 1 ≤ Cent) (q : Cube S hM hR) (Φ : Quad S N)
    (hpair : {c | c ∈ Sbs ∧ c ∈ T q}.Nonempty →
      let Sq := {c | c ∈ Sbs ∧ c ∈ T q}
      let F' := FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
      F'.comp (gamOf Sq F') = restrBonds Sq ∧ (gamOf Sq F').comp F' = restrBonds Sq ∧
        gamOf Sq F' = (gamOf Sq F').comp (restrBonds Sq) ∧ gamOf Sq F' = (restrBonds Sq).comp (gamOf Sq F') ∧
        ∀ c c' Z, ‖entry (gamOf Sq F') c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖) :
    ∃ Γ₀ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
      (FAU hG hD K ω KΓ Sbs T x q Φ).comp Γ₀ = restrBonds (T q) ∧
      Γ₀.comp (FAU hG hD K ω KΓ Sbs T x q Φ) = restrBonds (T q) ∧
      Γ₀.comp (restrBonds (T q)) = Γ₀ ∧ (restrBonds (T q)).comp Γ₀ = Γ₀ ∧
      ∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  set A := {c | c ∈ Sbs ∧ c ∈ T q} with hAdef
  set B := {c | c ∈ T q ∧ c ∉ Sbs} with hBdef
  have hAB : ∀ c, c ∈ A → c ∉ B := fun c hA hB => hB.2 hA.1
  have hU : A ∪ B = T q := by
    ext c
    simp only [hAdef, hBdef, Set.mem_union, Set.mem_setOf_eq]
    by_cases hc : c ∈ Sbs <;> tauto
  have hs : ((x : ℝ) : ℂ) + 1 ≠ 0 := by
    have e : ((x : ℝ) : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast (by linarith : x + 1 ≠ 0)
  have hsC : ‖(((x : ℝ) : ℂ) + 1)⁻¹‖ ≤ Cent := (norm_inv_succ_le hx).trans hCent
  set F' := FSqG hG A (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x with hF'
  obtain ⟨hFl, hFr⟩ := fsq_restr hG A (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
  have hinvA : ∃ Γ₀ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
      F'.comp Γ₀ = restrBonds A ∧ Γ₀.comp F' = restrBonds A ∧ Γ₀.comp (restrBonds A) = Γ₀ ∧
        (restrBonds A).comp Γ₀ = Γ₀ ∧
        ∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
    by_cases hne : A.Nonempty
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hpair hne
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
  obtain ⟨j1, j2, j3, j4⟩ := FA_inverse A B hAB F' Γ₀ hFl hFr i1 i2 i3 i4 _ hs
  rw [hU] at j1 j2 j3 j4
  exact ⟨_, j1, j2, j3, j4, FA_inverse_entry A B hAB Γ₀ i4 _ hsC i5⟩

/-- **The products `C_□Θ_{κ₁}⋯Θ_{κ_m}` are continuous in `x`** when `C_□` and `Θ_κ` are. -/
lemma foldr_continuousOn {K : Type*} {s : Set ℝ}
    (Θ : ℝ → K → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hΘ : ∀ k, ContinuousOn (fun x => Θ x k) s) (l : List K) :
    ContinuousOn (fun x => l.foldr (fun k T => (Θ x k).comp T)
      (ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ))) s := by
  induction l with
  | nil => exact continuousOn_const
  | cons k l ih => exact (hΘ k).clm_comp ih

end WalkFamilies
end CoreLean

end
