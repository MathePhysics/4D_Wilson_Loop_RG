module

public import CoreLean.UnitInverseIV5
public import CoreLean.BlockInverseIV
public import CoreLean.PresLieInv

@[expose] public section

/-! # `lem:unit-inverse-walks`(iii), (iv): `lem:parametrix-walks` for the family `𝒜`

BALABAN_CORE.tex, l. 10766–10768, on the torus. `lem:parametrix-walks` is applied with the local domains `𝔔'_Γ`, all
the bonds of the layers, `q = 0`, `δ = δ_U`, the family `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)` (`termA_family`), the sets
`S'_□` (`SsqU`) and `I_□ = {X ⊂ □̃^{K_Γ}}`, the functions `h̄_□`, and the local inverses `Γ''_□ = gamU 𝔔'_Γ R_W S'_□
F''_□` (`ΓparU`), whose families (c) are `unit_inverse_par`. The three parts are taken from `parametrix_i_core`,
`parametrix_ii_core`, `parametrix_iii_core`, so that the walks and the numbers of the family of (ii) are chosen before
`x` (core l. 9735: the family is the one the proof forms, whose numbers do not depend on `x`); its terms are continuous
in `x` (`gamOf_continuousOn`, `foldr_continuousOn`). At every pair admissible on the torus at which `𝒜` is an
expansion of `𝒜op`, the family is an expansion of the inverse of `x + 𝒜op` (`unit_inverse_par_walks`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}

/-- `S'_□`: the bonds with the first end in `□̃⁰` for `□ ∈ 𝒟`, and `∅` for the other cubes. -/
def SsqU (q : Cube S hM hR) : Set (LBond S) :=
  if (toDomainsDirichlet S hM hR hD).InD q then sBonds (sq0 (ΩD := ΩD) q) else ∅

lemma SsqU_sub (q : Cube S hM hR) : SsqU hD q ⊆ retainedLayerBonds S ΩD := by
  intro c hc
  unfold SsqU at hc
  split_ifs at hc with hq
  · exact (mem_sBonds_sq0 hc).1
  · exact absurd hc (Set.notMem_empty c)

lemma SsqU_mem (q : Cube S hM hR) (c : LBond S) (hc : c ∈ SsqU hD q) :
    (toDomainsDirichlet S hM hR hD).InD q ∧ cm c ∈ enl q 0 := by
  unfold SsqU at hc
  split_ifs at hc with hq
  · exact ⟨hq, (mem_sBonds_sq0 hc).2⟩
  · exact absurd hc (Set.notMem_empty c)

lemma mem_SsqU {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {c : LBond S}
    (hcD : c ∈ retainedLayerBonds S ΩD) (hc : cm c ∈ enl q 0) : c ∈ SsqU hD q := by
  unfold SsqU
  rw [if_pos hq]
  exact ⟨hcD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩

/-- `1_TF''_□ = F''_□ = F''_□1_T` for the block form on `T_□`. -/
lemma FAU_restr {I : Type} (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) (T : Cube S hM hR → Set (LBond S)) (x : ℝ)
    (q : Cube S hM hR) (Φ : Quad S N) :
    (restrBonds (T q)).comp (FAU hG hD K ω KΓ Sbs T x q Φ) = FAU hG hD K ω KΓ Sbs T x q Φ ∧
      (FAU hG hD K ω KΓ Sbs T x q Φ).comp (restrBonds (T q)) = FAU hG hD K ω KΓ Sbs T x q Φ := by
  have hAT : {c | c ∈ Sbs ∧ c ∈ T q} ⊆ T q := fun c hc => hc.2
  have hBT : {c | c ∈ T q ∧ c ∉ Sbs} ⊆ T q := fun c hc => hc.1
  constructor
  · simp only [FAU, FSqG]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
      (restr_comp_of_sub hAT).1, (restr_comp_of_sub hBT).1]
  · simp only [FAU, FSqG]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, (restr_comp_of_sub hAT).2, (restr_comp_of_sub hBT).2]

/-- **`F''_□` is continuous in `x`.** -/
lemma FAU_continuous {I : Type} (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) (T : Cube S hM hR → Set (LBond S))
    (q : Cube S hM hR) (Φ : Quad S N) : Continuous fun x : ℝ => FAU hG hD K ω KΓ Sbs T x q Φ :=
  (fsq_continuous hG _ _).add ((Complex.continuous_ofReal.add continuous_const).smul continuous_const)

omit [NeZero N] in
/-- `x ↦ AΓ(x)B` is continuous where `Γ` is. -/
lemma contOn_sandwich {s : Set ℝ}
    (A B : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    {Γ : ℝ → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (h : ContinuousOn Γ s) : ContinuousOn (fun x => A.comp ((Γ x).comp B)) s :=
  continuousOn_const.clm_comp (h.clm_comp continuousOn_const)

/-- The one-cube walks `((□, R_W))` of the local inverses of `lem:parametrix-walks`. -/
abbrev uipW1 (RW : ℕ) : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW :=
  fun sq => walk1 hD RW sq.1 sq.2 RW le_rfl

/-- The walks of the error terms of `lem:parametrix-walks` for `𝒜 = 𝒦 ⊕ 1` with the sets `I_□ = {ι | X(ω_ι) ⊆ □^{K_Γ}}`. -/
abbrev uipWT {I : Type} (ω : I → RWalk hD RW) (KΓ : ℕ) :
    ErrIdx (Sum.elim ω (walkZ hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW → RWalk hD RW :=
  errW (Sum.elim ω (walkZ hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW (uipW1 hD RW) (fun _ => rfl)

/-- The indices of the parametrix family: a cube and a chain of linked error terms. -/
abbrev uipIdx {I : Type} (ω : I → RWalk hD RW) (KΓ : ℕ) : Type := ParIdx (uipW1 hD RW) (uipWT hD ω KΓ)

/-- The walks of the parametrix family. -/
abbrev uipW {I : Type} (ω : I → RWalk hD RW) (KΓ : ℕ) : uipIdx hD ω KΓ → RWalk hD RW :=
  parWalk (uipW1 hD RW) (uipWT hD ω KΓ)

/-- **The terms of the parametrix family**: `h̄_□ Γ''_□(x) h̄_□` followed by the products of the error terms
`errOp(𝒜_κ) Γ''_{□_κ}(x) h̄_{□_κ}` along the chain. -/
abbrev uipK (𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {I : Type}
    (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) :
    ℝ → uipIdx hD ω KΓ → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  fun x w Φ =>
    ((hMul (fun c => hWDir S hM hR hD w.1.1.1 (cm c))).comp
      ((gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) w.1.1.1 Φ).comp
        (hMul (fun c => hWDir S hM hR hD w.1.1.1 (cm c))))).comp
      (w.1.2.foldr (fun (k : ErrIdx (Sum.elim ω (walkZ hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW) T =>
        ((errOp (termA hG hD K Sbs k.1.1 Φ) (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c)) (SsqU hD k.1.2.1.1)
            k.1.2.2).comp
          ((gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ).comp
            (hMul (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c))))).comp T) (ContinuousLinearMap.id ℂ _))

/-- The terms of the parametrix family restricted to the bonds of `Sbs` on both sides. -/
abbrev uipKR (𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {I : Type}
    (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) :
    ℝ → uipIdx hD ω KΓ → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  fun x j Φ => (restrBonds Sbs).comp ((uipK hG hD 𝔔' K ω KΓ Sbs x j Φ).comp (restrBonds Sbs))

/-- **`lem:unit-inverse-walks`(iii), (iv) for the family `𝒜` on all the bonds**: a family on `𝔔'_Γ` with
`(8C(1 + c₁(¼, θ/4)), 0, θ/8)` whose walks and numbers do not depend on `x ∈ X`, whose terms are continuous in `x`,
and which at every pair admissible on the torus where `𝒜` is an expansion of `𝒜op` is an expansion of the inverse
of `x + 𝒜op` on the retained bonds of `Ω_D`. -/
theorem unit_inverse_par_walks (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    (h𝔔' : IsLocalDomains G 𝔔') (h𝔔sub : ∀ q r, 𝔔' q r ⊆ 𝔔 q r)
    {CU δU : ℝ} (hδU : 0 < δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K) (Sbs : Set (LBond S))
    (hKS : ∀ ι Φ, (restrBonds Sbs).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrBonds Sbs) = K ι Φ)
    {KΓ : ℕ} (h32 : 32 * S.L ≤ KΓ) (hKW : KΓ ≤ RW + 9) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlongK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q → ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ,
      Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c', cm c ∈ enl q 0 → cm c' ∈ enl q 0 → c ∈ Sbs → c' ∈ Sbs → ∀ Z,
        ‖entry (K ι Φ) c c' Z‖ ≤ b ι * τ * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    (X : Set ℝ) (hX : ∀ x ∈ X, 0 ≤ x) {Cent θ : ℝ} (hCent : 1 ≤ Cent) (hθ : 0 < θ) (hθδ : θ ≤ δU / 2)
    (hθ1 : θ ≤ 1)
    (hpair : ∀ x ∈ X, ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → {c | c ∈ Sbs ∧ c ∈ SsqU hD q}.Nonempty →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      let Sq := {c | c ∈ Sbs ∧ c ∈ SsqU hD q}
      let F' := FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
      F'.comp (gamOf Sq F') = restrBonds Sq ∧ (gamOf Sq F').comp F' = restrBonds Sq ∧
        gamOf Sq F' = (gamOf Sq F').comp (restrBonds Sq) ∧ gamOf Sq F' = (restrBonds Sq).comp (gamOf Sq F') ∧
        ∀ c c' Z, ‖entry (gamOf Sq F') c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hMc : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (θ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (θ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ θ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (θ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
        ((δU * (S.L : ℝ) ^ S.mM)⁻¹ + τ)) ≤ 1 / 2) :
    let ω' := uipW hD ω KΓ
    let K' := uipK hG hD 𝔔' K ω KΓ Sbs
    ∃ b' : uipIdx hD ω KΓ → ℝ,
      (∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔' (8 * Cent * (1 + (S.toContSeq).c1 (1 / 4) (θ / 4))) 0
        (θ / 8) ω' b' (K' x)) ∧
      (∀ j Φ, ContinuousOn (fun x => K' x j Φ) X) ∧
      ((∀ ι Φ, PresLie G (K ι Φ)) → ∀ x ∈ X, ∀ j Φ, PresLie G (K' x j Φ)) ∧
      ∀ x ∈ X, ∀ Φ, Admissible hD RW 𝔔' Set.univ Φ →
        ∀ Aop : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
          IsWalkExpansion (termA hG hD K Sbs) Φ Aop →
          ∃ Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
            ((restrBonds (retainedLayerBonds S ΩD)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ + Aop).comp
              (restrBonds (retainedLayerBonds S ΩD)))).comp Inv = restrBonds (retainedLayerBonds S ΩD) ∧
            Inv.comp ((restrBonds (retainedLayerBonds S ΩD)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ + Aop).comp
              (restrBonds (retainedLayerBonds S ΩD)))) = restrBonds (retainedLayerBonds S ΩD) ∧
            Inv = (restrBonds (retainedLayerBonds S ΩD)).comp (Inv.comp (restrBonds (retainedLayerBonds S ΩD))) ∧
            IsWalkExpansion (K' x) Φ Inv := by
  intro ωP KP
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  have hadm : ∀ Y Φ, Admissible hD RW 𝔔' Y Φ → Admissible hD RW 𝔔 Y Φ :=
    fun Y Φ h q r hq hr hsub => h𝔔sub q r (h q r hq hr hsub)
  -- (a) the family `𝒜`
  have hA := (termA_family hG hD hRM hδU.le hK Sbs).mono h𝔔sub
  have hAent := fun ι Φ hΦ c c' Z => entry_le_of_family hRM hA ι Φ hΦ c c' Z
  -- the sets `S'_□` and the functions `h̄_□`
  let hbar : Cube S hM hR → LBond S → ℝ := fun sq c => hWDir S hM hR hD sq (cm c)
  have hbar01 : ∀ sq c, 0 ≤ hbar sq c ∧ hbar sq c ≤ 1 ∧
      (c ∈ retainedLayerBonds S ΩD → c ∉ SsqU hD sq → hbar sq c = 0) := fun sq c => by
    have h := (toDomainsDirichlet S hM hR hD).pu_mem sq (WalkBridge.lift S (cm c))
    have h' : 0 ≤ hWDir S hM hR hD sq (cm c) ∧ hWDir S hM hR hD sq (cm c) ≤ 1 := h
    refine ⟨h'.1, h'.2, fun hcD hc => ?_⟩
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD sq
    · exact hWDir_zero_of_not_mem0 hD (fun h0 => hc (mem_SsqU hD hq hcD h0))
    · exact CoreLean.WalkFamilies.hWDir_eq_zero hD hq _
  have hsum : ∀ c ∈ retainedLayerBonds S ΩD, ∑ sq ∈ Finset.univ.filter
      (fun sq => (toDomainsDirichlet S hM hR hD).InD sq), hbar sq c ^ 2 = 1 := fun c hc => by
    rw [Finset.sum_filter_of_ne (fun sq _ h => by
      by_contra hq
      exact h (by simp only [hbar, CoreLean.WalkFamilies.hWDir_eq_zero hD hq]; ring))]
    exact hWDir_sum S hM hR hD (cm_mem_of_retained hc)
  have hsum' : ∀ c ∈ retainedLayerBonds S ΩD, ∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      hbar d.1 c ^ 2 = 1 := fun c hc =>
    (Finset.sum_subtype (Finset.univ.filter fun sq => (toDomainsDirichlet S hM hR hD).InD sq)
      (fun sq => by simp) (fun sq => hbar sq c ^ 2)).symm.trans (hsum c hc)
  have hLip : ∀ sq c c', |hbar sq c - hbar sq c'| ≤
      (Cpu S.L * (S.L : ℝ) ^ 2) * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM :=
    fun sq c c' => hWDir_lip_all hD sq c c'
  have hCh : 1 ≤ Cpu S.L * (S.L : ℝ) ^ 2 := by
    have h3 := three_le_Cpu S.L
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.Lpos)
    nlinarith
  -- (b) the terms outside `I_□`
  have hEent : ∀ sq ι, ι ∉ (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) sq → ∀ Φ,
      Admissible hD RW 𝔔' (Sum.elim ω (walkZ hD RW) ι).X Φ → ∀ c c' Z,
      ‖entry ((restrBonds (SsqU hD sq)).comp ((termA hG hD K Sbs ι Φ).comp (restrBonds (SsqU hD sq)))) c c' Z‖ ≤
        τ * Sum.elim (fun ι => 1 * Real.sqrt N * b ι) (fun _ => 1 + Real.sqrt N) ι *
          vectorBlockSpacing S (cm c) ^ (0 : ℤ) *
          Real.exp (-(δU / 2 * (Sum.elim ω (walkZ hD RW) ι).dist (cm c) (cm c'))) * ‖Z‖ :=
    fun sq ι hι Φ hΦ c c' Z => termA_long hG hD hsepR (hK.mono h𝔔sub) Sbs hKS h32 (SsqU hD)
      (fun q c hc => SsqU_mem hD q c hc) hτ
      (fun q ι hι Φ hΦ c hc c' hc' hcS hc'S Z => hlongK q (SsqU_mem hD q c hc).1 ι hι Φ (hadm _ _ hΦ) c c'
        (SsqU_mem hD q c hc).2 (SsqU_mem hD q c' hc').2 hcS hc'S Z) sq ι hι Φ hΦ c c' Z
  -- the walks `((□, R_W))` and the conditions on `M`
  let ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW :=
    fun sq => walk1 hD RW sq.1 sq.2 RW le_rfl
  have hω₁ : ∀ sq, (ω₁ sq).cubes = [(sq.1, RW)] := fun sq => rfl
  have hfirst₁ : ∀ sq, (ω₁ sq).first = (sq.1, RW) := fun sq => first_of_single _ (hω₁ sq)
  have hr1 : (S.toContSeq).r1 (1 / 4) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 0 (by norm_num)).1
    simp only [pow_zero, div_one] at h
    exact h
  have hp : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ θ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 0 (by norm_num)).2.2
    simp only [pow_zero, div_one] at h
    exact h
  have e4 : θ / 2 ^ 2 = θ / 4 := by norm_num
  have hr14 : (S.toContSeq).r1 (1 / 4) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 2 (by norm_num)).1
    rw [e4] at h
    exact h
  have hr24 : (S.toContSeq).r1 (1 / 2) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 2 (by norm_num)).2.1
    rw [e4] at h
    exact h
  -- `lem:parametrix-walks`(i), (ii): the walks and the numbers, before `x`
  obtain ⟨bΘ, hΘall⟩ := parametrix_i_core hsep 𝔔' 0 δU θ (1 * Real.sqrt N * CU + (1 + Real.sqrt N))
    (8 * Cent) τ (Cpu S.L * (S.L : ℝ) ^ 2) RW hδU hθ hθδ hτ hCh le_rfl (Sum.elim ω (walkZ hD RW))
    (Sum.elim (fun ι => 1 * Real.sqrt N * b ι) fun _ => 1 + Real.sqrt N) (termA hG hD K Sbs) hA hAent (SsqU hD)
    (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) hbar
    (fun sq c => ⟨(hbar01 sq c).1, (hbar01 sq c).2.1⟩) hLip hEent ω₁ hω₁ (fun _ => 8 * Cent) hr1 hp
  let ωΘ := errW (Sum.elim ω (walkZ hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW ω₁ hω₁
  have hθΘ0 : 0 ≤ 8 * (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
      (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
      ((δU * (S.L : ℝ) ^ S.mM)⁻¹ + τ) := by
    have h1 := c1_nonneg (S := S) (1 / 4) θ
    have h2 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
    have h3 : 0 ≤ (δU * (S.L : ℝ) ^ S.mM)⁻¹ := by positivity
    have hCU : 0 ≤ CU := by simpa using hK.majorant (Classical.arbitrary _) 0 ∅ (by simp)
    have h4 : 0 ≤ Cpu S.L * (S.L : ℝ) ^ 2 := by linarith
    positivity
  obtain ⟨bP, hPall⟩ := parametrix_ii_core hsep 𝔔' 0 θ (8 * Cent) _ hθ hθ1 (by linarith) hθΘ0 ω₁
    (fun _ => 8 * Cent) ωΘ bΘ hr14 hr24 hsmall
  -- the local inverses `Γ''_□(x)` and their families (c)
  let Γx := fun x => gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x)
  have hΓx : ∀ x, Γx x = gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) :=
    fun _ => rfl
  have ha : ∀ q c, |hbar q c| ≤ 1 := fun q c => by
    rw [abs_of_nonneg (hbar01 q c).1]
    exact (hbar01 q c).2.1
  have hone : ∀ (q : Cube S hM hR) (c : LBond S), |(fun _ _ => (1 : ℝ)) q c| ≤ 1 := fun q c => by simp
  have fam1 : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔' (8 * Cent) 0 θ ω₁ (fun _ => 8 * Cent)
      (fun sq Φ => (hMul (hbar sq.1)).comp ((Γx x sq.1 Φ).comp (hMul (hbar sq.1)))) := fun x hx => by
    have h := unit_inverse_par hG hD hRM h𝔔 h𝔔' hadm hδU.le hK hKW Sbs (SsqU hD)
      (fun _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
      (fun q c hc => (SsqU_mem hD q c hc).2) (hX x hx) hCent hθ.le (hpair x hx) hbar hbar ha ha ω₁ hω₁
    rw [← hΓx x] at h
    exact h
  have fam2 : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔' (8 * Cent) 0 θ ω₁ (fun _ => 8 * Cent)
      (fun sq Φ => (Γx x sq.1 Φ).comp (hMul (hbar sq.1))) := fun x hx => by
    have h := unit_inverse_par hG hD hRM h𝔔 h𝔔' hadm hδU.le hK hKW Sbs (SsqU hD)
      (fun _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
      (fun q c hc => (SsqU_mem hD q c hc).2) (hX x hx) hCent hθ.le (hpair x hx) (fun _ _ => (1 : ℝ)) hbar hone
      ha ω₁ hω₁
    rw [← hΓx x] at h
    have e : (fun (sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}) (Φ : Quad S N) =>
        (hMul (fun _ => (1 : ℝ))).comp ((Γx x sq.1 Φ).comp (hMul (hbar sq.1)))) =
        fun sq Φ => (Γx x sq.1 Φ).comp (hMul (hbar sq.1)) := by
      funext sq Φ
      rw [hMul_one, ContinuousLinearMap.id_comp]
    rw [e] at h
    exact h
  -- the local inverse at an admissible pair
  have hloc : ∀ x ∈ X, ∀ (sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}) Φ,
      Admissible hD RW 𝔔' (enl sq.1 (RW + 9)) Φ →
      ∃ Γ₀ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
        IsUnit (FAU hG hD K ω KΓ Sbs (SsqU hD) x sq.1 Φ + compRestr (SsqU hD sq.1)) ∧ Γx x sq.1 Φ = Γ₀ ∧
        (FAU hG hD K ω KΓ Sbs (SsqU hD) x sq.1 Φ).comp Γ₀ = restrBonds (SsqU hD sq.1) ∧
        Γ₀.comp (FAU hG hD K ω KΓ Sbs (SsqU hD) x sq.1 Φ) = restrBonds (SsqU hD sq.1) ∧
        Γ₀.comp (restrBonds (SsqU hD sq.1)) = Γ₀ := by
    intro x hx sq Φ hΦ
    obtain ⟨Γ₀, i1, i2, i3, i4, -⟩ := FAU_inv hG hD K ω KΓ Sbs (SsqU hD) (hX x hx) hCent sq.1 Φ
      (fun hne => hpair x hx sq.1 Φ sq.2 hne hΦ)
    obtain ⟨hFl, hFr⟩ := FAU_restr hG hD K ω KΓ Sbs (SsqU hD) x sq.1 Φ
    have h := gamOf_eq (SsqU hD sq.1) _ Γ₀ hFl hFr i1 i2 i3 i4
    refine ⟨Γ₀, h.1, ?_, i1, i2, i3⟩
    rw [hΓx x, gamU, if_pos hΦ, h.2]
  -- continuity in `x`
  have hΓc : ∀ (sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}) Φ,
      ContinuousOn (fun x => Γx x sq.1 Φ) X := by
    intro sq Φ
    by_cases hΦ : Admissible hD RW 𝔔' (enl sq.1 (RW + 9)) Φ
    · have e : (fun x => Γx x sq.1 Φ) = fun x => gamOf (SsqU hD sq.1) (FAU hG hD K ω KΓ Sbs (SsqU hD) x sq.1 Φ) := by
        funext x
        rw [hΓx x, gamU, if_pos hΦ]
      rw [e]
      exact gamOf_continuousOn _ (FAU_continuous hG hD K ω KΓ Sbs (SsqU hD) sq.1 Φ)
        fun x hx => (hloc x hx sq Φ hΦ).choose_spec.1
    · have e : (fun x => Γx x sq.1 Φ) = fun _ => 0 := by
        funext x
        rw [hΓx x, gamU, if_neg hΦ]
      rw [e]
      exact continuousOn_const
  -- the family, its continuity, and the expansions
  refine ⟨bP,
    fun x hx => ?_, fun w Φ => ?_, fun hKl x _ w Φ => ?_, fun x hx Φ hΦ Aop hexp => ?_⟩
  · have h := hPall _ (fam1 x hx) _ (hΘall (Γx x) (fam2 x hx))
    exact h.congr_params rfl neg_zero rfl
  · refine ContinuousOn.clm_comp (contOn_sandwich (hMul (hbar w.1.1.1)) (hMul (hbar w.1.1.1)) (hΓc w.1.1 Φ)) ?_
    exact foldr_continuousOn (K := ErrIdx (Sum.elim ω (walkZ hD RW))
      (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW)
      (fun x k => (errOp (termA hG hD K Sbs k.1.1 Φ) (hbar k.1.2.1.1)
      (SsqU hD k.1.2.1.1) k.1.2.2).comp ((Γx x k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))))
      (fun k => contOn_sandwich (errOp (termA hG hD K Sbs k.1.1 Φ) (hbar k.1.2.1.1) (SsqU hD k.1.2.1.1) k.1.2.2)
        (hMul (hbar k.1.2.1.1)) (hΓc k.1.2.1 Φ)) w.1.2
  · -- the terms are operators of data
    have hΓl : ∀ sq Φ', PresLie G (Γx x sq Φ') := fun sq Φ' => by
      rw [hΓx x]
      exact presLie_gamU hG hD 𝔔' RW (SsqU hD)
        (fun q Φ'' => presLie_FAU hG hD hKl ω KΓ Sbs (SsqU hD) x q Φ'') sq Φ'
    refine presLie_comp (presLie_comp (presLie_hMul hG _) (presLie_comp (hΓl _ Φ) (presLie_hMul hG _)))
      (presLie_foldr _ (fun k => ?_) w.1.2)
    exact presLie_comp (presLie_errOp hG (presLie_termA hG hD hKl Sbs _ Φ) _ _ _)
      (presLie_comp (hΓl _ Φ) (presLie_hMul hG _))
  · -- (iii) of `lem:parametrix-walks` at `x`
    have hΓ : ∀ sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
        ((restrBonds (SsqU hD sq.1)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ +
          ∑' ι : ↥((fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) sq.1),
            termA hG hD K Sbs ι.1 Φ).comp (restrBonds (SsqU hD sq.1)))).comp (Γx x sq.1 Φ) =
          restrBonds (SsqU hD sq.1) ∧
        (Γx x sq.1 Φ).comp ((restrBonds (SsqU hD sq.1)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ +
          ∑' ι : ↥((fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) sq.1),
            termA hG hD K Sbs ι.1 Φ).comp (restrBonds (SsqU hD sq.1)))) = restrBonds (SsqU hD sq.1) ∧
        Γx x sq.1 Φ = (Γx x sq.1 Φ).comp (restrBonds (SsqU hD sq.1)) := by
      intro sq
      have hF := Fpar_eq_FAU hG hD hRM hsepR hδU.le hK Sbs hKS h32 sq.2 (SsqU hD sq.1)
        (fun c hc => cm_mem_of_retained (SsqU_sub hD sq.1 hc))
        (fun c hc => (SsqU_mem hD sq.1 c hc).2) x Φ ((hadm _ _ hΦ).mono (Set.subset_univ _))
      obtain ⟨Γ₀, -, hΓ₀, i1, i2, i3⟩ := hloc x hx sq Φ (hΦ.mono (Set.subset_univ _))
      have hF' : (restrBonds (SsqU hD sq.1)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ +
          ∑' ι : ↥((fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) sq.1),
            termA hG hD K Sbs ι.1 Φ).comp (restrBonds (SsqU hD sq.1))) =
          FAU hG hD K ω KΓ Sbs (SsqU hD) x sq.1 Φ := hF
      rw [hF', hΓ₀]
      exact ⟨i1, i2, i3.symm⟩
    obtain ⟨Inv, i1, i2, i3, i4⟩ := parametrix_iii_core hsep 0 δU (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) θ
      (8 * Cent) _ hδU.le hθ (Sum.elim ω (walkZ hD RW))
      (Sum.elim (fun ι => 1 * Real.sqrt N * b ι) fun _ => 1 + Real.sqrt N) (termA hG hD K Sbs) hA RW
      (retainedLayerBonds S ΩD)
      (SsqU hD) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) hbar
      (fun sq => SsqU_sub hD sq) (fun sq c hcD hc => (hbar01 sq c).2.2 hcD hc) hsum' (((x : ℝ) : ℂ)) (Γx x) ω₁ hfirst₁ (fam1 x hx) (fam2 x hx) ωΘ
      (hΘall (Γx x) (fam2 x hx)) hr14 hr24 hsmall Φ Aop hΦ hexp hΓ
    exact ⟨Inv, i1, i2, i3, i4⟩

end WalkFamilies
end CoreLean

end
