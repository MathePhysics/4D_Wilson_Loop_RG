import CoreLean.GridUI1

/-! # The family of `lem:unit-inverse-walks`(iv) under grid maps

The error terms of the parametrix of `(x + Γ_S)^{-1}` are indexed by `(ι, □, kind)` as in the block inverse, with the
family `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)`, the sets `I_□ = {ι | X(ω_ι) ⊆ □̃^{K_Γ}}`, and the walks `(□, R_W)`; the term is
`errOp(𝒜_ι)Γ''_□h̄_□` (`uiErrK`). The grid map carries the indices with walks in `X` onto those with walks in `τ(X)`,
and the terms correspond (`famTransport_uiErr`). The head family `h̄_□Γ''_□h̄_□` on the walks `(□, R_W)` is a family of
one cube (`famTransport_uiHead`), and the family of the parametrix (`uipW`, `uipK`) and its restriction to `S`
(`uipKR`) are carried (`famTransport_uipK`, `famTransport_uipKR`), at every `x`, when the admissibility for the
domains on `□̃^{R_W+9}` passes to the second setting and the series `Σ_{I_□}𝒦_ι` converge at the admissible pairs.
* `errOp_intertwine`, `uiErrK`, `WGrid.uiErrW_X`, `WGrid.famTransport_uiErr`, `WGrid.famTransport_uiHead`,
  `WGrid.famTransport_uipK`, `WGrid.famTransport_uipKR`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The error operators intertwine** when their factors do. -/
lemma errOp_intertwine {S S' : SeqDom} (J : (LBond S → Mat) →ₗ[ℂ] (LBond S' → Mat)) (b : Bool)
    {A : (LBond S → Mat) →L[ℂ] (LBond S → Mat)} {A' : (LBond S' → Mat) →L[ℂ] (LBond S' → Mat)}
    {h : LBond S → ℝ} {h' : LBond S' → ℝ} {T : Set (LBond S)} {T' : Set (LBond S')}
    (hH : ∀ v, hMul h' (J v) = J (hMul h v)) (hR : ∀ v, restrBonds T' (J v) = J (restrBonds T v))
    (hA : ∀ v, A' (J v) = J (A v)) (v : LBond S → Mat) :
    errOp A' h' T' b (J v) = J (errOp A h T b v) := by
  cases b
  · simp only [errOp, Bool.false_eq_true, if_false, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, hH, hA, map_neg, map_sub]
  · simp only [errOp, if_true, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, hR, hA, hH, map_neg]

/-- **The error terms of the parametrix of `(x + Γ_S)^{-1}`** (`uipK`): `errOp(𝒜_ι)Γ''_□h̄_□`. -/
abbrev uiErrK {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {GG : GaugeGroup N} (hG : GG.LieInput)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ}
    (𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {I : Type}
    (K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (ω : I → RWalk hD RW) (KΓ : ℕ)
    (Sbs : Set (LBond S)) (x : ℝ) :
    ErrIdx (Sum.elim ω (walkZ hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW → Quad S N →
      (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  fun k Φ => (errOp (termA hG hD K Sbs k.1.1 Φ) (fun c => hWDir S hM hR hD k.1.2.1.1 (initialFine S c))
      (SsqU hD k.1.2.1.1) k.1.2.2).comp
    ((gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ).comp
      (hMul (fun c => hWDir S hM hR hD k.1.2.1.1 (initialFine S c))))

namespace WGrid

variable (G : WGrid)

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW : ℕ} {I I' : Type} {ω : I → RWalk G.hD RW}
  {ω' : I' → RWalk G.hD' RW}
  {K : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {K' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
  {𝔔₂ : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)}

omit [NeZero N] in
/-- The region of an error walk: the region of the walk of `ι` and the cube `□̃^{R_W+9}`. -/
lemma uiErrW_X (KΓ : ℕ)
    (k : ErrIdx (Sum.elim ω (walkZ G.hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ G.hD RW) ι).X ⊆ enl sq KΓ}) RW) :
    (uipWT G.hD ω KΓ k).X = (Sum.elim ω (walkZ G.hD RW) k.1.1).X ∪ enl k.1.2.1.1 (RW + 9) := by
  rw [RWalk.X_of_append (a := Sum.elim ω (walkZ G.hD RW) k.1.1) (b := uipW1 G.hD RW k.1.2.1) rfl]
  congr 1
  exact G.ω1r_X RW RW le_rfl k.1.2.1

omit [NeZero N] in
lemma uiErrW_X' (KΓ : ℕ)
    (k : ErrIdx (Sum.elim ω' (walkZ G.hD' RW)) (fun sq => {ι | (Sum.elim ω' (walkZ G.hD' RW) ι).X ⊆ enl sq KΓ}) RW) :
    (uipWT G.hD' ω' KΓ k).X = (Sum.elim ω' (walkZ G.hD' RW) k.1.1).X ∪ enl k.1.2.1.1 (RW + 9) := by
  rw [RWalk.X_of_append (a := Sum.elim ω' (walkZ G.hD' RW) k.1.1) (b := uipW1 G.hD' RW k.1.2.1) rfl]
  congr 1
  exact G.ω1r'_X RW RW le_rfl k.1.2.1

/-- **`eq:walk-locality` for the error terms of the parametrix of `(x + Γ_S)^{-1}`**, from the transport of the family
`𝒦`, when the sets `S`, `S'` correspond at the bonds with their first end in `X`, the admissibility for the domains on
`□̃^{R_W+9}` passes to the second setting, and the series `Σ_{I_□}𝒦_ι` converge at the admissible pairs. -/
theorem famTransport_uiErr (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9)
    (hAdm : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.CubeOK Φ.U Φ'.U q → G.Good q →
      enl q (RW + 9) ⊆ G.X → WalkFamilies.Admissible G.hD RW 𝔔 (enl q (RW + 9)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (RW + 9)) Φ) (G.τ.map '' enl q (RW + 9)) →
      WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl (G.cm q) (RW + 9)) Φ')
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), WalkFamilies.Admissible G.hD RW 𝔔 (enl q KΓ) Φ →
      Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    (hs' : ∀ (q' : Cube G.T' G.hM' G.hR') (Φ' : Quad G.T' N), WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl q' KΓ) Φ' →
      Summable fun ι' : {ι' | (ω' ι').X ⊆ enl q' KΓ} => K' ι'.1 Φ') (x : ℝ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (uipWT G.hD ω KΓ)
      (uiErrK hG G.hD 𝔔 K ω KΓ Sbs x) (uipWT G.hD' ω' KΓ) (uiErrK hG G.hD' 𝔔₂ K' ω' KΓ Sbs' x) := by
  have hKc := hK
  obtain ⟨e, he⟩ := G.famTransport_termA hG hSbs hK
  -- the forward data
  have fd : ∀ k : {k : ErrIdx (Sum.elim ω (walkZ G.hD RW))
      (fun sq => {ι | (Sum.elim ω (walkZ G.hD RW) ι).X ⊆ enl sq KΓ}) RW // (uipWT G.hD ω KΓ k).X ⊆ G.X},
      (Sum.elim ω (walkZ G.hD RW) k.1.1.1).X ⊆ G.X ∧ enl k.1.1.2.1.1 (RW + 9) ⊆ G.X := fun k => by
    have := k.2
    rw [G.uiErrW_X KΓ] at this
    exact ⟨Set.subset_union_left.trans this, Set.subset_union_right.trans this⟩
  have fg : ∀ k : {k : ErrIdx (Sum.elim ω (walkZ G.hD RW))
      (fun sq => {ι | (Sum.elim ω (walkZ G.hD RW) ι).X ⊆ enl sq KΓ}) RW // (uipWT G.hD ω KΓ k).X ⊆ G.X},
      G.Good k.1.1.2.1.1 := fun k => ⟨k.1.1.2.1.2, (enl_mono _ (by omega)).trans (fd k).2⟩
  -- the backward data
  have bd : ∀ k' : {k : ErrIdx (Sum.elim ω' (walkZ G.hD' RW))
      (fun sq => {ι | (Sum.elim ω' (walkZ G.hD' RW) ι).X ⊆ enl sq KΓ}) RW //
      (uipWT G.hD' ω' KΓ k).X ⊆ G.τ.map '' G.X},
      (Sum.elim ω' (walkZ G.hD' RW) k'.1.1.1).X ⊆ G.τ.map '' G.X ∧
        enl k'.1.1.2.1.1 (RW + 9) ⊆ G.τ.map '' G.X := fun k' => by
    have := k'.2
    rw [G.uiErrW_X' KΓ] at this
    exact ⟨Set.subset_union_left.trans this, Set.subset_union_right.trans this⟩
  have bg : ∀ k' : {k : ErrIdx (Sum.elim ω' (walkZ G.hD' RW))
      (fun sq => {ι | (Sum.elim ω' (walkZ G.hD' RW) ι).X ⊆ enl sq KΓ}) RW //
      (uipWT G.hD' ω' KΓ k).X ⊆ G.τ.map '' G.X}, G.Good' k'.1.1.2.1.1 := fun k' =>
    ⟨k'.1.1.2.1.2, (enl_mono _ (by omega)).trans (bd k').2⟩
  have bsq : ∀ k' : {k : ErrIdx (Sum.elim ω' (walkZ G.hD' RW))
      (fun sq => {ι | (Sum.elim ω' (walkZ G.hD' RW) ι).X ⊆ enl sq KΓ}) RW //
      (uipWT G.hD' ω' KΓ k).X ⊆ G.τ.map '' G.X}, enl (G.preC k'.1.1.2.1.1) (RW + 9) ⊆ G.X := fun k' =>
    G.enl_pre_big (G.preC_spec (bg k')).2 hsm' (by rw [(G.preC_spec (bg k')).1]; exact (bd k').2)
  have himg : ∀ ι' : {ι' // (Sum.elim ω' (walkZ G.hD' RW) ι').X ⊆ G.τ.map '' G.X},
      WalkImage G.τ G.hk (Sum.elim ω (walkZ G.hD RW) (e.symm ι').1) (Sum.elim ω' (walkZ G.hD' RW) ι'.1) :=
    fun ι' => by
      have := (he (e.symm ι')).1
      rwa [e.apply_symm_apply] at this
  let fw : {k : ErrIdx (Sum.elim ω (walkZ G.hD RW))
      (fun sq => {ι | (Sum.elim ω (walkZ G.hD RW) ι).X ⊆ enl sq KΓ}) RW // (uipWT G.hD ω KΓ k).X ⊆ G.X} →
      {k : ErrIdx (Sum.elim ω' (walkZ G.hD' RW))
        (fun sq => {ι | (Sum.elim ω' (walkZ G.hD' RW) ι).X ⊆ enl sq KΓ}) RW //
        (uipWT G.hD' ω' KΓ k).X ⊆ G.τ.map '' G.X} :=
    fun k => ⟨⟨((e ⟨k.1.1.1, (fd k).1⟩).1, ⟨G.cm k.1.1.2.1.1, (G.cm_good (fg k)).1⟩, k.1.1.2.2),
      G.inter_fw (he ⟨k.1.1.1, (fd k).1⟩).1 (fd k).1 (fg k) (fd k).2 k.1.2.1, fun hb hmem => k.1.2.2 hb (by
        show (Sum.elim ω (walkZ G.hD RW) k.1.1.1).X ⊆ enl k.1.1.2.1.1 KΓ
        rw [← G.walkImage_sub_enl (he ⟨k.1.1.1, (fd k).1⟩).1 (fd k).1 hsm (fg k)]
        exact hmem)⟩, by
      rw [G.uiErrW_X' KΓ]
      exact Set.union_subset (e ⟨k.1.1.1, (fd k).1⟩).2 (G.enl_img_big (fg k) hsm (fd k).2)⟩
  let bw : {k : ErrIdx (Sum.elim ω' (walkZ G.hD' RW))
      (fun sq => {ι | (Sum.elim ω' (walkZ G.hD' RW) ι).X ⊆ enl sq KΓ}) RW //
      (uipWT G.hD' ω' KΓ k).X ⊆ G.τ.map '' G.X} →
      {k : ErrIdx (Sum.elim ω (walkZ G.hD RW))
        (fun sq => {ι | (Sum.elim ω (walkZ G.hD RW) ι).X ⊆ enl sq KΓ}) RW // (uipWT G.hD ω KΓ k).X ⊆ G.X} :=
    fun k' => ⟨⟨((e.symm ⟨k'.1.1.1, (bd k').1⟩).1, ⟨G.preC k'.1.1.2.1.1, (G.preC_spec (bg k')).2.1⟩, k'.1.1.2.2),
      G.inter_bw (himg ⟨k'.1.1.1, (bd k').1⟩) (e.symm ⟨k'.1.1.1, (bd k').1⟩).2 (G.preC_spec (bg k')).2
        (by rw [(G.preC_spec (bg k')).1]; exact (bd k').2) (by rw [(G.preC_spec (bg k')).1]; exact k'.1.2.1),
      fun hb hmem => k'.1.2.2 hb (by
        show (Sum.elim ω' (walkZ G.hD' RW) k'.1.1.1).X ⊆ enl k'.1.1.2.1.1 KΓ
        rw [← (G.preC_spec (bg k')).1, G.walkImage_sub_enl (himg ⟨k'.1.1.1, (bd k').1⟩)
          (e.symm ⟨k'.1.1.1, (bd k').1⟩).2 hsm (G.preC_spec (bg k')).2]
        exact hmem)⟩, by
      rw [G.uiErrW_X KΓ]
      exact Set.union_subset (e.symm ⟨k'.1.1.1, (bd k').1⟩).2 (bsq k')⟩
  refine ⟨{ toFun := fw, invFun := bw, left_inv := fun k => ?_, right_inv := fun k' => ?_ }, fun k => ⟨?_, ?_⟩⟩
  · apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (Subtype.ext (G.preC_cm (fg k))) rfl)
    show (e.symm ⟨(e ⟨k.1.1.1, (fd k).1⟩).1, _⟩).1 = k.1.1.1
    rw [Subtype.coe_eta, e.symm_apply_apply]
  · apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (Subtype.ext (G.preC_spec (bg k')).1) rfl)
    show (e ⟨(e.symm ⟨k'.1.1.1, (bd k').1⟩).1, _⟩).1 = k'.1.1.1
    rw [Subtype.coe_eta, e.apply_symm_apply]
  · -- the image walk
    show (Sum.elim ω' (walkZ G.hD' RW) (e ⟨k.1.1.1, (fd k).1⟩).1).cubes ++ [(G.cm k.1.1.2.1.1, RW)] =
      ((Sum.elim ω (walkZ G.hD RW) k.1.1.1).cubes ++ [(k.1.1.2.1.1, RW)]).map fun c => (G.cm c.1, c.2)
    rw [List.map_append, (he ⟨k.1.1.1, (fd k).1⟩).1]
    rfl
  · -- the terms
    intro Φ Φ' hΦ hE f
    have hsq := fg k
    have hsqX := (fd k).2
    have hregX : (uipWT G.hD ω KΓ k.1).X = (Sum.elim ω (walkZ G.hD RW) k.1.1.1).X ∪ enl k.1.1.2.1.1 (RW + 9) :=
      G.uiErrW_X KΓ k.1
    have hsub1 : (Sum.elim ω (walkZ G.hD RW) k.1.1.1).X ⊆ (uipWT G.hD ω KΓ k.1).X := by
      rw [hregX]; exact Set.subset_union_left
    have hsub2 : enl k.1.1.2.1.1 (RW + 9) ⊆ (uipWT G.hD ω KΓ k.1).X := by
      rw [hregX]; exact Set.subset_union_right
    have hER : Φ'.EqOn (G.τ.transportQuad (enl k.1.1.2.1.1 (RW + 9)) Φ) (G.τ.map '' enl k.1.1.2.1.1 (RW + 9)) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub2)) (G.τ.transportQuad_eqOn hsub2 hsqX Φ)
    have hΦR := admissible_mono hΦ hsub2
    -- `CubeOK` at the cube of the index
    have hok : G.CubeOK Φ.U Φ'.U k.1.1.2.1.1 := by
      have hωX : enl k.1.1.2.1.1 9 ⊆ (uipWT G.hD ω KΓ k.1).X := (enl_mono _ (by omega)).trans hsub2
      refine G.cubeOK_of_region Φ.U Φ'.U k.1.1.2.1.1 hsq.1 hsq.2 fun z hz μ hzμ => ?_
      have hz1 := hωX hz
      have hz2 := hωX hzμ
      have hzX := k.2 hz1
      have hzX' := k.2 hz2
      have h1 := hE.2.1 μ (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit G.N3 G.N3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    have hΦ'R := hAdm _ Φ Φ' hok hsq hsqX hΦR hER
    have hKR : enl k.1.1.2.1.1 KΓ ⊆ enl k.1.1.2.1.1 (RW + 9) := enl_mono _ hKW
    have hΓ : ∀ v, gamU (hD := G.hD') (RW := RW) 𝔔₂ RW (SsqU G.hD')
        (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x) (G.cm k.1.1.2.1.1) Φ' (G.transportDl v) =
        G.transportDl (gamU (hD := G.hD) (RW := RW) 𝔔 RW (SsqU G.hD) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x)
          k.1.1.2.1.1 Φ v) := fun v =>
      G.gamU_transport hG hsm hSbs hKc hKW hok hsq hsqX hΦR hER hΦ'R (hs _ Φ (admissible_mono hΦR hKR))
        (hs' _ Φ' (admissible_mono hΦ'R (enl_mono _ hKW))) x v
    have hAι : ∀ v, termA hG G.hD' K' Sbs' (e ⟨k.1.1.1, (fd k).1⟩).1 Φ' (G.transportD v) =
        G.transportD (termA hG G.hD K Sbs k.1.1.1 Φ v) := fun v =>
      (he ⟨k.1.1.1, (fd k).1⟩).2 Φ Φ' (admissible_mono hΦ hsub1)
        (Quad.EqOn.trans' (hE.mono (Set.image_mono hsub1)) (G.τ.transportQuad_eqOn hsub1 (fd k).1 Φ)) v
    have hH : ∀ v, hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' (G.cm k.1.1.2.1.1) (initialFine G.T' c))
        (G.transportDl v) =
        G.transportDl (hMul (fun c => hWDir G.T G.hM G.hR G.hD k.1.1.2.1.1 (initialFine G.T c)) v) := fun v =>
      G.hbar_transport hok v
    have hR : ∀ v, restrBonds (SsqU G.hD' (G.cm k.1.1.2.1.1)) (G.transportDl v) =
        G.transportDl (restrBonds (SsqU G.hD k.1.1.2.1.1) v) := fun v => G.restrBiS_transport hok v
    show (errOp (termA hG G.hD' K' Sbs' (e ⟨k.1.1.1, (fd k).1⟩).1 Φ')
        (fun c => hWDir G.T' G.hM' G.hR' G.hD' (G.cm k.1.1.2.1.1) (initialFine G.T' c))
        (SsqU G.hD' (G.cm k.1.1.2.1.1)) k.1.1.2.2)
        (gamU (hD := G.hD') (RW := RW) 𝔔₂ RW (SsqU G.hD') (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x)
          (G.cm k.1.1.2.1.1) Φ'
          (hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' (G.cm k.1.1.2.1.1) (initialFine G.T' c))
            (G.transportDl f))) =
      G.transportDl ((errOp (termA hG G.hD K Sbs k.1.1.1 Φ)
        (fun c => hWDir G.T G.hM G.hR G.hD k.1.1.2.1.1 (initialFine G.T c)) (SsqU G.hD k.1.1.2.1.1) k.1.1.2.2)
        (gamU (hD := G.hD) (RW := RW) 𝔔 RW (SsqU G.hD) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x) k.1.1.2.1.1 Φ
          (hMul (fun c => hWDir G.T G.hM G.hR G.hD k.1.1.2.1.1 (initialFine G.T c)) f)))
    rw [hH, hΓ]
    exact errOp_intertwine G.transportDl k.1.1.2.2 hH hR hAι _

/-- **`eq:walk-locality` for the head terms `h̄_□Γ''_□h̄_□`** on the walks `(□, R_W)`. -/
theorem famTransport_uiHead (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9)
    (hAdm : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.CubeOK Φ.U Φ'.U q → G.Good q →
      enl q (RW + 9) ⊆ G.X → WalkFamilies.Admissible G.hD RW 𝔔 (enl q (RW + 9)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (RW + 9)) Φ) (G.τ.map '' enl q (RW + 9)) →
      WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl (G.cm q) (RW + 9)) Φ')
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), WalkFamilies.Admissible G.hD RW 𝔔 (enl q KΓ) Φ →
      Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    (hs' : ∀ (q' : Cube G.T' G.hM' G.hR') (Φ' : Quad G.T' N), WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl q' KΓ) Φ' →
      Summable fun ι' : {ι' | (ω' ι').X ⊆ enl q' KΓ} => K' ι'.1 Φ') (x : ℝ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (uipW1 G.hD RW)
      (fun sq Φ => (hMul (fun c => hWDir G.T G.hM G.hR G.hD sq.1 (initialFine G.T c))).comp
        ((gamU (hD := G.hD) (RW := RW) 𝔔 RW (SsqU G.hD) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x) sq.1 Φ).comp
          (hMul (fun c => hWDir G.T G.hM G.hR G.hD sq.1 (initialFine G.T c)))))
      (uipW1 G.hD' RW)
      (fun sq Φ => (hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' sq.1 (initialFine G.T' c))).comp
        ((gamU (hD := G.hD') (RW := RW) 𝔔₂ RW (SsqU G.hD') (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x) sq.1 Φ).comp
          (hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' sq.1 (initialFine G.T' c))))) := by
  refine G.famTransport_onerBig _ _ 𝔔 RW RW le_rfl hsm hsm' _ _ fun q q' hq' Φ Φ' hok hg hsub hΦ hE f => ?_
  obtain ⟨c', hc'⟩ := q'
  simp only at hq'
  subst hq'
  have hΦ' := hAdm _ Φ Φ' hok hg hsub hΦ hE
  have hKR : enl q.1 KΓ ⊆ enl q.1 (RW + 9) := enl_mono _ hKW
  show hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' (G.cm q.1) (initialFine G.T' c))
      (gamU (hD := G.hD') (RW := RW) 𝔔₂ RW (SsqU G.hD') (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x) (G.cm q.1) Φ'
        (hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' (G.cm q.1) (initialFine G.T' c)) (G.transportD f))) =
    G.transportD (hMul (fun c => hWDir G.T G.hM G.hR G.hD q.1 (initialFine G.T c))
      (gamU (hD := G.hD) (RW := RW) 𝔔 RW (SsqU G.hD) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x) q.1 Φ
        (hMul (fun c => hWDir G.T G.hM G.hR G.hD q.1 (initialFine G.T c)) f)))
  rw [G.hbar_transport hok, G.gamU_transport hG hsm hSbs hK hKW hok hg hsub hΦ hE hΦ'
    (hs _ Φ (admissible_mono hΦ hKR)) (hs' _ Φ' (admissible_mono hΦ' (enl_mono _ hKW))) x, G.hbar_transport hok]

/-- **`eq:walk-locality` for the family of the parametrix of `(x + Γ_S)^{-1}`** (`uipW`, `uipK`), at every `x`. -/
theorem famTransport_uipK (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9)
    (hAdm : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.CubeOK Φ.U Φ'.U q → G.Good q →
      enl q (RW + 9) ⊆ G.X → WalkFamilies.Admissible G.hD RW 𝔔 (enl q (RW + 9)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (RW + 9)) Φ) (G.τ.map '' enl q (RW + 9)) →
      WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl (G.cm q) (RW + 9)) Φ')
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), WalkFamilies.Admissible G.hD RW 𝔔 (enl q KΓ) Φ →
      Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    (hs' : ∀ (q' : Cube G.T' G.hM' G.hR') (Φ' : Quad G.T' N), WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl q' KΓ) Φ' →
      Summable fun ι' : {ι' | (ω' ι').X ⊆ enl q' KΓ} => K' ι'.1 Φ') (x : ℝ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (uipW G.hD ω KΓ)
      (uipK hG G.hD 𝔔 K ω KΓ Sbs x) (uipW G.hD' ω' KΓ) (uipK hG G.hD' 𝔔₂ K' ω' KΓ Sbs' x) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hH := G.famTransport_uiHead hG hsm hsm' hSbs hK hKW hAdm hs hs' x
  have hErr := G.famTransport_uiErr hG hsm hsm' hSbs hK hKW hAdm hs hs' x
  have hS := FamTransport.chains hErr (gwChainW _) (fun _ => rfl) (gwChainW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  have hU := (hH.comp_right (ContinuousLinearMap.id ℂ (LBond G.T → Mat))
    (ContinuousLinearMap.id ℂ (LBond G.T' → Mat)) fun g => rfl).sumElim (G.famTransport_prodW hH hS)
  let eJ := (Equiv.ofBijective _ (parSplit_bijective (uipW1 G.hD RW) (uipWT G.hD ω KΓ))).symm
  let eJ' := (Equiv.ofBijective _ (parSplit_bijective (uipW1 G.hD' RW) (uipWT G.hD' ω' KΓ))).symm
  have hV := hU.equiv eJ eJ'
  have hw : (Sum.elim (uipW1 G.hD RW) (prodW (uipW1 G.hD RW) (gwChainW (uipWT G.hD ω KΓ)))) ∘ eJ =
      uipW G.hD ω KΓ := by
    funext w
    obtain ⟨y, rfl⟩ := (parSplit_bijective (uipW1 G.hD RW) (uipWT G.hD ω KΓ)).2 w
    show Sum.elim _ _ (eJ (parSplit _ _ y)) = _
    rw [show eJ (parSplit _ _ y) = y from (Equiv.ofBijective _ _).symm_apply_apply y]
    rcases y with d | y
    · exact (parWalk_inl (uipW1 G.hD RW) (uipWT G.hD ω KΓ) d).symm
    · exact (parWalk_inr _ _ y).symm
  have hw' : (Sum.elim (uipW1 G.hD' RW) (prodW (uipW1 G.hD' RW) (gwChainW (uipWT G.hD' ω' KΓ)))) ∘ eJ' =
      uipW G.hD' ω' KΓ := by
    funext w
    obtain ⟨y, rfl⟩ := (parSplit_bijective (uipW1 G.hD' RW) (uipWT G.hD' ω' KΓ)).2 w
    show Sum.elim _ _ (eJ' (parSplit _ _ y)) = _
    rw [show eJ' (parSplit _ _ y) = y from (Equiv.ofBijective _ _).symm_apply_apply y]
    rcases y with d | y
    · exact (parWalk_inl (uipW1 G.hD' RW) (uipWT G.hD' ω' KΓ) d).symm
    · exact (parWalk_inr _ _ y).symm
  rw [hw, hw'] at hV
  refine hV.congr (fun w Φ => ?_) (fun w Φ => ?_)
  · obtain ⟨y, rfl⟩ := (parSplit_bijective (uipW1 G.hD RW) (uipWT G.hD ω KΓ)).2 w
    rw [show eJ (parSplit _ _ y) = y from (Equiv.ofBijective _ _).symm_apply_apply y]
    rcases y with d | y <;> rfl
  · obtain ⟨y, rfl⟩ := (parSplit_bijective (uipW1 G.hD' RW) (uipWT G.hD' ω' KΓ)).2 w
    rw [show eJ' (parSplit _ _ y) = y from (Equiv.ofBijective _ _).symm_apply_apply y]
    rcases y with d | y <;> rfl

/-- **`eq:walk-locality` for the family of `lem:unit-inverse-walks`(iv)** (`uipW`, `uipKR`: the parametrix family
restricted to `S` on both sides), at every `x`. -/
theorem famTransport_uipKR (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9)
    (hAdm : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.CubeOK Φ.U Φ'.U q → G.Good q →
      enl q (RW + 9) ⊆ G.X → WalkFamilies.Admissible G.hD RW 𝔔 (enl q (RW + 9)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (RW + 9)) Φ) (G.τ.map '' enl q (RW + 9)) →
      WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl (G.cm q) (RW + 9)) Φ')
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), WalkFamilies.Admissible G.hD RW 𝔔 (enl q KΓ) Φ →
      Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    (hs' : ∀ (q' : Cube G.T' G.hM' G.hR') (Φ' : Quad G.T' N), WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl q' KΓ) Φ' →
      Summable fun ι' : {ι' | (ω' ι').X ⊆ enl q' KΓ} => K' ι'.1 Φ') (x : ℝ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (uipW G.hD ω KΓ)
      (uipKR hG G.hD 𝔔 K ω KΓ Sbs x) (uipW G.hD' ω' KΓ) (uipKR hG G.hD' 𝔔₂ K' ω' KΓ Sbs' x) :=
  ((G.famTransport_uipK hG hsm hsm' hSbs hK hKW hAdm hs hs' x).comp_right (T₁ := G.transportD) (restrBonds Sbs)
    (restrBonds Sbs') fun g => G.restrBonds_tr hSbs g).comp_left (T₃ := G.transportD) (restrBonds Sbs)
    (restrBonds Sbs') fun g => G.restrBonds_tr hSbs g

end WGrid

end GridMaps
end CoreLean
