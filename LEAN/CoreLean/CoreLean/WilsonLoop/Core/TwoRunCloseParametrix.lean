module

public import CoreLean.WilsonLoop.Core.ParametrixBounds

/-!
# The block inverses of close families of two runs

If the families `(𝒴_ι)` of two runs are close, so are the families of the inverses of `𝒴 + 𝒵`, which
the parametrix of Core `lem:block-inverse-walks` gives.  This is the part of Supplement
`lem:two-run-calculus`(ii) for `WalkFamilies.biPK`.

## Main statements

* `areCloseFamiliesAt_zop`, `AreCloseFamiliesAt.Aterm`: the complement terms have no defect, so the
  families `𝒴 ⊕ 𝒵` are close.
* `HasDefectBounds.Γsh`: the local inverses `Γ_□` are close.
* `HasDefectBounds.errInvK`: the error terms `Θ_κ` are close.
* `exists_close_biPK`: the families of the inverses are close.

## Implementation notes

* The error terms are small in each run for large walk cubes, but their defects are only of the
  order `ε`.  The Neumann series needs the small factor of the terms only: a factor moves between
  the numbers of the defects and the error (`HasDefectBounds.rescale`).
* The rates are `δ` for `𝒴`, `δ/2` for the error operators and for the defects of `Γ_□`, `δ/4` for
  `Θ_κ`, and `δ/8` for the series.
* The block bounds of the local inverses are hypotheses, for the cubes with `□̃^{R_X+9} ⊆ Y` only.
  Core `lem:block-inverse-walks`(ii) proves them.

## References

* Supplement `lem:two-run-calculus`(ii), `def:two-run-families`.
* Core `lem:block-inverse-walks`, `lem:parametrix-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies IsLocalShift

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {A : SeqDom} {sh : A.IsLocalShift}
  {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))}
  {hD : GridDirichlet A hM hR ΩD} {hD' : GridDirichlet sh.fine hM hR ΩD} {RW RX : ℕ} (γb : ℝ)
  {I J : Type} {ω : I → RWalk hD RW} {ω' : J → RWalk hD' RW}
  {K : I → Quad A N → (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond A → Matrix (Fin N) (Fin N) ℂ)}
  {K' : J → Quad sh.fine N → (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)}
  {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {B B₁ CΓ ε δ : ℝ}
  (hE : sh.E = Set.univ)

/-! ### The operators of the two runs -/

/-- **The complement terms `𝒵_□` of the two runs have no defect** (Supplement
`lem:two-run-calculus`(ii)). -/
theorem areCloseFamiliesAt_zop (hn : sh.IsTorusStep n) (p : ℤ) :
    AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (walkZ hD RW) (fun q _ ↦ zop hG γb hD q.1) (walkZ hD' RW) (fun q _ ↦ zop hG γb hD' q.1) Φ Φ' p
      0 ε δ := by
  obtain ⟨e, he⟩ := hn.exists_cubeEquiv (hD := hD) (hD' := hD')
  have h₀ (q : DCube hD) (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
      sh.rowMap hE (zop hG γb hD' (e q).1 f) - zop hG γb hD q.1 (sh.rowMap hE f) = 0 :=
    sub_eq_zero.2 (hn.rowMap_zop hE hG γb (he q) f)
  have hκ := (dataKind_isContinuousBlockSeminorm (N := N) (S := A)).hasSeminormBlocks
  refine ⟨e, 0, fun q ↦ .cons ⟨he q, rfl⟩ .nil, fun _ ↦ le_rfl, fun _ _ _ _ ↦ by simp,
    fun q _ f f' _ ↦ (h₀ q f).trans (h₀ q f').symm, fun q _ f y _ ↦ ?_, fun q _ f y z _ _ ↦ ?_⟩
  · rw [h₀, hκ.blk_zero]
  · rw [h₀, hκ.blk_zero, Pi.zero_apply, mul_zero, zero_mul, zero_mul]

/-- **The families `𝒴 ⊕ 𝒵` are close** if the families `𝒴` are (Supplement
`lem:two-run-calculus`(ii)). -/
theorem AreCloseFamiliesAt.Aterm (hn : sh.IsTorusStep n)
    (h : AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω K
      ω' K' Φ Φ' 2 B ε δ) :
    AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (Awalk hD RW ω) (Aterm hD hG γb K) (Awalk hD' RW ω') (Aterm hD' hG γb K') Φ Φ' 2 B ε δ := by
  have h' := h.sumElim (areCloseFamiliesAt_zop hG γb hE hn 2 (hD := hD) (hD' := hD') (RW := RW))
  rwa [add_zero] at h'

/-- The walks of the sets `I_□` of Core `lem:block-inverse-walks`(ii) are linked to the walk
`((□, R_X))`. -/
theorem linked_of_mem_Isq {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} (hS : S.IsFull n)
    (hRX : 32 * S.L ≤ RX) (hRXW : RX ≤ RW) {I : Type} {ω : I → RWalk hD RW} (q : DCube hD)
    {ι : I ⊕ DCube hD} (hι : ι ∈ Isq hD RW ω q.1) :
    (walk1 hD RW q.1 q.2 RX hRXW).Linked (Awalk hD RW ω ι) := by
  rw [hS.linked_iff, (first_last_single_r (ω := walk1 hD RW q.1 q.2 RX hRXW) rfl).2]
  have hmem := (Awalk hD RW ω ι).first_mem
  obtain ⟨x, hx⟩ := exists_mem_enl hD ((Awalk hD RW ω ι).mem _ hmem).1
    ((Awalk hD RW ω ι).first.2 + 4)
  refine ⟨x, WalkFamilies.enl_mono q.1 (by omega) (hι ?_), hx⟩
  simp only [RWalk.X, Set.mem_iUnion, exists_prop]
  exact ⟨_, hmem, WalkFamilies.enl_mono _ (by omega) hx⟩

variable [Fact (A.IsWide ΩD)] [Fact (sh.fine.IsWide ΩD)] {𝔔 𝔔'} {b : I → ℝ} {b' : J → ℝ}
  {e : I ⊕ DCube hD ≃ J ⊕ DCube hD'} {d : I ⊕ DCube hD → ℝ} {eD : DCube hD ≃ DCube hD'}

/-- **The local inverses `Γ_□` of the two runs are close** (Supplement `lem:two-run-calculus`(ii);
Core `lem:block-inverse-walks`(ii)), as operators on the data of run A. -/
theorem HasDefectBounds.Γsh (hn : sh.IsTorusStep n) (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R)
    (hRX : 32 * A.L ≤ RX) (hRXW : RX ≤ RW) (hδ : 0 < δ)
    (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hB₁ : 0 ≤ B₁) (hε : 0 ≤ ε)
    (hCΓ : 0 ≤ CΓ) (hΦ : WalkFamilies.Admissible hD RW 𝔔 (A.ef ⁻¹' Y) Φ)
    (hΦ' : WalkFamilies.Admissible hD' RW 𝔔' (sh.fine.ef ⁻¹' Y) Φ')
    (hK : IsWalkFamily G (dataKind A) (dataKind A) 𝔔 B 2 δ ω b K)
    (hK' : IsWalkFamily G (dataKind sh.fine) (dataKind sh.fine) 𝔔' B 2 δ ω' b' K')
    (H : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (Awalk hD RW ω) (Aterm hD hG γb K) (Awalk hD' RW ω') (Aterm hD' hG γb K') Φ Φ' 2 B₁ ε δ e d)
    (heD : ∀ q, IsSameCube sh q.1 (eD q).1) (q : DCube hD)
    (hY : enl q.1 (RX + 9) ⊆ A.ef ⁻¹' Y) (hY' : enl (eD q).1 (RX + 9) ⊆ sh.fine.ef ⁻¹' Y)
    (hΓ : HasBlockBound (dataKind A) (dataKind A) Φ.U
      (WalkFamilies.Γsh hD RW hG γb K ω q.1 Φ) Set.univ CΓ (-2) δ)
    (hΓ' : HasBlockBound (dataKind sh.fine) (dataKind sh.fine) Φ'.U
      (WalkFamilies.Γsh hD' RW hG γb K' ω' (eD q).1 Φ') Set.univ CΓ (-2) δ) :
    HasBlockBound (dataKind A) (dataKind A) Φ.U
      ⇑(sh.rowConj hE (WalkFamilies.Γsh hD' RW hG γb K' ω' (eD q).1 Φ') -
        WalkFamilies.Γsh hD RW hG γb K ω q.1 Φ) Set.univ
      (ε * (2 * A.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * (countN2 A.L RW * B₁))) (-2) (δ / 2) := by
  have hI (ι) : ι ∈ Isq hD RW ω q.1 ↔ e ι ∈ Isq hD' RW ω' (eD q).1 :=
    ((H.walk ι).X_subset_enl_iff (heD q) _).symm
  have h₃₂ (q : Cube A hM hR) : enl q (32 * A.L) ⊆ enl q (RX + 9) :=
    WalkFamilies.enl_mono q (by omega)
  have h₃₂' (q : Cube sh.fine hM hR) : enl q (32 * A.L) ⊆ enl q (RX + 9) :=
    WalkFamilies.enl_mono q (by omega)
  have h := H.gamOf hE hn hsep hδ hr hB₁ hε hCΓ hI
    (fun ι hι ↦ linked_of_mem_Isq hn.isFull hRX hRXW q hι)
    (fun ι hι ↦ (((hI ι).1 hι).trans (h₃₂' _)).trans hY')
    (GridMaps.isq_summable hD hG γb (L_le_RM hR) (fun _ _ ↦ subset_rfl) hδ.le hK q.1 Φ
      (hΦ.mono ((h₃₂ _).trans hY)))
    (GridMaps.isq_summable hD' hG γb (L_le_RM (S := sh.fine) hR) (fun _ _ ↦ subset_rfl) hδ.le hK'
      (eD q).1 Φ' (hΦ'.mono ((h₃₂' _).trans hY')))
    (hn.mem_sBonds_iff hE (heD q)) hΓ hΓ'
  rw [mul_left_comm ε]
  exact h

/-- **The families `g_□Γ_□h̄_□` of the two runs are close** (Supplement
`lem:two-run-calculus`(ii)) for the multiplications by the same numbers in `[-1, 1]`. -/
theorem HasDefectBounds.single_Γsh (hn : sh.IsTorusStep n)
    (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hRX : 32 * A.L ≤ RX) (hRXW : RX ≤ RW) (hδ : 0 < δ)
    (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hB₁ : 0 ≤ B₁) (hε : 0 ≤ ε)
    (hCΓ : 0 ≤ CΓ) (hΦ : WalkFamilies.Admissible hD RW 𝔔 (A.ef ⁻¹' Y) Φ)
    (hΦ' : WalkFamilies.Admissible hD' RW 𝔔' (sh.fine.ef ⁻¹' Y) Φ')
    (hK : IsWalkFamily G (dataKind A) (dataKind A) 𝔔 B 2 δ ω b K)
    (hK' : IsWalkFamily G (dataKind sh.fine) (dataKind sh.fine) 𝔔' B 2 δ ω' b' K')
    (H : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (Awalk hD RW ω) (Aterm hD hG γb K) (Awalk hD' RW ω') (Aterm hD' hG γb K') Φ Φ' 2 B₁ ε δ e d)
    (heD : ∀ q, IsSameCube sh q.1 (eD q).1)
    (hΓ : ∀ q : DCube hD, enl q.1 (RX + 9) ⊆ A.ef ⁻¹' Y → HasBlockBound (dataKind A) (dataKind A)
      Φ.U (WalkFamilies.Γsh hD RW hG γb K ω q.1 Φ) Set.univ CΓ (-2) δ)
    (hΓ' : ∀ q : DCube hD', enl q.1 (RX + 9) ⊆ sh.fine.ef ⁻¹' Y →
      HasBlockBound (dataKind sh.fine) (dataKind sh.fine) Φ'.U
        (WalkFamilies.Γsh hD' RW hG γb K' ω' q.1 Φ') Set.univ CΓ (-2) δ)
    {g : DCube hD → LBond A → ℝ} {g' : DCube hD' → LBond sh.fine → ℝ}
    (hg' : ∀ q c, g' (eD q) (sh.layerBond hE c) = g q c) (hg : ∀ q c, |g q c| ≤ 1) :
    HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (biW1 hD RW RX hRXW)
      (fun q Ψ ↦ (hMul (g q)).comp
        ((WalkFamilies.Γsh hD RW hG γb K ω q.1 Ψ).comp (hMul (biHbar hD q.1))))
      (biW1 hD' RW RX hRXW)
      (fun q Ψ ↦ (hMul (g' q)).comp
        ((WalkFamilies.Γsh hD' RW hG γb K' ω' q.1 Ψ).comp (hMul (biHbar hD' q.1)))) Φ Φ' (-2)
      (2 * A.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * (countN2 A.L RW * B₁)) ε (δ / 2) eD
      fun _ ↦ 2 * A.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * (countN2 A.L RW * B₁) := by
  have hN := countN2_nonneg A.L RW
  have hc : 0 ≤ A.toContSeq.c1 (1 / 4) δ := c1_nonneg _ _
  have hYA (q : DCube hD) (hY : enl (eD q).1 (RX + 9) ⊆ sh.fine.ef ⁻¹' Y) :
      enl q.1 (RX + 9) ⊆ A.ef ⁻¹' Y := by
    have hw : IsSameWalk sh (biW1 hD RW RX hRXW q) (biW1 hD' RW RX hRXW (eD q)) :=
      .cons ⟨heD q, rfl⟩ .nil
    have h := hw.X_subset (Y := Y) (by rwa [X_single_r rfl])
    rwa [X_single_r rfl] at h
  refine hasDefectBounds_single hE (L_le_RM hR) heD (fun _ ↦ rfl) (fun _ ↦ rfl) hg'
    (fun q ↦ hn.biHbar_eq hE (heD q)) hg (fun q ↦ abs_biHbar_le q.1)
    (fun _ _ ↦ hWDir_zero_of_not_mem0 hD') (by positivity) (half_pos hδ).le hε
    (Γ := fun q ↦ WalkFamilies.Γsh hD RW hG γb K ω q.1)
    (Γ' := fun q ↦ WalkFamilies.Γsh hD' RW hG γb K' ω' q.1)
    (fun q hY ↦ H.Γsh hG γb hE hn hsep hRX hRXW hδ hr hB₁ hε hCΓ hΦ hΦ' hK hK' heD q (hYA q hY) hY
      (hΓ q (hYA q hY)) (hΓ' _ hY)) fun q _ f c hc ↦ ?_
  obtain ⟨f, rfl⟩ := (sh.rowMapEquiv hE).surjective f
  have hc' : cm (sh.layerBond hE c) ∉ enl (eD q).1 0 := fun h ↦
    hc (((heD q).mem_enl_iff_of_ef_eq 0 (ef_initialFine_layerBond hE c)).1 h)
  rw [sub_apply, rowMapEquiv_apply, Pi.sub_apply,
    Γsh_hMul_apply_eq_zero hG γb hn.isFull hn.one_le q (fun _ ↦ hWDir_zero_of_not_mem0 hD) _ hc,
    ← rowMap_hMul hE (hn.biHbar_eq hE (heD q)), rowConj_rowMap, sub_zero]
  exact Γsh_hMul_apply_eq_zero hG γb hn.isFull_fine (Nat.succ_pos n) (eD q)
    (fun _ ↦ hWDir_zero_of_not_mem0 hD') f hc'

/-- **The error terms of the block inverses of close families are close** (Supplement
`lem:two-run-calculus`(ii); Core `lem:parametrix-walks`(i)): an error operator of `𝒴 ⊕ 𝒵`,
followed by `Γ_□h̄_□`.  The constant is without the small factor of the error terms. -/
theorem HasDefectBounds.errInvK (hn : sh.IsTorusStep n)
    (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hRXW : RX ≤ RW) (hδ : 0 < δ)
    (hr : A.toContSeq.r1 (1 / 4) (δ / 2) ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hε : 0 ≤ ε)
    {BX BΓ : ℝ} (hBX : 0 ≤ BX) (hBΓ : 0 ≤ BΓ) {bX : _ → ℝ} {bΓ : DCube hD' → ℝ}
    (hX : HasWalkBounds (dataKind A) (dataKind A) (A.ef ⁻¹' Y)
      (fun k : ErrIdx (Awalk hD RW ω) (Isq hD RW ω) RX ↦ Awalk hD RW ω k.1.1)
      (fun k Ψ ↦ WalkFamilies.errOp (WalkFamilies.Aterm hD hG γb K k.1.1 Ψ) (biHbar hD k.1.2.1.1)
        (biSsq hD k.1.2.1.1) k.1.2.2) Φ 2 BX (δ / 2) bX)
    (hΓ' : HasWalkBounds (dataKind sh.fine) (dataKind sh.fine) (sh.fine.ef ⁻¹' Y)
      (biW1 hD' RW RX hRXW)
      (fun q Ψ ↦ (WalkFamilies.Γsh hD' RW hG γb K' ω' q.1 Ψ).comp (hMul (biHbar hD' q.1))) Φ' (-2)
        BΓ (δ / 2) bΓ)
    (hB₁ : 0 ≤ B₁) (hBX' : 2 * (2 * countN2 A.L RW * B₁) ≤ BX)
    (H : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (Awalk hD RW ω) (Aterm hD hG γb K) (Awalk hD' RW ω') (Aterm hD' hG γb K') Φ Φ' 2 B₁ ε δ e d)
    (heD : ∀ q, IsSameCube sh q.1 (eD q).1) {dΓ : DCube hD → ℝ}
    (HΓ : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (biW1 hD RW RX hRXW)
      (fun q Ψ ↦ (WalkFamilies.Γsh hD RW hG γb K ω q.1 Ψ).comp (hMul (biHbar hD q.1)))
      (biW1 hD' RW RX hRXW)
      (fun q Ψ ↦ (WalkFamilies.Γsh hD' RW hG γb K' ω' q.1 Ψ).comp (hMul (biHbar hD' q.1))) Φ Φ' (-2)
      BΓ ε (δ / 2) eD dΓ) :
    AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (biErrW hD hRXW ω) (WilsonLoop.errInvK hG hD γb K ω) (biErrW hD' hRXW ω')
      (WilsonLoop.errInvK hG hD' γb K' ω') Φ Φ' 0 (walkProductConst A.L RW (δ / 2) * (BX * BΓ))
      (ε + ε) (δ / 4) := by
  have hκ := dataKind_blk_nonneg (N := N) A
  have hκ' := dataKind_blk_nonneg (N := N) sh.fine
  have hsem := (dataKind_isContinuousBlockSeminorm (N := N) (S := A)).hasSeminormBlocks
  have hI (q : DCube hD) (ι) : e ι ∈ Isq hD' RW ω' (eD q).1 ↔ ι ∈ Isq hD RW ω q.1 :=
    (H.walk ι).X_subset_enl_iff (heD q) _
  have HX := H.errOp hE hn hsep hB₁ hε heD hI hRXW (fun q ↦ hn.biHbar_eq hE (heD q))
    (abs_biHbar_le (hD := hD)) (abs_biHbar_le (hD := hD')) (s := biSsq hD)
    (s' := biSsq hD') fun q c ↦ by
      rw [biSsq, biSsq, ite_eq_left q.2, ite_eq_left (eD q).2]
      exact hn.mem_sBonds_iff hE (heD q) c
  have HX' := HX.mono_of_blk_nonneg hκ' hBX' hε (half_le_self hδ.le) le_rfl
  have h := HasDefectBounds.prodK hE hsep (half_pos hδ) (by positivity : 0 ≤ δ / 4) (by linarith)
    (by linarith) hr hn.vectorBlockSpacing_eq hn.vectorBlockSpacing_fine_eq
    (SeqDom.sp_pos A.Lpos n) hBX hBΓ hε hε hκ' dataKind_restCompat hκ hsem hX hΓ' HX' HΓ
  have h' := h.comp_injective (i := errProdIdx hRXW hn.isFull) (errProdIdx_injective hRXW hn.isFull)
    (i' := errProdIdx hRXW hn.isFull_fine) (e' := errIdxEquiv hn H.walk heD hI hRXW) fun _ ↦ rfl
  rw [add_neg_cancel] at h'
  refine ⟨_, _, { h' with majorant := fun q r s hs ↦ (h'.majorant q r s hs).trans_eq ?_ }⟩
  exact (mul_assoc _ _ _).symm

/-! ### The inverses of the two runs -/

/-- **The block inverses of close families are close** (Supplement `lem:two-run-calculus`(ii); Core
`lem:block-inverse-walks`(iv)), for large walk cubes: the error terms of each run are at most `θ`,
which is in the small regime of the Neumann series.  The constant `BΓ` bounds the local inverses and
their defects. -/
theorem AreCloseFamiliesAt.biPK (hn : sh.IsTorusStep n)
    (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hRX : 32 * A.L ≤ RX) (hRXW : RX ≤ RW) (hδ : 0 < δ)
    (hr : A.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ))
    (hRM₂ : 2 * (A.L : ℝ) ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hγb : 0 ≤ γb) (hB : 0 ≤ B)
    (hCΓ : 0 ≤ CΓ) (hε : 0 ≤ ε) (hB₁ : B₁ = B + (1 + Real.sqrt N) * γb * (A.L : ℝ) ^ 2)
    {BX BΓ θ : ℝ} (hBX : BX = 8 * (2 * countN2 A.L RW * B₁))
    (hBΓ : BΓ = CΓ + 2 * A.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * (countN2 A.L RW * B₁))
    (hθ : 0 < θ) (hθ₁ : 12 * (walkProductConst A.L RW (δ / 4) * θ) ≤ 1)
    (hτ : errSmallness A.L A.mM δ ≤ 1)
    (hτθ : walkProductConst A.L RW (δ / 2) *
      (8 * errSmallness A.L A.mM δ * (2 * countN2 A.L RW * B₁) * CΓ) ≤ θ)
    (hrad : ∀ i, ∀ c ∈ (ω i).cubes, c.2 ≤ 2) (hrad' : ∀ i, ∀ c ∈ (ω' i).cubes, c.2 ≤ 2)
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (A.ef ⁻¹' Y) Φ)
    (hΦ' : WalkFamilies.Admissible hD' RW 𝔔' (sh.fine.ef ⁻¹' Y) Φ')
    (hK : IsWalkFamily G (dataKind A) (dataKind A) 𝔔 B 2 δ ω b K)
    (hK' : IsWalkFamily G (dataKind sh.fine) (dataKind sh.fine) 𝔔' B 2 δ ω' b' K')
    (hΓ : ∀ q : DCube hD, enl q.1 (RX + 9) ⊆ A.ef ⁻¹' Y → HasBlockBound (dataKind A) (dataKind A)
      Φ.U (WalkFamilies.Γsh hD RW hG γb K ω q.1 Φ) Set.univ CΓ (-2) δ)
    (hΓ' : ∀ q : DCube hD', enl q.1 (RX + 9) ⊆ sh.fine.ef ⁻¹' Y →
      HasBlockBound (dataKind sh.fine) (dataKind sh.fine) Φ'.U
        (WalkFamilies.Γsh hD' RW hG γb K' ω' q.1 Φ') Set.univ CΓ (-2) δ)
    (h : AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω K
      ω' K' Φ Φ' 2 B ε δ) :
    AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
      (biPW hD hRXW ω) (WalkFamilies.biPK hG hD hRXW γb K ω) (biPW hD' hRXW ω')
      (WalkFamilies.biPK hG hD' hRXW γb K' ω') Φ Φ' (-2) (2 * BΓ)
      (ε + (ε + ε) / (θ / (walkProductConst A.L RW (δ / 2) * (BX * BΓ) + 1))) (δ / 8) := by
  have hκ := dataKind_blk_nonneg (N := N) A
  have hκ' := dataKind_blk_nonneg (N := N) sh.fine
  have hsem := (dataKind_isContinuousBlockSeminorm (N := N) (S := A)).hasSeminormBlocks
  have hN := countN2_nonneg A.L RW
  have hW := walkProductConst_nonneg A.L RW (δ / 2)
  have hc : 0 ≤ A.toContSeq.c1 (1 / 4) δ := c1_nonneg _ _
  have hBB : B ≤ B₁ := by rw [hB₁]; exact le_add_of_nonneg_right (by positivity)
  have hB₁₀ := hB.trans hBB
  have hBX₀ : 0 ≤ BX := by rw [hBX]; positivity
  have hdΓ : 0 ≤ 2 * A.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * (countN2 A.L RW * B₁) := by positivity
  have hBΓ₀ : 0 ≤ BΓ := by rw [hBΓ]; positivity
  have hr₁ {t : ℝ} (ht : δ / 4 ≤ t) :
      A.toContSeq.r1 (1 / 4) t ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) :=
    (r1_anti _ (by positivity) (by positivity) ht).trans hr
  obtain ⟨eD, heD⟩ := hn.exists_cubeEquiv (hD := hD) (hD' := hD')
  obtain ⟨e, d, H⟩ := h.Aterm hG γb hE hn
  have H₁ := H.mono_of_blk_nonneg hκ' hBB hε le_rfl le_rfl
  -- the local inverses
  have hK₀ := (hasWalkBounds_Γsh hG hRXW γb hn.isFull hn.one_le hCΓ hδ.le hΓ
    fun q ↦ abs_biHbar_le (hD := hD) q.1).mono hκ (B' := BΓ)
      (by rw [hBΓ]; exact le_add_of_nonneg_right hdΓ) (by linarith : δ / 4 ≤ δ)
  have hsingle {g : DCube hD → LBond A → ℝ} {g' : DCube hD' → LBond sh.fine → ℝ}
      (hg' : ∀ q c, g' (eD q) (sh.layerBond hE c) = g q c) (hg : ∀ q c, |g q c| ≤ 1) :=
    (H₁.single_Γsh hG γb hE hn hsep hRX hRXW hδ (hr₁ (by linarith)) hB₁₀ hε hCΓ hΦ hΦ' hK hK'
      heD hΓ hΓ' hg' hg).mono_of_blk_nonneg hκ' (B₂ := BΓ)
        (by rw [hBΓ]; exact le_add_of_nonneg_left hCΓ) hε le_rfl le_rfl
  have H₀ := (hsingle (g := fun q ↦ biHbar hD q.1) (g' := fun q ↦ biHbar hD' q.1)
    (fun q ↦ hn.biHbar_eq hE (heD q))
    fun q ↦ abs_biHbar_le (hD := hD) q.1).mono_of_blk_nonneg hκ' le_rfl hε
      (by linarith : δ / 4 ≤ δ / 2) le_rfl
  have HΓ := hsingle (g := fun _ _ ↦ 1) (g' := fun _ _ ↦ 1) (fun _ _ ↦ rfl) fun _ _ ↦ by simp
  have hΓB := (hasWalkBounds_Γsh hG hRXW γb hn.isFull_fine (Nat.succ_pos n) hCΓ hδ.le hΓ'
    (g := fun _ _ ↦ 1) fun _ _ ↦ by simp).mono hκ' (B' := BΓ)
      (by rw [hBΓ]; exact le_add_of_nonneg_right hdΓ) (half_le_self hδ.le)
  simp only [hMul_one, ContinuousLinearMap.id_comp] at HΓ hΓB
  -- the error terms
  obtain ⟨bX, hX⟩ := hasWalkBounds_errOp_Aterm hG (RX := RX) hRXW γb hn.isFull hsep hγb hδ hB hRM₂
    hrad hK hΦ
  rw [← hB₁] at hX
  have HΘ := H₁.errInvK hG γb hE hn hsep hRXW hδ (hr₁ (by linarith)) hε hBX₀ hBΓ₀
    (hX.mono hκ (by rw [hBX]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      le_rfl)
    hΓB hB₁₀ (by rw [hBX]; nlinarith [mul_nonneg hN hB₁₀]) heD HΓ
  obtain ⟨bA, hΘA⟩ := hasWalkBounds_errInvK hG hRXW γb hn.isFull hn.one_le hsep hγb hδ hB hCΓ hRM₂
    (hr₁ (by linarith)) hrad hK hΦ hΓ
  obtain ⟨bB, hΘB⟩ := hasWalkBounds_errInvK hG hRXW γb hn.isFull_fine (Nat.succ_pos n) hsep hγb hδ
    hB hCΓ hRM₂ (hr₁ (by linarith)) hrad' hK' hΦ' hΓ'
  set T := walkProductConst A.L RW (δ / 2) * (BX * BΓ)
  have hT : 0 < T + 1 := by positivity
  have HΘ' := (HΘ.mono hκ' (B₂ := T + 1) (by linarith) (by positivity) le_rfl le_rfl).rescale
    (div_pos hθ hT)
  rw [div_mul_cancel₀ _ hT.ne'] at HΘ'
  -- the series
  have hS := AreCloseFamiliesAt.sum_prodK_serK hn hsep (by positivity) hr hBΓ₀ hθ.le hε
    (by positivity) hθ₁ hκ' dataKind_restCompat hsem hsem hK₀
    (hΘA.mono hκ (by rwa [← hB₁]) le_rfl) (hΘB.mono hκ' (by rw [← hB₁] at *; exact hτθ) le_rfl)
    ⟨eD, _, H₀⟩ HΘ'
  rw [show δ / 4 / 2 = δ / 8 by ring] at hS
  set eA := Equiv.ofBijective _ (parSplit_bijective (biW1 hD RW RX hRXW) (biErrW hD hRXW ω))
  set eB := Equiv.ofBijective _ (parSplit_bijective (biW1 hD' RW RX hRXW) (biErrW hD' hRXW ω'))
  refine hS.reindex eA.symm eB.symm (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_
  · obtain ⟨x, rfl⟩ := eA.surjective i
    rw [eA.symm_apply_apply]
    exact biPW_parSplit hD hRXW ω x
  · obtain ⟨x, rfl⟩ := eB.surjective i
    rw [eB.symm_apply_apply]
    exact biPW_parSplit hD' hRXW ω' x
  · obtain ⟨x, rfl⟩ := eA.surjective i
    rw [eA.symm_apply_apply]
    exact biPK_parSplit hG hD hRXW γb K ω x
  · obtain ⟨x, rfl⟩ := eB.surjective i
    rw [eB.symm_apply_apply]
    exact biPK_parSplit hG hD' hRXW γb K' ω' x

/-- **The block inverses of close families are close** (Supplement `lem:two-run-calculus`(ii) for
the parametrix of Core `lem:block-inverse-walks`), on the torus.  The walks of `𝒴` have cubes of
radii at most `2`, and the local inverses `Γ_□` have the block bound `C_Γ` with the rate `δ` in
both runs for the cubes of `Y`; both are assumed here (expected from Core
`lem:block-inverse-walks`(ii)).  The walk cubes have to be large, but neither the rate `δ'` nor the
constant `C` of the closeness depends on their size `L ^ mM`. -/
theorem exists_close_biPK (G : GaugeGroup N) (hG : G.LieInput) (L RW RX : ℕ) (hL : 28 ≤ L)
    (hRX : 32 * L ≤ RX) (hRXW : RX ≤ RW) (γb δ CΓ B : ℝ) (hγb : 0 < γb) (hδ : 0 < δ) (hCΓ : 0 ≤ CΓ)
    (hB : 0 ≤ B) :
    ∃ mw : ℕ, ∃ δ' > 0, ∃ C > 0, ∀ mM ≥ mw, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ}
      {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))}
      {hD : GridDirichlet A hM hR ΩD} {hD' : GridDirichlet sh.fine hM hR ΩD}
      [Fact (A.IsWide ΩD)] [Fact (sh.fine.IsWide ΩD)], A.L = L → A.mM = mM → sh.IsTorusStep n →
      27 * ((20 + 2 * RW) * A.L) ≤ A.R →
    ∀ {I J : Type} {ω : I → RWalk hD RW} {ω' : J → RWalk hD' RW}
      {K : I → Quad A N → (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond A → Matrix (Fin N) (Fin N) ℂ)}
      {K' : J → Quad sh.fine N → (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)}
      {𝔔 𝔔'} {b : I → ℝ} {b' : J → ℝ}
      {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {ε : ℝ}, 0 ≤ ε →
      (∀ i, ∀ c ∈ (ω i).cubes, c.2 ≤ 2) → (∀ i, ∀ c ∈ (ω' i).cubes, c.2 ≤ 2) →
      WalkFamilies.Admissible hD RW 𝔔 (A.ef ⁻¹' Y) Φ →
      WalkFamilies.Admissible hD' RW 𝔔' (sh.fine.ef ⁻¹' Y) Φ' →
      IsWalkFamily G (dataKind A) (dataKind A) 𝔔 B 2 δ ω b K →
      IsWalkFamily G (dataKind sh.fine) (dataKind sh.fine) 𝔔' B 2 δ ω' b' K' →
      (∀ q : DCube hD, enl q.1 (RX + 9) ⊆ A.ef ⁻¹' Y → HasBlockBound (dataKind A) (dataKind A)
        Φ.U (Γsh hD RW hG γb K ω q.1 Φ) Set.univ CΓ (-2) δ) →
      (∀ q : DCube hD', enl q.1 (RX + 9) ⊆ sh.fine.ef ⁻¹' Y → HasBlockBound (dataKind sh.fine)
        (dataKind sh.fine) Φ'.U (Γsh hD' RW hG γb K' ω' q.1 Φ') Set.univ CΓ (-2) δ) →
      ∀ hE : sh.E = Set.univ,
      AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω K ω'
        K' Φ Φ' 2 B ε δ →
      AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
        (biPW hD hRXW ω) (biPK hG hD hRXW γb K ω) (biPW hD' hRXW ω') (biPK hG hD' hRXW γb K' ω')
        Φ Φ' (-2) C (C * ε) δ' := by
  have hN := countN2_nonneg L RW
  have hW := walkProductConst_nonneg L RW (δ / 2)
  -- the constants, which depend on `L`, `R_W`, `γ_b`, `δ`, `C_Γ` and `B` only
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B + (1 + Real.sqrt N) * γb * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hB₁₀ : 0 ≤ B₁ := by rw [hB₁]; positivity
  obtain ⟨BX, hBX⟩ : ∃ BX, BX = 8 * (2 * countN2 L RW * B₁) := ⟨_, rfl⟩
  obtain ⟨BΓ, hBΓ⟩ : ∃ BΓ, BΓ = CΓ + 2 * (2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 4 * δ)) *
    (1 / 4 * δ)⁻¹ ^ 4) ^ 2 * CΓ ^ 2 * (countN2 L RW * B₁) := ⟨_, rfl⟩
  have hBX₀ : 0 ≤ BX := by rw [hBX]; positivity
  have hBΓ₀ : 0 ≤ BΓ := by rw [hBΓ]; positivity
  obtain ⟨θ, hθ, hθ₁⟩ := exists_small_regime _ (walkProductConst_nonneg L RW (δ / 4))
  obtain ⟨T, hT⟩ : ∃ T, T = walkProductConst L RW (δ / 2) * (BX * BΓ) + 1 := ⟨_, rfl⟩
  have hT₀ : 0 < T := by rw [hT]; positivity
  -- the threshold of the walk cubes
  have hτ := tendsto_errSmallness (L := L) (by omega) hδ
  have hτ' : Filter.Tendsto (fun m ↦ walkProductConst L RW (δ / 2) *
      (8 * errSmallness L m δ * (2 * countN2 L RW * B₁) * CΓ)) Filter.atTop (nhds 0) := by
    simpa using (((hτ.const_mul 8).mul_const (2 * countN2 L RW * B₁)).mul_const CΓ).const_mul
      (walkProductConst L RW (δ / 2))
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < L))
  obtain ⟨mw, hmw⟩ := Filter.eventually_atTop.1 ((hτ.eventually_le_const zero_lt_one).and
    ((hτ'.eventually_le_const hθ).and (hpow.eventually_ge_atTop
      (max 1 ((16 * Real.log L + 4) / (1 / 4 * (δ / 4)))))))
  refine ⟨mw, δ / 8, by positivity, 2 * BΓ + (1 + 2 * (T / θ)), by positivity, fun mM hmM ↦ ?_⟩
  rintro A sh n hM hR ΩD hD hD' _ _ rfl rfl hn hsep I J ω ω' K K' 𝔔 𝔔' b b' Y Φ Φ' ε hε hrad hrad'
    hΦ hΦ' hK hK' hΓ hΓ' hE h
  obtain ⟨h₁, h₂, h₃⟩ := hmw A.mM hmM
  have hRpos : (A.L : ℝ) ^ A.mM ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (by omega : 0 < A.R)
  have hRM₂ : 2 * (A.L : ℝ) ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 2 * A.L ≤ A.R * A.L ^ A.mM)
  have H := h.biPK hG γb hE hn hsep hRX hRXW hδ (h₃.trans hRpos) hRM₂ hγb.le hB hCΓ hε hB₁ hBX hBΓ
    hθ (hθ₁ hθ.le le_rfl) h₁ h₂ hrad hrad' hΦ hΦ' hK hK' hΓ hΓ'
  rw [← hT] at H
  have hTθ : 0 < T / θ := div_pos hT₀ hθ
  refine H.mono (dataKind_blk_nonneg sh.fine) (by linarith) (by positivity) le_rfl ?_
  have e : ε + (ε + ε) / (θ / T) = (1 + 2 * (T / θ)) * ε := by field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) hε

end CoreLean.WilsonLoop
