module

public import CoreLean.RetainedUnitLatticeLandau
public import CoreLean.RetainedPlaquetteFieldsReblock

@[expose] public section

/-! # `thm:unit-lattice`(i), Stage B: the Landau theorem through the reblocked sequence (F561)

The Landau theorem is applied to `S_R = retainedBaseReblock S m`, which has the separation `R L^{mM − m}`, and its
conclusions are transferred to `S` by `RetainedUnitReblockTransfer` (`landau_side_reblock`). The hypothesis
`R₁ ≤ R` of `landau_side` is replaced by `R₁ L^m ≤ R L^{mM}`, which the core's conditions on the block size give. -/

open scoped Matrix.Norms.L2Operator Matrix


namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- The continuous sequence of the reblock is that of `S`: they differ only in `RM`, which is the same number. -/
lemma reblock_toContSeq (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) :
    (retainedBaseReblock S m hm hC).toContSeq = S.toContSeq := by
  have hprod := RetainedVariational.retained_plaquette_reblock_product S hm hC
  unfold SeqDom.toContSeq
  congr 1
  exact_mod_cast hprod

omit [NeZero N] in
/-- The discrete sequence of domains of the reblock is that of `S` (only `RM` differs, by the same number). -/
lemma reblock_toDomSeq (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) :
    (retainedBaseReblock S m hm hC).toDomSeq = S.toDomSeq := by
  have hprod := RetainedVariational.retained_plaquette_reblock_product S hm hC
  unfold SeqDom.toDomSeq
  congr 1
  exact_mod_cast hprod

omit [NeZero N] in
lemma reblock_dB (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (y z : Bp (retainedBaseReblock S m hm hC)) :
    dB (retainedBaseReblock S m hm hC) y z = dB S y z := by
  unfold dB SeqDom.dF
  rw [reblock_toContSeq S m hm hC]
  rfl

omit [NeZero N] in
/-- The minimiser kernel bounds through the reblock, at a configuration `V` with the background `U`. -/
lemma reblock_minimiserKernelBounds' (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U V : Config N (SequenceAverages.N0 S))
    (H : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)) {δ B : ℝ} {Bβ : ℝ → ℝ}
    (h : RetainedLandauMinimiserKernelBounds (S := retainedBaseReblock S m hm hC) (G := G) ΩD U V H δ B Bβ) :
    RetainedLandauMinimiserKernelBounds (S := S) (G := G) ΩD U V H δ B Bβ := by
  have key : (dB (retainedBaseReblock S m hm hC) : Bp S → Bp S → ℝ) = dB S :=
    funext fun y => funext fun z => reblock_dB S m hm hC y z
  unfold RetainedLandauMinimiserKernelBounds at h ⊢
  rw [key] at h
  simp only [reblock_toDomSeq S m hm hC] at h
  simp only at h ⊢
  intro y p Z hZ
  obtain ⟨h1, h2⟩ := h y p Z hZ
  refine ⟨h1, fun β β₀ hβ hββ hβ1 ζ Z₀ Zβ hZ0 hZβ hcut i κ b => h2 β β₀ hβ hββ hβ1 ζ Z₀ Zβ hZ0 hZβ ?_ i κ b⟩
  exact ⟨hcut.1, hcut.2, hcut.3⟩

omit [NeZero N] in
lemma reblock_minimiserKernelBounds (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (H : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)) {δ B : ℝ} {Bβ : ℝ → ℝ}
    (h : RetainedLandauMinimiserKernelBounds (S := retainedBaseReblock S m hm hC) (G := G) ΩD U U H δ B Bβ) :
    RetainedLandauMinimiserKernelBounds (S := S) (G := G) ΩD U U H δ B Bβ :=
  reblock_minimiserKernelBounds' S m hm hC ΩD U U H h

/-- **The Landau side through the reblock**: the conclusions of `landau_side` for a sequence `S` whose reblock to the
block size `L^m` satisfies the hypotheses of the Landau theorem. The numbers depend on `L` and `G` only. -/
theorem landau_side_reblock {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧ ∃ Bβ : ℝ → ℝ,
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → M₁ ≤ S.L ^ m → R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ m * α₀ + γ ≤ a₂ →
      RetainedPropagatorInvertible hG ΩD U ∧
      IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U (current (aC S) hG U))) ∧
      IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
        (retainedLayerGreenKernel hG U (dirichletG1 hG ΩD U (current (aC S) hG U)) (ΩD := ΩD))) ∧
      RetainedLandauCurrentClauses hG ΩD U (current (aC S) hG U) ∧
      (∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) →
        (∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD → μ c = 0) →
        ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD,
          Qseq S (fun _ => True) logM U (dirichletH1 hG ΩD U (current (aC S) hG U) μ) c = μ c) ∧
      (∀ A C, pairForm1 (aC S) (dirichletG1 hG ΩD U (current (aC S) hG U) A) C =
        pairForm1 (aC S) A (dirichletG1 hG ΩD U (current (aC S) hG U) C)) ∧
      (∀ A ∈ retainedRealForms hG ΩD,
        0 ≤ (pairForm1 (aC S) (dirichletG1 hG ΩD U (current (aC S) hG U) A) A).re) ∧
      (∀ c : ℝ, (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ * dB S y z)) ≤ c) →
        ∀ u : Form1 N (SequenceAverages.N0 S),
          ‖∑ x, ∑ i, ntr (u i x * dirichletG1 hG ΩD U (current (aC S) hG U) u i x)‖ ≤
            (N : ℝ) ^ 2 * (B * c) * ∑ x, vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x)) ∧
      (∀ (y : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ RetainedUnit.blockC S y →
        ∀ (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
        (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ RetainedUnit.blockC S p → ‖A j z‖ ≤ M) →
        ‖dirichletDelta2 hG ΩD U (current (aC S) hG U) A i x‖ ≤ B * γ * (a0 S * aB S y)⁻¹ ^ 2 * M) ∧
      RetainedLandauMinimiserKernelBounds (G := G) ΩD U U (dirichletH1 hG ΩD U (current (aC S) hG U)) δ B Bβ := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, hside⟩ := landau_side hG hT
  refine ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, ?_⟩
  intro S m hm hL hM hRm hϱ h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hprod := RetainedVariational.retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hR : R₁ ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R := by
    show R₁ ≤ S.R * S.L ^ (S.mM - m)
    have hLpos : 0 < S.L ^ m := pow_pos S.Lpos _
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m) * S.L ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [e] at hRm
    exact le_of_mul_le_mul_right hRm hLpos
  have hϱ' : ϱb ≤ (((retainedBaseReblock S m hm (retained_base_cells hm)).R *
      (retainedBaseReblock S m hm (retained_base_cells hm)).L ^
        (retainedBaseReblock S m hm (retained_base_cells hm)).mM : ℕ) : ℝ) := by
    rw [hprod]; exact hϱ
  obtain ⟨hInv, hK, hL', hC, hQ, hsym, hpos, hcell, hvert, hMin⟩ :=
    hside (retainedBaseReblock S m hm (retained_base_cells hm)) hL hM hR hϱ' h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg
      hJ hJγ hsmall
  have eOp := reblock_dirichletG1Operator hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  have eG1 := reblock_dirichletG1 hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  have eH1 := reblock_dirichletH1 hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  have eD2 := reblock_dirichletDelta2 hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  refine ⟨reblock_propagatorInvertible hG S m hm _ ΩD U hInv, ?_, ?_,
    reblock_currentClauses hG S m hm _ ΩD U _ hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eOp]; exact hK
  · rw [← eG1]; exact hL'
  · rw [← eH1]; exact hQ
  · rw [← eG1]; exact hsym
  · rw [← eG1]; exact hpos
  · rw [← eG1]; exact hcell
  · rw [← eD2]; exact hvert
  · rw [← eH1]
    exact reblock_minimiserKernelBounds S m hm _ ΩD U _ hMin

open Classical in
/-- **`thm:unit-lattice`(i), Stage B**: Stage A with the Landau theorem applied to the old sequence regarded with
the block size `L^m` (F561): no hypothesis `R₁ ≤ R`; instead `R₁L^m ≤ RL^{mM}` and the regularity of `U` at the block
size `L^m` (`lem:plaquette-fields`). The numbers `a₂, δ, B₁` depend on `L` and `G` only. -/
theorem unit_lattice_i_stageB {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B₁ : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B₁ ∧
    ∀ (S : SeqDom) {n : ℕ} (hn : n < S.k) (m : ℕ) (hm : m ≤ S.mM), S.L = L → M₁ ≤ S.L ^ m →
      R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m < S.L ^ S.mT →
    ∀ (ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))),
      (retainedBaseReblock (oldSeq S n) m hm (retained_base_cells (S := oldSeq S n) hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m)
        (hR : 12 * S.L ≤ (retainedBaseReblock (oldSeq S n) m hm (retained_base_cells (S := oldSeq S n) hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock (oldSeq S n) m hm (retained_base_cells (S := oldSeq S n) hm))
          hM hR ΩD) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * Lattices.sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 (oldSeq S n))) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock (oldSeq S n) m hm (retained_base_cells (S := oldSeq S n) hm)).toDomSeq.RegWide G m U α₀
        Set.univ →
      (∀ i x, current (aC (oldSeq S n)) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ m * α₀ + γ ≤ a₂ →
    ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n)),
      (∀ ρ z, B ρ z ∈ G.lie) →
      (∀ c, (Qseq (oldSeq S n) (fun _ => True) logM U
        (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)) c)ᴴ =
        Qseq (oldSeq S n) (fun _ => True) logM U
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)) c) →
      (∀ x, (SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
        (Ds1L (aC (oldSeq S n)) U
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B))) x)ᴴ =
        SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
        (Ds1L (aC (oldSeq S n)) U
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B))) x) →
      (∀ i x, dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B) i x ∈ G.lie) →
      (∀ A ∈ retainedRealForms (S := oldSeq S n) hG ΩD, piF1 hG ((oldSeq S n).ef ⁻¹' ΩD)
        (dirichletG1Operator (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) A) ∈
          retainedRealForms (S := oldSeq S n) hG ΩD) →
    ∀ {c : ℝ}, 0 ≤ c → (∀ y : Bp (oldSeq S n), ∑ z : Bp (oldSeq S n), Real.exp (-(δ * dB (oldSeq S n) y z)) ≤ c) →
    ∀ {ε K₁ K₃ K₄ K₆ γ' : ℝ}, 0 ≤ ε → 0 ≤ K₁ → 0 ≤ K₃ → 0 ≤ K₄ → 0 ≤ K₆ →
      |(pairForm1 (aC (oldSeq S n))
        (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B))
        (hessPL hG (oldSeq S n) U
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)))).re| +
      |(pairForm1 (aC (oldSeq S n))
        (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B))
        (dirichletDelta2 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)))).re| ≤
        K₃ * ε * wnorm (oldSeq S n)
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)) →
      Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 ≤
        (81 / 64) * (pair2 (aC (oldSeq S n))
          (D1 (aC (oldSeq S n)) U
            (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)))
          (D1 (aC (oldSeq S n)) U
            (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)))).re +
          K₁ * ε ^ 2 * wnorm (oldSeq S n)
            (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B)) →
      0 ≤ (G2 S n σ.Vref B).re →
      (γ' - K₄ * ε) * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        8 * (Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 + (G2 S n σ.Vref B).re) →
      |(-(2 * pairForm1 (aC (oldSeq S n))
          (dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)
            (embB S n (σ.hmap fun c => σ.Ct2 B c))) (current (aC (oldSeq S n)) hG U))).re| ≤
        K₆ * ε * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) →
      (N : ℝ) ^ 2 * (B₁ * c) * ((81 / 64) * K₃ * ε + K₁ * ε ^ 2) ≤ 1 / 2 →
      K₄ * ε / 16 + (N : ℝ) ^ 2 * (B₁ * c) * ((81 / 64) * K₃ * ε + K₁ * ε ^ 2) / 2 + K₆ * ε ≤ γ' / 32 →
      γ' / 32 * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B).re := by
  obtain ⟨a₂, δ, B₁, ha₂, hδ, hB₁, Bβ, hside⟩ := landau_side_reblock hG hT
  refine ⟨a₂, δ, B₁, ha₂, hδ, hB₁, ?_⟩
  intro S n hn m hm hL hM hRm hϱ h10 ΩD hW hD hΩD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall rM σ B hBlie hQH hRH hreal
    hTop c hc0 hsum ε K₁ K₃ K₄ K₆ γ' hε hK₁ hK₃ hK₄ hK₆ hΔ hcirc hGs hpairs hcur hs0 hs
  obtain ⟨hInv, hK, hL', hC, hQ, hsym, hpos, hcell, -, -⟩ :=
    hside (oldSeq S n) m hm hL hM hRm hϱ h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hQA := hQ (embB S n B) (fun c => GaugeGroup.lie_subset_lieC (embB_mem_lie S n hBlie c))
    (fun c hc => embB_supp S hn ΩD hΩD B c hc)
  have hCG : 0 ≤ (N : ℝ) ^ 2 * (B₁ * c) := by positivity
  exact unit_lattice_i_core hG S hn ΩD hΩD U σ B hBlie hInv hC hK hL' hQA hQH hRH hreal hTop hsym hpos hCG
    (hcell c hsum) hε hK₁ hK₃ hK₄ hK₆ hΔ hcirc hGs hpairs hcur hs0 hs

end RetainedUnit
end CoreLean
