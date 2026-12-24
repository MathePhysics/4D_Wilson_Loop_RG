module

public import CoreLean.RetainedUnitReblockTransfer

@[expose] public section

/-! # `thm:unit-lattice`(i): the Landau theorem at the background

`RetainedLandauOperatorsAt` at `X = 0` (where `V = e^{i·0}U = U`) unpacked into the inputs of `unit_lattice_i_core`
(`landau_at_zero`). -/

open scoped Matrix.Norms.L2Operator Matrix

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

lemma moveC_truncD_zero (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) :
    AverageHolo.moveC U (SFBounds.truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S))) = U := by
  have : SFBounds.truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
    funext μ x; simp [SFBounds.truncD]
  rw [this, RelativeAverage.moveC_zero]

/-- **The Landau theorem at `X = 0`**, unpacked: the invertibility, the units, the current clauses, the vertex bound
of `Δ^{(2)}`, the bounds of `F₁ = G₁` and of `H₁`, and `QH₁ν = ν` on the retained bonds. -/
theorem landau_at_zero (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (h : RetainedLandauOperatorsAt hG ΩD U 0 J γ δ B Bβ Bmix) :
    RetainedPropagatorInvertible hG ΩD U ∧
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U J)) ∧
    IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG ΩD U J) (ΩD := ΩD))) ∧
    (∀ (y : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ RetainedUnit.blockC S y →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
      (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ RetainedUnit.blockC S p → ‖A j z‖ ≤ M) →
      ‖dirichletDelta2 hG ΩD U J A i x‖ ≤ B * γ * (a0 S * aB S y)⁻¹ ^ 2 * M) ∧
    (∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
      RetainedLandauGreenBounds U U (dirichletG1 hG ΩD U J) δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀)) ∧
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U U (dirichletH1 hG ΩD U J) δ B Bβ ∧
    (∀ (ν : BlockFormDirichlet.retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ), (∀ p, ν p ∈ G.lieC) →
      ∀ c : BlockFormDirichlet.retainedLayerBonds S ΩD,
        Qseq S (fun _ => True) logM U (dirichletH1 hG ΩD U J (BlockFormDirichlet.extendLayerData S ν)) c.val = ν c) ∧
    RetainedLandauCurrentClauses hG ΩD U J := by
  have hV := moveC_truncD_zero S ΩD U
  simp only [RetainedLandauOperatorsAt, hV] at h
  obtain ⟨⟨hInv, -, hK, -, hL, -⟩, hvert, ⟨hGreen, -, -, -, hMin⟩, hQ, hC⟩ := h
  exact ⟨hInv, hK, hL, hvert, fun β₀ ε h1 h2 h3 h4 => (hGreen β₀ ε h1 h2 h3 h4).2, hMin,
    fun ν hν c => (hQ ν hν c).2, hC⟩

omit [NeZero N] in
/-- A function on the layer bonds vanishing off the retained ones is the extension of its restriction. -/
lemma extendLayerData_restrict (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
    (μ : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (hμ : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD → μ c = 0) :
    BlockFormDirichlet.extendLayerData S (fun c : BlockFormDirichlet.retainedLayerBonds S ΩD => μ c.val) = μ := by
  classical
  funext c
  unfold BlockFormDirichlet.extendLayerData
  split_ifs with hc
  · rfl
  · exact (hμ c hc).symm

/-- **`QH₁μ = μ` on the retained bonds** for `μ` with values in `𝔤^c` vanishing off them (the gauge identity of `H₁`). -/
lemma QH1_eq (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S))
    (hQ : ∀ (ν : BlockFormDirichlet.retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ), (∀ p, ν p ∈ G.lieC) →
      ∀ c : BlockFormDirichlet.retainedLayerBonds S ΩD,
        Qseq S (fun _ => True) logM U (dirichletH1 hG ΩD U J (BlockFormDirichlet.extendLayerData S ν)) c.val = ν c)
    (μ : LBond S → Matrix (Fin N) (Fin N) ℂ) (hμ : ∀ c, μ c ∈ G.lieC)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD → μ c = 0) :
    ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U (dirichletH1 hG ΩD U J μ) c = μ c := by
  intro c hc
  have h := hQ (fun c => μ c.val) (fun p => hμ p.val) ⟨c, hc⟩
  rwa [extendLayerData_restrict S ΩD μ hsupp] at h

/-- **`G₁` is symmetric and nonnegative on the real supported forms** (the current clauses at a gauge field). -/
lemma G1_sym_pos (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (hC : RetainedLandauCurrentClauses hG ΩD U (current (aC S) hG U)) (hU : LatticeKappa.IsGField G U) :
    (∀ A C, pairForm1 (aC S) (dirichletG1 hG ΩD U (current (aC S) hG U) A) C =
      pairForm1 (aC S) A (dirichletG1 hG ΩD U (current (aC S) hG U) C)) ∧
    (∀ A ∈ retainedRealForms hG ΩD,
      0 ≤ (pairForm1 (aC S) (dirichletG1 hG ΩD U (current (aC S) hG U) A) A).re) := by
  obtain ⟨hsym, hpos, -⟩ := (hC rfl).2.2.2.2 hU
  have hmem : dirichletG1 hG ΩD U (current (aC S) hG U) ∈
      ({dirichletGpi S hG ⟨fun _ => True, logM, U, current (aC S) hG U, 1, S.ef ⁻¹' ΩD⟩,
        dirichletG1 hG ΩD U (current (aC S) hG U)} : Set (Module.End ℂ (Form1 N (SequenceAverages.N0 S)))) :=
    Set.mem_insert_of_mem _ rfl
  refine ⟨hsym _ hmem, fun A hA => ?_⟩
  by_cases h0 : A = 0
  · subst h0; simp
  · exact (hpos _ hmem A hA.1 hA.2 h0).le

/-- **The Landau side of `thm:unit-lattice`(i)** at a background `(U, J(U))` of a sequence satisfying the hypotheses
of the Landau theorem: invertibility, the units, the current clauses, `QH₁ = I` on the retained bonds, `G₁` symmetric
and nonnegative, the test of Schur for `G₁` (`hcell`, `C_G = N²Bc`), the vertex bound of `Δ^{(2)}`, and the kernel
bounds of `H₁`. The numbers `δ, B, a₂` depend on `L` and `G` only. -/
theorem landau_side {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧ ∃ Bβ : ℝ → ℝ,
    ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ S.mM * α₀ + γ ≤ a₂ →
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
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, -, -, -, -, -, -, Bβ, Bmix, hBpos, hall⟩ := hT
  refine ⟨a₂, δ, B, ha₂, hδ, hB, Bβ, ?_⟩
  intro S hL hM hR hϱ h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hcov : RegCovFieldOn S Set.univ U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have h := hall S hL hM hR hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg 0 (current (aC S) hG U) 0 γ le_rfl hγ hcov
    (fun _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hJ hJγ (by simpa using hsmall)
  obtain ⟨hInv, hK, hL', hvert, hGreen, hMin, hQ, hC⟩ := landau_at_zero hG S ΩD U _ h
  obtain ⟨hsym, hpos⟩ := G1_sym_pos hG S ΩD U hC hUG
  refine ⟨hInv, hK, hL', hC, fun μ hμ hsupp => QH1_eq hG S ΩD U _ hQ μ hμ hsupp, hsym, hpos, ?_, hvert, hMin⟩
  intro c hsum u
  exact green_cell_le S U U _ (hGreen 0 1 le_rfl one_pos one_pos le_rfl) hB hsym hsum u

/-- **The reality of the operators at a real background** (the chain of the Landau theorem's reality clauses):
`G_π`, `H_π`, `G₁op` (`hTop`), `G₁`, `H₁` preserve the real supported forms, from the reality of the averages, of the
current, and of the remainder maps. -/
theorem reality_chain (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S))
    (hV : LatticeKappa.IsGField G V) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (SFBounds.Wf S V y x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hInv : RetainedPropagatorInvertible hG ΩD V)
    (hKπ : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (SFBounds.DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
        dirichletDeltaPi S hG ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩)))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hLπ : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V (dirichletGpi S hG ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩) (ΩD := ΩD))))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V (dirichletG1 hG ΩD V J) (ΩD := ΩD))))
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (h2 : ∀ c, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True) logM V c) 0)
    (hC2 : ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM V A B c ∈ G.lie) :
    (∀ A ∈ retainedRealForms hG ΩD,
      piF1 hG (S.ef ⁻¹' ΩD) (dirichletG1Operator hG ΩD V J A) ∈ retainedRealForms hG ΩD) ∧
    (∀ ν : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, ν c ∈ G.lie) →
      dirichletH1 hG ΩD V J ν ∈ retainedRealForms hG ΩD) := by
  set P := piF1 hG (S.ef ⁻¹' ΩD)
  have hPP : ∀ A, P (P A) = P A := fun A => piF1_idem hG (S.ef ⁻¹' ΩD) A
  have hQ' : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie :=
    fun A hA c => hQ A hA.2 c
  -- `G_π` preserves the real supported forms
  have hTπ : ∀ A ∈ retainedRealForms hG ΩD, P ((SFBounds.DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      (aC_ne S) - dirichletDeltaPi S hG ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩) (P A)) ∈
        retainedRealForms hG ΩD := by
    intro A hA
    have h1 := retained_landau_uncorrected_precision_real hG ΩD V hV hW hInv.1 hInv.2.1 hQ A hA.2
    have h2' := retained_landau_deltaPi_mem_lie hG ΩD V J hV.gauge hW hInv.1 hInv.2.1 hJ (P A)
      (fun i x => (show P A i x ∈ G.lie from by rw [hA.1]; exact hA.2 i x).1)
    refine ⟨by rw [LinearMap.sub_apply, map_sub, map_sub, hPP, hPP], fun i x => ?_⟩
    rw [LinearMap.sub_apply, map_sub]
    show (P _ - P _) i x ∈ G.lie
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg]
    exact hG.add_mem _ (h1 i x) _ (G.neg_mem_lie (h2' i x))
  have hGπ := retainedFluctuation_cinv_mem_real hG ΩD V _ hKπ hTπ
  have hH : ∀ v : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, v c ∈ G.lie) →
      ∀ i x, dirichletHpi hG ΩD V J v i x ∈ G.lie := fun v hv i x =>
    (retainedFluctuation_Hpi_real hG ΩD V J hLπ hQ' hGπ v hv).2 i x
  -- `G₁op` (`hTop`)
  have hTop : ∀ A ∈ retainedRealForms hG ΩD, P (dirichletG1Operator hG ΩD V J A) ∈ retainedRealForms hG ΩD := by
    intro A hA
    have h := retained_landau_corrected_precision_real hG ΩD V J hV hVc hW hInv.1 hInv.2.1 hQ hJ h2 hC2 hH A hA.2
    simp only at h
    rw [hA.1] at h
    exact ⟨hPP _, h⟩
  refine ⟨hTop, fun ν hν => ?_⟩
  have hT1 : ∀ A ∈ retainedRealForms hG ΩD, P (dirichletG1Operator hG ΩD V J (P A)) ∈ retainedRealForms hG ΩD :=
    fun A hA => by rw [hA.1]; exact hTop A hA
  have hG1 := retainedFluctuation_cinv_mem_real hG ΩD V _ hK hT1
  exact retainedFluctuation_H1_real hG ΩD V J hL hQ' hG1 ν hν

open Classical in
/-- **`thm:unit-lattice`(i), Stage A** (the Landau theorem applied to the old sequence as in #8): from the Landau
theorem `hT`, at a background `(U, J(U))` of the old sequence satisfying its hypotheses, the positivity
`re⟨B, Δ^{(n)}B⟩ ≥ (γ'/32)Σ_{𝖻(𝒪)} hs2 B` follows from the reality of the minimiser, the summation bound, and the
outputs of steps 3–6. The numbers `a₂, δ, B₁` depend on `L` and `G` only. -/
theorem unit_lattice_i_stageA {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B₁ : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B₁ ∧
    ∀ (S : SeqDom) {n : ℕ} (hn : n < S.k), S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))), (oldSeq S n).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet (oldSeq S n) hM hR ΩD) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * Lattices.sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 (oldSeq S n))) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U → (oldSeq S n).toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (∀ i x, current (aC (oldSeq S n)) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ S.mM * α₀ + γ ≤ a₂ →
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
  obtain ⟨a₂, δ, B₁, ha₂, hδ, hB₁, Bβ, hside⟩ := landau_side hG hT
  refine ⟨a₂, δ, B₁, ha₂, hδ, hB₁, ?_⟩
  intro S n hn hL hM hR hϱ h10 ΩD hW hD hΩD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall rM σ B hBlie hQH hRH hreal hTop
    c hc0 hsum ε K₁ K₃ K₄ K₆ γ' hε hK₁ hK₃ hK₄ hK₆ hΔ hcirc hGs hpairs hcur hs0 hs
  obtain ⟨hInv, hK, hL', hC, hQ, hsym, hpos, hcell, -, -⟩ :=
    hside (oldSeq S n) hL hM hR hϱ h10 ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hQA := hQ (embB S n B) (fun c => GaugeGroup.lie_subset_lieC (embB_mem_lie S n hBlie c))
    (fun c hc => embB_supp S hn ΩD hΩD B c hc)
  have hCG : 0 ≤ (N : ℝ) ^ 2 * (B₁ * c) := by positivity
  exact unit_lattice_i_core hG S hn ΩD hΩD U σ B hBlie hInv hC hK hL' hQA hQH hRH hreal hTop hsym hpos hCG
    (hcell c hsum) hε hK₁ hK₃ hK₄ hK₆ hΔ hcirc hGs hpairs hcur hs0 hs

end RetainedUnit
end CoreLean
