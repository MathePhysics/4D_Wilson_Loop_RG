module

public import CoreLean.RetainedUnitLatticeFirstBound

@[expose] public section

/-! # `thm:unit-lattice`(ii), (E6): the entries of the matrix of the form

`Γ_{ij} = ½(⟨Cδ_ie_i, Δ^{(n)}Cδ_je_j⟩ + ⟨Cδ_je_j, Δ^{(n)}Cδ_ie_i⟩)`, and `⟨B, Δ^{(n)}B'⟩ = T₁ + T₂ + 𝐆^{(2)}`
(`unitBil_eq_cur`). By (E4), (E3), (E2): `|re Γ_{ij}| ≤ κe^{−δ|b_i − b_j|_∞}`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing MultiscaleAverages RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma firstOp_eq_firstL (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    firstOp hG S n ΩD U J = firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) :=
  rfl

/-- **(E6), the entries of the matrix of the form at a pair `(U, J(U))`**: under the kernel bounds of the Landau
theorem (`hKL` for `G₁`, `hKM` for `H₁`), the bound of the current (`hJ`, `hsum`), and the bound of `B̃` on the blocks
(`hBt`), for `θ ≥ 0` bounded by the decay rate `δ` of `hKL`,
`|re Γ_{ij}| ≤ κe^{−θ|b_i − b_j|_∞}` with
`κ = ((B e^{(2+4(3h+1))θ} + e^{4(3h+1)θ}) + ½K_cε·6E + |Pts|C²E)K₁²N`, `E = e^{6(3h+1)θ}`. -/
theorem GamR_entry_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (hreal : σ.IsReal)
    (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    {δL BL : ℝ} (hBL : 0 ≤ BL)
    (hKL : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δL BL)
    {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hKM : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    {C : ℝ} (hC : 0 ≤ C)
    (hBt : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        C * ‖restP (AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S)) B‖)
    (Λ : Set (Tor (ellT S.L S.mT))) {θ : ℝ} (hθ : 0 ≤ θ) (hθδ : θ ≤ δL) (i i' : Idx hG S n σ Λ) :
    |GamR hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ Λ i i'| ≤
      ((BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) +
        ((64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * ε * 6 / 2 +
          Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2) * Real.exp (θ * (6 * (3 * hS S + 1) : ℕ))) *
        ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
  set J := current (aC (oldSeq S n)) hG U with hJdef
  set f := σ.Cmap (fld hG S n σ Λ i) with hf
  set f' := σ.Cmap (fld hG S n σ Λ i') with hf'
  set K₁ : ℝ := 1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM with hK₁
  set Kc : ℝ := 64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) with hKc
  set D : ℝ := (Blocks.dinf i.1.1.2 i'.1.1.2 : ℝ) with hD
  set E : ℝ := Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) with hE
  set dec : ℝ := Real.exp (-(θ * D)) with hdec
  -- the layer kernel bound at the rate `θ ≤ δL`
  have hKLθ : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) θ BL := by
    intro c' p Z hZ
    refine (hKL c' p Z hZ).trans ?_
    have hd0 : 0 ≤ WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c'.val)
        (WalkLocal.layerInitialCenter p.val) := ENNReal.toReal_nonneg
    have hexp : Real.exp (-(δL * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c'.val)
        (WalkLocal.layerInitialCenter p.val))) ≤ Real.exp (-(θ * WalkLocal.dB (oldSeq S n)
          (WalkLocal.layerInitialCenter c'.val) (WalkLocal.layerInitialCenter p.val))) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := c'.val.ac_pos
    have := p.val.ac_pos
    gcongr
  -- the three terms
  have hT1 := first_fld_bound hG S n hn hh hm hrM σ hGc hr hLog hrMG hreal hBL hθ hKLθ Λ i i'
  have hT1' := first_fld_bound hG S n hn hh hm hrM σ hGc hr hLog hrMG hreal hBL hθ hKLθ Λ i' i
  rw [Blocks.dinf_comm i'.1.1.2 i.1.1.2] at hT1'
  have hT2 := curBil_fld_bound hG S n hn ΩD U σ hh hm hGc hr hLog hrM hrMG hreal hbs hB₀ hε hc hKM hJ hsum Λ i i' hθ
  have hT3 := G2bil_fld_bound hG S n hn hh hm hrM σ hbs hC hBt Λ i i' hθ
  have hT3' := G2bil_fld_bound hG S n hn hh hm hrM σ hbs hC hBt Λ i' i hθ
  rw [Blocks.dinf_comm i'.1.1.2 i.1.1.2] at hT3'
  -- the entry
  have hentry : GamR hG S n ΩD U J σ Λ i i' =
      ((SequenceIndex.pairLB (oldSeq S n) N (embB S n f) (firstOp hG S n ΩD U J (embB S n f')) +
        SequenceIndex.pairLB (oldSeq S n) N (embB S n f') (firstOp hG S n ΩD U J (embB S n f))).re +
        (curBil hG S n ΩD U J σ f f' + curBil hG S n ΩD U J σ f' f).re +
          (G2bil S n σ.Vref f f' + G2bil S n σ.Vref f' f).re) / 2 := by
    simp only [GamR, Matrix.map_apply, GamC, unitBil_eq_cur, ← hf, ← hf']
    rw [Complex.div_ofNat_re]
    simp only [Complex.add_re]
    ring
  rw [hentry, firstOp_eq_firstL]
  have hre : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
  have a1 := (hre _).trans (norm_add_le
    (SequenceIndex.pairLB (oldSeq S n) N (embB S n f)
      (firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) (embB S n f')))
    (SequenceIndex.pairLB (oldSeq S n) N (embB S n f')
      (firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) (embB S n f))))
  have a3 := (hre _).trans (norm_add_le (G2bil S n σ.Vref f f') (G2bil S n σ.Vref f' f))
  have hK₁N : 0 ≤ K₁ ^ 2 * N := by positivity
  rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ ((BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) *
            (K₁ ^ 2 * N) * dec +
          (BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) *
            (K₁ ^ 2 * N) * dec) +
        Kc * ε * (6 * N * K₁ ^ 2) * E * dec +
        (Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * E * dec +
          Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * E * dec) :=
        add_le_add (add_le_add (a1.trans (add_le_add hT1 hT1')) hT2) (a3.trans (add_le_add hT3 hT3'))
    _ = _ := by ring

end RetainedUnit
end CoreLean

end
