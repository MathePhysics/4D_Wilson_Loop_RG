module

public import CoreLean.BlockFormWideTorusPositivity
public import CoreLean.WideDomain

@[expose] public section

/-! Geometric hypotheses for the supported fluctuation estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SequenceAverages BlockHolonomies BlockFormDirichlet SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

/-- The scaled wide plaquette control includes all plaquettes whose
vertices lie within one fine step of the Dirichlet domain. -/
theorem retainedFluctuation_wide_scaled_plaquettes_nearD
    {ΩD : Set (Tor (ellT S.L S.mT))} {G : GaugeGroup N}
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (h320 : 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α ≤ 1)
    (hReg : S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S ΩD)) :
    ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α * (a0 S / sp S.L S.k j) ^ 2) := by
  intro j _ i k x hx
  have hp := wide_plaquettes_retained hWide hRM hα h320 hReg i k
    ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩
  have hsp : a0 S / sp S.L S.k j = ((S.L : ℝ) ^ j)⁻¹ := by
    change eta S.L S.k / ((S.L : ℝ) ^ j * eta S.L S.k) = _
    field_simp [(eta_pos (k := S.k) S.Lpos).ne']
  rwa [hsp, inv_pow, ← div_eq_mul_inv]

/-- All positive-scale plaquettes are retained by the wide-domain
condition. Only the fine-scale plaquette estimates need localization. -/
theorem retainedFluctuation_positive_scale_plaquettes
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) {j : ℕ} (hj : 1 ≤ j) {ε : ℝ}
    (hPlaquettes : PlaqBoundHS U (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD)) ε) :
    PlaqBoundHS U (S.toDomSeq.Ω j) ε := by
  have hMem (x : Site (SequenceAverages.N0 S)) (hx : x ∈ S.toDomSeq.Ω j) :
      x ∈ S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD) :=
    ⟨hx, mem_nearD_of_mem (hWide.hwide x (S.Ω_anti hj (S.mem_toDomSeq_Ω.mp hx))).1⟩
  intro i k x hx
  exact hPlaquettes i k x ⟨hMem x hx.1, hMem _ hx.2.1, hMem _ hx.2.2.1, hMem _ hx.2.2.2⟩

/-- The manuscript's continuous wide-domain condition implies the
fine-lattice condition of the supported propagator results. -/
theorem retainedFluctuation_wideDom_of_isWide {ΩD : Set (Tor (ellT S.L S.mT))}
    (hWide : S.IsWide ΩD) : WideDom S (S.ef ⁻¹' ΩD) := by
  intro x y hy hxy
  rcases hWide with h | h
  · rw [h]
    exact Set.mem_univ _
  · apply h (S.ef x)
    refine ⟨S.ef y, hy, ?_⟩
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S), SeqDom.sp_succ]
    simp only [sp, pow_zero, one_mul]
    have hxy' : (Blocks.dinf x y : ℝ) ≤ 5 * S.L := by exact_mod_cast hxy
    calc
      _ ≤ (5 * (S.L : ℝ)) * eta S.L S.k :=
        mul_le_mul_of_nonneg_right hxy' (eta_pos (k := S.k) S.Lpos).le
      _ = _ := by ring

/-- The wide-domain collar contains the bump-test margin of two spacings. -/
theorem retainedFluctuation_margin_of_isWide {ΩD : Set (Tor (ellT S.L S.mT))}
    (hWide : S.IsWide ΩD) :
    ∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD := by
  intro y hy x hxy
  rcases hWide with h | h
  · rw [h]
    exact Set.mem_univ _
  · exact h x ⟨y, hy, hxy.trans (by
      have hpos := SeqDom.sp_pos (k := S.k) S.Lpos 1
      linarith)⟩

/-- The regular-pair current bound by bond scale gives its determining-block
bound with the factor L cubed in the manuscript. -/
theorem retainedFluctuation_current_size_on_blocks
    (J : Form1 N (SequenceAverages.N0 S)) (hRM : 1 ≤ S.R * S.L ^ S.mM) {γ : ℝ}
    (hJ : ∀ j ≤ S.k, ∀ (i : Fin 4) (x : Site (SequenceAverages.N0 S)),
      x ∈ SequenceOperators.bondsOf (S.toDomSeq.Ω j) i →
        (a0 S * (S.L : ℝ)^j)^3 * ‖J i x‖ ≤ γ) :
    ∀ (p : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 →
        (a0 S * aB S p)^3 * ‖J i x‖ ≤ (S.L : ℝ)^3 * γ := by
  intro p i x hx
  let j := min (S.toDomSeq.sc x) (S.toDomSeq.sc (x + unit _ i))
  have hj : j ≤ S.k := (min_le_left _ _).trans (S.toDomSeq.sc_le x)
  have hBond : x ∈ SequenceOperators.bondsOf (S.toDomSeq.Ω j) i :=
    ⟨(S.toDomSeq.mem_iff x j).2 (min_le_left _ _),
      (S.toDomSeq.mem_iff (x + unit _ i) j).2 (min_le_right _ _)⟩
  have hnear : S.toDomSeq.sc x ≤ j + 1 := by
    dsimp only [j]
    have h := (S.sc_sub_le hRM x i).1
    omega
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSpace : a0 S * aB S p ≤ (S.L : ℝ) * (a0 S * (S.L : ℝ)^j) := by
    rw [show aB S p = (S.L : ℝ)^S.toDomSeq.sc x by rw [aB, sc_of_mem_blk S p.2 hx]]
    calc
      _ ≤ a0 S * (S.L : ℝ) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hnear) (a0_pos S).le
      _ = _ := by rw [pow_succ]; ring
  have hs : 0 ≤ a0 S * aB S p := mul_nonneg (a0_pos S).le (aB_pos S p).le
  calc
    _ ≤ ((S.L : ℝ) * (a0 S * (S.L : ℝ)^j))^3 * ‖J i x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hSpace _) (norm_nonneg _)
    _ = (S.L : ℝ)^3 * ((a0 S * (S.L : ℝ)^j)^3 * ‖J i x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hJ j hj i x hBond) (pow_nonneg (Nat.cast_nonneg _) _)

end CoreLean.WalkLocal
