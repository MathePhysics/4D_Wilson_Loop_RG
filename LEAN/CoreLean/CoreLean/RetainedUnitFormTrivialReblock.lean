module

public import CoreLean.RetainedUnitLatticeReblock
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-! # `lem:unit-form-trivial`(iii) through the reblocked sequence (F561 for #8)

`unit_form_trivial_iii_C` takes the Landau theorem at the old sequence with the hypothesis `R₁ ≤ R`, which the
step setting (`R ≥ 27`) does not give. Its proof uses the Landau theorem only through `trivial_landau` (the
invertibility and the two units at the trivial pair). Here `trivial_landau_reblock` gives these from the Landau
theorem at the reblock `retainedBaseReblock (oldSeq S n) m`, and the chain `unitForm_trivial`,
`unitForm_trivial_circ`, `unit_form_trivial_iii`, `unit_form_trivial_iii_C` is restated with these facts as a
hypothesis (`…_of`), the proofs being those of the originals. -/

open Matrix
open scoped Matrix.Norms.L2Operator


namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices MultiscaleAverages RetainedGauge SequenceAverages SequenceIndex BlockPaths AverageHolo
open SequenceOperators CompressedInverse

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The conclusion of `trivial_landau`: the operators of the Landau theorem exist at the trivial pair. -/
def TrivLandau (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) : Prop :=
  WalkLocal.RetainedPropagatorInvertible hG ΩD (RelativeAverage.oneC (N := N)) ∧
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (WalkLocal.dirichletG1Operator hG ΩD (RelativeAverage.oneC (N := N)) 0)) ∧
    IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG RelativeAverage.oneC
        (WalkLocal.dirichletG1 hG ΩD (RelativeAverage.oneC (N := N)) 0) (ΩD := ΩD)))

/-- **`trivial_landau` through the reblock**: the Landau theorem at `retainedBaseReblock S m` gives the operators at
the trivial pair of `S`. -/
theorem trivial_landau_reblock {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) (hL : S.L = L) (hM : M₁ ≤ S.L ^ m)
    (hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM) (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h10 : 10 * S.L ^ m < S.L ^ S.mT) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hW : (WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)).IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ m)
      (hR : 12 * S.L ≤ (WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)).R),
      WalkBridge.GridDirichlet (WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)) hM hR ΩD) :
    TrivLandau hG S ΩD := by
  have hprod := RetainedVariational.retained_plaquette_reblock_product S hm (WalkLocal.retained_base_cells hm)
  have hR : R₁ ≤ (WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)).R := by
    show R₁ ≤ S.R * S.L ^ (S.mM - m)
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m) * S.L ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [e] at hRm
    exact le_of_mul_le_mul_right hRm (pow_pos S.Lpos _)
  have hϱ' : ϱb ≤ (((WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)).R *
      (WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)).L ^
        (WalkLocal.retainedBaseReblock S m hm (WalkLocal.retained_base_cells hm)).mM : ℕ) : ℝ) := by
    rw [hprod]; exact hϱ
  obtain ⟨hInv, hK, hLay⟩ := trivial_landau hG hT (WalkLocal.retainedBaseReblock S m hm
    (WalkLocal.retained_base_cells hm)) hL hM hR hϱ' h10 ΩD hW hD
  have eOp := reblock_dirichletG1Operator hG S m hm (WalkLocal.retained_base_cells hm) ΩD
    (RelativeAverage.oneC (N := N)) 0
  have eG1 := reblock_dirichletG1 hG S m hm (WalkLocal.retained_base_cells hm) ΩD (RelativeAverage.oneC (N := N)) 0
  refine ⟨reblock_propagatorInvertible hG S m hm _ ΩD _ hInv, ?_, ?_⟩
  · rw [← eOp]; exact hK
  · rw [← eG1]; exact hLay

/-- `unitForm_trivial` with the operators at the trivial pair as a hypothesis (the proof is that of the original). -/
theorem unitForm_trivial_of (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hTL : TrivLandau hG (oldSeq S n) ΩD)
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0) :
    (pair2 (PairConcrete.aC (oldSeq S n))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))).re +
        (G2 S n RelativeAverage.oneC B).re ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re := by
  obtain ⟨hInv, hK, hLay⟩ := hTL
  have h1 := trivial_first_bound hG (oldSeq S n) ΩD hInv hK hLay (embB_mem_lie S n hB) hsupp
  have hw : (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) =
      fun c : LBond (oldSeq S n) => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ := funext fun c => (one_mul _).symm
  simp only [unitForm, firstOp, hσ, map_zero, mul_zero, sub_zero, LinearMap.sub_apply, map_sub, Complex.add_re, hw]
  linarith

/-- `unitForm_trivial_circ` with the operators at the trivial pair as a hypothesis. -/
theorem unitForm_trivial_circ_of (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hTL : TrivLandau hG (oldSeq S n) ΩD)
    {rM : ℝ} (σ : CoordSetting G (r0 (SequenceAverages.hS S) rM) (SequenceAverages.hS S) S.mT S.k n)
    (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (SequenceAverages.hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ b : Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n), b ∉ RetainedUnit.bO S n → B b.1 b.2 = 0)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0)
    (P : Finset (Fin 4 × Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n)))
    (hP : ∀ p ∈ P, p.1 < p.2.1 ∧ RetPlaq S n ΩD p.1 p.2.1 p.2.2) :
    ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re := by
  have h1 := unitForm_trivial_of hG S n ΩD hTL σ hσ B hB hsupp
  obtain ⟨hInv, hK, hLay⟩ := hTL
  have hAR := H1_oneC_mem_lie hG (oldSeq S n) ΩD hInv hLay (embB_mem_lie S n hB)
  have h2 := circ_B_le hG S n hn ΩD hB0
    (fun c hc => QH1_oneC hG (oldSeq S n) ΩD hInv hLay (embB_mem_lie S n hB) hc)
    (fun μ x => (hAR μ x).1) P hP
  have h2' : ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) ≤
      (pair2 (PairConcrete.aC (oldSeq S n))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))).re := h2
  linarith

open Classical in
/-- `unit_form_trivial_iii` with the operators at the trivial pair as a hypothesis (the proof is that of the
original; its second inequality does not use the Landau theorem). -/
theorem unit_form_trivial_iii_of (S : SeqDom) (n : ℕ) (hn : n < S.k)
    (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM) (hΩ2 : S.Ω (n + 2) = ∅)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hTL : TrivLandau hG (oldSeq S n) ΩD)
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ ν z, (ν, z) ∉ bO S n → B ν z = 0) (hQ : ∀ c ∈ cO S n, σ.Qt B c = 0) :
    ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re ≤
        (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re ∧
      ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
          ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re := by
  refine ⟨unitForm_trivial_circ_of hG S n hn ΩD hTL σ hσ B hB (fun b hb => hB0 b.1 b.2 hb)
    (embB_supp S hn ΩD hΩD B) (Pends S n) (retPlaq_Pends S hn hRM4 ΩD hΩD), ?_⟩
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by
    have := RetainedUnit.four_h_le_nn S hn; omega
  have hell : ∀ c ∈ cO S n, ellG (fun ν z => flat (B ν z)) (up (hS S) S.mT S.k n c.2) (hS S) c.1 = 0 := by
    intro c hc
    rw [ellG_flat]
    have h := hQ c hc
    simp only [CoordSetting.Qt, hσ] at h
    rw [h, smul_zero, map_zero]
  have hgen := conclusion_generic S hn hn4 (fun ν z => flat (B ν z)) hell
  have hG1 := Gblk_total S hn B
  have hS1 := SBb_total hG S hn hΩ2 B hB hB0
  have hl : ∑ b ∈ Finset.univ.filter (· ∈ bO S n), ‖flat (B b.1 b.2)‖ ^ 2 =
      N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
    simp only [norm_flat_sq, Finset.mul_sum]
  rw [hl, hG1] at hgen
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hSB0 : 0 ≤ ∑ w ∈ Wends S n, SBb (fun ν z => flat (B ν z)) (up (hS S) S.mT S.k n w) (hS S) :=
    Finset.sum_nonneg fun _ _ => by unfold SBb; positivity
  have hP0 : 0 ≤ ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hG20 : 0 ≤ (G2 S n RelativeAverage.oneC B).re := by
    have := hS1.trans' hSB0; exact nonneg_of_mul_nonneg_right (by linarith) hN
  set K := (2 : ℝ) ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 with hK
  have hK0 : 0 < K := by positivity
  have hmain : (N : ℝ) * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      (N : ℝ) * (120 * K * (∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re)) := by
    refine hgen.trans ?_
    have := mul_le_mul_of_nonneg_left hS1 (show (0 : ℝ) ≤ 8 * K by positivity)
    nlinarith
  have hmain' := le_of_mul_le_mul_left hmain hN
  rw [show ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16) = 120 * K by rw [hK]; ring]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

open Classical in
/-- `unit_form_trivial_iii_C` with the operators at the trivial pair as a hypothesis (the proof is that of the
original). -/
theorem unit_form_trivial_iii_C_of (hGc : IsClosed G.mats) (S : SeqDom) (n : ℕ) (hn : n < S.k)
    (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM) (hΩ2 : S.Ω (n + 2) = ∅)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hTL : TrivLandau hG (oldSeq S n) ΩD)
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hreal : σ.IsReal)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S)))
    (Bt : Form1 N (nn (hS S) S.mT S.k n)) (hBt : ∀ μ x, Bt μ x ∈ G.lie) :
    ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
        ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ (σ.Cmap Bt)).re := by
  set CB := σ.Cmap Bt with hCB
  have hCg : ∀ μ x, CB μ x ∈ G.lie := Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG hBt
  have hC0 : ∀ ν z, (ν, z) ∉ bO S n → CB ν z = 0 := fun ν z hz =>
    Cmap_zero_off σ Bt (fun h' => hz ((hbs _).1 h'))
  have hCQ : ∀ c ∈ cO S n, σ.Qt CB c = 0 := fun c hc => by
    have := LQt_Cmap σ hh hm hn hrM Bt ((hcs c).2 hc)
    rcases smul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.2 (by omega))
    · exact h0
  obtain ⟨h1, h2⟩ := unit_form_trivial_iii_of hG S n hn hRM4 hΩ2 ΩD hTL hΩD σ hσ CB hCg hC0 hCQ
  refine le_trans ?_ (h2.trans h1)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2)
      = ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (CB b.1 b.2) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have := congrFun (congrFun (restrictStar_Cmap σ Bt) b.1) b.2
        simp only [CoordSetting.restrictStar, if_pos hb] at this
        rw [← hCB] at this; rw [this]
    _ ≤ ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (CB b.1 b.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact (hbs b).1 hb.1) fun _ _ _ => hs2_nonneg _

open Classical in
/-- **`lem:unit-form-trivial`(iii), the last statement, in the step setting**: `unit_form_trivial_iii_C` with the
Landau theorem taken at the reblock `retainedBaseReblock (oldSeq S n) m` (block size `L^m ≥ M₁`, and
`R₁L^m ≤ RL^{M}` in place of `R₁ ≤ R`). -/
theorem unit_form_trivial_iii_C_reblock (hGc : IsClosed G.mats) {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hn : n < S.k) (m : ℕ) (hmM : m ≤ S.mM) (hL : S.L = L) (hM : M₁ ≤ S.L ^ m)
    (hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM) (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h10 : 10 * S.L ^ m < S.L ^ S.mT)
    (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM) (hΩ2 : S.Ω (n + 2) = ∅)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hW : (WalkLocal.retainedBaseReblock (oldSeq S n) m hmM
      (WalkLocal.retained_base_cells (S := oldSeq S n) hmM)).IsWide ΩD)
    (hD : ∀ (hM : 12 ≤ S.L ^ m)
      (hR : 12 * S.L ≤ (WalkLocal.retainedBaseReblock (oldSeq S n) m hmM
        (WalkLocal.retained_base_cells (S := oldSeq S n) hmM)).R),
      WalkBridge.GridDirichlet (WalkLocal.retainedBaseReblock (oldSeq S n) m hmM
        (WalkLocal.retained_base_cells (S := oldSeq S n) hmM)) hM hR ΩD)
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hreal : σ.IsReal)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S)))
    (Bt : Form1 N (nn (hS S) S.mT S.k n)) (hBt : ∀ μ x, Bt μ x ∈ G.lie) :
    ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
        ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ (σ.Cmap Bt)).re :=
  unit_form_trivial_iii_C_of hG hGc S n hn hRM4 hΩ2 ΩD
    (trivial_landau_reblock hG hT (oldSeq S n) m hmM hL hM hRm hϱ h10 ΩD hW hD) hΩD σ hσ hcs hbs hh hm hreal
    hLog hrM hrMG Bt hBt

/-- A Dirichlet domain which is the torus or a union of cells of side `L^{m_c}a₀`, `m ≤ m_c ≤ m_M`
(`def:dirichlet-domain`(i)) is a union of cells of the walk grid of the reblock `retainedBaseReblock T m`: since `L` is odd, a cell of side
`L^{m_c}a₀` centred at a lattice point is the union of the cells of side `L^m a₀` centred at the points of the finer
lattice in it (`cell_eq_biUnion`). -/
theorem gridDirichlet_reblock (T : SeqDom) (m : ℕ) (hm : m ≤ T.mM) {mc : ℕ} (hmc : m ≤ mc) (hmcM : mc ≤ T.mM)
    (hC : WalkLocal.RetainedBaseCells T m)
    {ΩD : Set (Tor (ellT T.L T.mT))}
    (hΩ : ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT T.L T.mT)),
      C ⊆ Lattices.Lat (ellT T.L T.mT) (((T.L ^ mc : ℕ) : ℝ) * sp T.L T.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((T.L ^ mc : ℕ) : ℝ) * sp T.L T.k 0) c)
    (hM' : 12 ≤ T.L ^ m) (hR' : 12 * T.L ≤ (WalkLocal.retainedBaseReblock T m hm hC).R) :
    WalkBridge.GridDirichlet (WalkLocal.retainedBaseReblock T m hm hC) hM' hR' ΩD := by
  rcases hΩ with hΩ | ⟨C, hCL, hΩ⟩
  · exact Or.inl hΩ
  right
  intro y hy
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  have hmT : m ≤ T.mT + (T.k - 0) := by have := T.mM_le; omega
  rw [hΩ] at hy
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
  have hcell := Lattices.cell_eq_biUnion (M := 2 * T.L ^ (T.mT + (T.k - 0) - m))
    (H := Blocks.half T.L (mc - m)) (a := ((T.L ^ mc : ℕ) : ℝ) * sp T.L T.k 0)
    (a' := ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0)
    (by push_cast; exact mul_pos (pow_pos hL _) (Lattices.sp_pos T.Lpos _))
    (Nat.mul_pos (by decide) (pow_pos T.Lpos _)) (by
      rw [Lattices.ellT_eq (k := T.k) T.Lpos (Nat.zero_le _)]
      push_cast
      have hpow : (T.L : ℝ) ^ (T.mT + (T.k - 0) - m) * (T.L : ℝ) ^ m = (T.L : ℝ) ^ (T.mT + (T.k - 0)) := by
        rw [← pow_add, Nat.sub_add_cancel hmT]
      rw [← hpow]
      ring) (by
      rw [Blocks.two_half_add_one T.L_odd]
      push_cast
      have hpow : (T.L : ℝ) ^ (mc - m) * (T.L : ℝ) ^ m = (T.L : ℝ) ^ mc := by
        rw [← pow_add, Nat.sub_add_cancel hmc]
      rw [← hpow]
      ring) (hCL hc)
  have hyc' := hyc
  rw [hcell] at hyc'
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hyc'
  choose g hg using hx.1
  have hxq : WalkBridge.qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0)) = x :=
    funext fun ν => (hg ν).symm
  refine ⟨g, ?_⟩
  show dist y (WalkBridge.qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0))) ≤
      ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0 / 2 ∧
    ∀ z, dist z (WalkBridge.qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0))) ≤
      ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0 / 2 → z ∈ ΩD
  rw [hxq]
  refine ⟨hyx, fun z hz => ?_⟩
  have hz' : z ∈ Lattices.cell (((T.L ^ mc : ℕ) : ℝ) * sp T.L T.k 0) c := by
    rw [hcell]; exact Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩
  rw [hΩ]
  exact Set.mem_iUnion₂.mpr ⟨c, hc, hz'⟩

/-- A union of cells of the walk grid of a sequence is a union of cells of side `L^{m_c}a₀`, `m ≤ m_c ≤ m_M` with centres in the lattice of
this spacing. -/
theorem cells_of_gridDirichlet (T : SeqDom) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : WalkBridge.GridDirichlet T hM hR ΩD) :
    ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT T.L T.mT)),
      C ⊆ Lattices.Lat (ellT T.L T.mT) (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0) c := by
  rcases hD with hD | hD
  · exact Or.inl hD
  refine Or.inr ⟨{c | c ∈ Lattices.Lat (ellT T.L T.mT) (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0) ∧
    Lattices.cell (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0) c ⊆ ΩD}, fun c hc => hc.1, ?_⟩
  refine Set.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨g, hyg, hg⟩ := hD y hy
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨fun ν => ⟨g ν, rfl⟩, fun z hz => hg z hz⟩, hyg⟩
  · obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
    exact hc.2 hyc

/-- Wideness does not see the block size: the reblock has the domains of `T`. -/
lemma isWide_reblock (T : SeqDom) (m : ℕ) (hm : m ≤ T.mM) (hC : WalkLocal.RetainedBaseCells T m)
    (ΩD : Set (Tor (ellT T.L T.mT))) :
    (WalkLocal.retainedBaseReblock T m hm hC).IsWide ΩD ↔ T.IsWide ΩD := Iff.rfl

open Classical in
/-- **`lem:unit-form-trivial`(iii), the last statement, in the step setting**: `re⟨CB̃, Δ^{(n)}CB̃⟩ ≥
γ_fΣ_{b ∈ 𝖻^*(𝒪)}|B̃(b)|²`, from the Landau theorem with the block size `M₁ = L^{m}` of its hypotheses, for a wide
Dirichlet domain of the old sequence which is the torus or a union of cells of side `L^{m_c}a₀`, `m ≤ m_c ≤ m_M`
(`def:dirichlet-domain`), under the order conditions `M₁ ≤ L^m`, `R₁L^m ≤ RL^{m_M}`, `10L^m < L^{m_T}` in place
of `R₁ ≤ R`. -/
theorem unit_form_trivial_iii_C_step (hGc : IsClosed G.mats) {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hn : n < S.k) (m : ℕ) {mc : ℕ} (hmc : m ≤ mc) (hmcM : mc ≤ S.mM) (hL : S.L = L) (hM : M₁ ≤ S.L ^ m)
    (hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM) (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h10 : 10 * S.L ^ m < S.L ^ S.mT)
    (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM) (hΩ2 : S.Ω (n + 2) = ∅)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hΩcells : ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c)
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD)
    {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hreal : σ.IsReal)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S)))
    (Bt : Form1 N (nn (hS S) S.mT S.k n)) (hBt : ∀ μ x, Bt μ x ∈ G.lie) :
    ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
        ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ (σ.Cmap Bt)).re :=
  unit_form_trivial_iii_C_reblock hG hGc hT S n hn m (hmc.trans hmcM) hL hM hRm hϱ h10 hRM4 hΩ2 ΩD
    ((isWide_reblock (oldSeq S n) m (hmc.trans hmcM) _ ΩD).2 hW)
    (fun hM' hR' => gridDirichlet_reblock (oldSeq S n) m (hmc.trans hmcM) hmc hmcM _ hΩcells hM' hR') hΩD σ hσ hcs hbs hh hm hreal
    hLog hrM hrMG Bt hBt

/-- The operators at the trivial pair in the step setting: the Landau theorem at the reblock
`retainedBaseReblock (oldSeq S n) m`, for a wide Dirichlet domain which is the torus or a union of cells of side
`L^{m_c}a₀`, `m ≤ m_c ≤ m_M`. -/
theorem trivLandau_step {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (m : ℕ) {mc : ℕ} (hmc : m ≤ mc) (hmcM : mc ≤ S.mM) (hL : S.L = L) (hM : M₁ ≤ S.L ^ m)
    (hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM) (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h10 : 10 * S.L ^ m < S.L ^ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hΩcells : ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) :
    TrivLandau hG (oldSeq S n) ΩD :=
  trivial_landau_reblock hG hT (oldSeq S n) m (hmc.trans hmcM) hL hM hRm hϱ h10 ΩD
    ((isWide_reblock (oldSeq S n) m (hmc.trans hmcM) _ ΩD).2 hW)
    (fun hM' hR' => gridDirichlet_reblock (oldSeq S n) m (hmc.trans hmcM) hmc hmcM _ hΩcells hM' hR')

/-- **`lem:unit-form-trivial`(i) in the step setting**: `re⟨B, Δ^{(n)}B⟩ ≥ re⟨DA, DA⟩ + re𝐆^{(2)}(B)` with
`A = H₁B`. -/
theorem unitForm_trivial_step {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (m : ℕ) {mc : ℕ} (hmc : m ≤ mc) (hmcM : mc ≤ S.mM) (hL : S.L = L) (hM : M₁ ≤ S.L ^ m)
    (hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM) (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h10 : 10 * S.L ^ m < S.L ^ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hΩcells : ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c)
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0) :
    (pair2 (PairConcrete.aC (oldSeq S n))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))
        (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))).re +
        (G2 S n RelativeAverage.oneC B).re ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re :=
  unitForm_trivial_of hG S n ΩD (trivLandau_step hG hT S n m hmc hmcM hL hM hRm hϱ h10 ΩD hW hΩcells) σ hσ B hB hsupp

/-- **`lem:unit-form-trivial`(ii) in the step setting**: `re⟨B, Δ^{(n)}B⟩ ≥ Σ_{p ∈ P}|(∂B)(p)|² + re𝐆^{(2)}(B)`. -/
theorem unitForm_trivial_circ_step {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : WalkLocal.RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv)
    (S : SeqDom) (n : ℕ) (hn : n < S.k) (m : ℕ) {mc : ℕ} (hmc : m ≤ mc) (hmcM : mc ≤ S.mM) (hL : S.L = L) (hM : M₁ ≤ S.L ^ m)
    (hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM) (hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (h10 : 10 * S.L ^ m < S.L ^ S.mT)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hΩcells : ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c)
    {rM : ℝ} (σ : CoordSetting G (r0 (SequenceAverages.hS S) rM) (SequenceAverages.hS S) S.mT S.k n)
    (hσ : σ.Vref = RelativeAverage.oneC)
    (B : Form1 N (nn (SequenceAverages.hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ b : Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n), b ∉ RetainedUnit.bO S n → B b.1 b.2 = 0)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0)
    (P : Finset (Fin 4 × Fin 4 × Site (nn (SequenceAverages.hS S) S.mT S.k n)))
    (hP : ∀ p ∈ P, p.1 < p.2.1 ∧ RetPlaq S n ΩD p.1 p.2.1 p.2.2) :
    ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re ≤
      (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re :=
  unitForm_trivial_circ_of hG S n hn ΩD (trivLandau_step hG hT S n m hmc hmcM hL hM hRm hϱ h10 ΩD hW hΩcells) σ hσ
    B hB hB0 hsupp P hP

/-- **The operators at the trivial pair, unconditionally**: `thm:landau-operators` (`retained_landau_operators`)
gives `M₁`, `R₁`, `ϱ_b` depending on `L` only, and for every sequence with this `L` and `M = L^{m_M}` satisfying the
core's conditions `M ≥ M₁`, `RM ≥ 6LR₁M₁` (proof of `lem:unit-form-trivial`(iii)), `ϱ_b ≤ RM`, `10M < L^{m_T}`, and
every wide Dirichlet domain of the old sequence which is the torus or a union of cells of side `L^{m_c}a₀`, `M₁ ≤ L^{m_c} ≤ M`, the operators
exist at the trivial pair. The Landau theorem is applied at the reblock of the least exponent `m` with `L^m ≥ M₁`;
then `m ≤ m_M` and `L^m ≤ LM₁`, so `R₁L^m ≤ RM`. -/
theorem trivLandau_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ, ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
      ∀ mc ≤ S.mM, M₁ ≤ S.L ^ mc →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
      TrivLandau hG (oldSeq S n) ΩD := by
  classical
  obtain ⟨M₁, R₁, hM₁, -, ϱb, hT⟩ := WalkLocal.retained_landau_operators R₀ G hGc hG hconn
    (ā₀ := 1) (cPair := 1) (c₄ := 1) (cRS := 1) (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  refine ⟨M₁, R₁, ϱb, fun S n hL mc hmcM hMM hRM hϱ h10 ΩD hW hΩcells => ?_⟩
  have hL1 : 1 < S.L := by have := S.three_le_L; omega
  -- the reblock exponent: the least `m` with `M₁ ≤ L^m`
  have hex : ∃ m, M₁ ≤ S.L ^ m := ⟨M₁, (Nat.lt_pow_self hL1).le⟩
  set m := Nat.find hex with hmdef
  have hM : M₁ ≤ S.L ^ m := Nat.find_spec hex
  have hmc : m ≤ mc := Nat.find_min' hex hMM
  -- by minimality, `L^m ≤ LM₁`
  have hLm : S.L ^ m ≤ S.L * M₁ := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, pow_zero]; nlinarith
    · have hlt : ¬ M₁ ≤ S.L ^ (m - 1) := Nat.find_min hex (by omega)
      have e : S.L ^ m = S.L * S.L ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]; exact Nat.mul_le_mul_left _ (by omega)
  have hRm : R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM := by
    calc R₁ * S.L ^ m ≤ R₁ * (S.L * M₁) := Nat.mul_le_mul_left _ hLm
      _ ≤ 6 * S.L * R₁ * M₁ := by nlinarith
      _ ≤ S.R * S.L ^ S.mM := hRM
  have h10' : 10 * S.L ^ m < S.L ^ S.mT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos (hmc.trans hmcM))) h10
  exact trivLandau_step hG hT S n m hmc hmcM hL hM hRm hϱ h10' ΩD hW hΩcells

/-- **`lem:unit-form-trivial`(i), final**: uniform constants from `thm:landau-operators`, then for every sequence of
the step with large block exponent and every wide grid Dirichlet domain, `re⟨B, Δ^{(n)}B⟩ ≥ re⟨DA, DA⟩ +
re𝐆^{(2)}(B)` with `A = H₁B`. -/
theorem unitForm_trivial_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ, ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
      ∀ mc ≤ S.mM, M₁ ≤ S.L ^ mc →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
      ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RelativeAverage.oneC →
      ∀ (B : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, B μ x ∈ G.lie) →
      (∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0) →
      (pair2 (PairConcrete.aC (oldSeq S n))
          (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
            (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))
          (D1 (PairConcrete.aC (oldSeq S n)) RelativeAverage.oneC
            (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD RelativeAverage.oneC 0 (embB S n B)))).re +
          (G2 S n RelativeAverage.oneC B).re ≤
        (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re := by
  obtain ⟨M₁, R₁, ϱb, h⟩ := trivLandau_final hG hGc hconn R₀
  exact ⟨M₁, R₁, ϱb, fun S n hL mc hmcM hmM hRm hϱ h10 ΩD hW hΩcells _ σ hσ B hB hsupp =>
    unitForm_trivial_of hG S n ΩD (h S n hL mc hmcM hmM hRm hϱ h10 ΩD hW hΩcells) σ hσ B hB hsupp⟩

/-- **`lem:unit-form-trivial`(ii), final**: `re⟨B, Δ^{(n)}B⟩ ≥ Σ_{p ∈ P}|(∂B)(p)|² + re𝐆^{(2)}(B)`, with the
constants of `trivLandau_final`. -/
theorem unitForm_trivial_circ_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ, ∀ (S : SeqDom) (n : ℕ), n < S.k → S.L = R₀.L →
      ∀ mc ≤ S.mM, M₁ ≤ S.L ^ mc →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
      ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RelativeAverage.oneC →
      ∀ (B : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, B μ x ∈ G.lie) →
      (∀ b : Fin 4 × Site (nn (hS S) S.mT S.k n), b ∉ RetainedUnit.bO S n → B b.1 b.2 = 0) →
      (∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → embB S n B c = 0) →
      ∀ (P : Finset (Fin 4 × Fin 4 × Site (nn (hS S) S.mT S.k n))),
      (∀ p ∈ P, p.1 < p.2.1 ∧ RetPlaq S n ΩD p.1 p.2.1 p.2.2) →
      ∑ p ∈ P, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re ≤
        (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re := by
  obtain ⟨M₁, R₁, ϱb, h⟩ := trivLandau_final hG hGc hconn R₀
  exact ⟨M₁, R₁, ϱb, fun S n hn hL mc hmcM hmM hRm hϱ h10 ΩD hW hΩcells _ σ hσ B hB hB0 hsupp P hP =>
    unitForm_trivial_circ_of hG S n hn ΩD (h S n hL mc hmcM hmM hRm hϱ h10 ΩD hW hΩcells) σ hσ B hB hB0 hsupp P hP⟩

open Classical in
/-- **`lem:unit-form-trivial`(iii), final**: both inequalities of (iii) with the constants of `trivLandau_final`,
and the last statement `re⟨CB̃, Δ^{(n)}CB̃⟩ ≥ γ_fΣ_{b ∈ 𝖻^*(𝒪)}|B̃(b)|²`. -/
theorem unit_form_trivial_iii_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ, ∀ (S : SeqDom) (n : ℕ), n < S.k → S.L = R₀.L →
      ∀ mc ≤ S.mM, M₁ ≤ S.L ^ mc →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      4 * S.L ≤ S.R * S.L ^ S.mM → S.Ω (n + 2) = ∅ →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
      (∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RelativeAverage.oneC →
        ∀ (B : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, B μ x ∈ G.lie) →
        (∀ ν z, (ν, z) ∉ bO S n → B ν z = 0) → (∀ c ∈ cO S n, σ.Qt B c = 0) →
        ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re ≤
            (unitForm hG S n ΩD RelativeAverage.oneC 0 σ B).re ∧
          ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
              ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
            ∑ p ∈ Pends S n, hs2 (circ B p.1 p.2.1 p.2.2) + (G2 S n RelativeAverage.oneC B).re) ∧
      (∀ {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RelativeAverage.oneC →
        (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) →
        1 ≤ hS S → 1 ≤ S.mT → σ.IsReal →
        (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
          (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
        0 < rM → rM ≤ r / (16 * Lr (hS S)) →
        ∀ (Bt : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, Bt μ x ∈ G.lie) →
        ((120 : ℝ) * 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)⁻¹ *
            ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
          (unitForm hG S n ΩD RelativeAverage.oneC 0 σ (σ.Cmap Bt)).re) := by
  obtain ⟨M₁, R₁, ϱb, h⟩ := trivLandau_final hG hGc hconn R₀
  refine ⟨M₁, R₁, ϱb, fun S n hn hL mc hmcM hmM hRm hϱ h10 hRM4 hΩ2 ΩD hW hΩcells hΩD => ?_⟩
  have hTL := h S n hL mc hmcM hmM hRm hϱ h10 ΩD hW hΩcells
  exact ⟨fun σ hσ B hB hB0 hQ => unit_form_trivial_iii_of hG S n hn hRM4 hΩ2 ΩD hTL hΩD σ hσ B hB hB0 hQ,
    fun σ hσ hcs hbs hh hm hreal hLog hrM hrMG Bt hBt =>
      unit_form_trivial_iii_C_of hG hGc S n hn hRM4 hΩ2 ΩD hTL hΩD σ hσ hcs hbs hh hm hreal hLog hrM hrMG Bt hBt⟩

end RetainedUnit
end CoreLean
