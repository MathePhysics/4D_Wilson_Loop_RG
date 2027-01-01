module

public import CoreLean.LAIVReal
public import CoreLean.WilsonLoop.Core.BondLiftReal
public import CoreLean.WilsonLoop.Core.CutSourceHolomorphic

/-!
# The source of the third field is real at real pairs

Core, `eq:cut-source`, `prop:chain-membership`(iii): the source `𝔧 = θ𝐉 + (1 - θ)Q_c^*θ₁μ` at the real members of a family of pairs. The field reads the projection of the source onto `𝔤ᶜ` only, and this projection has values in `𝔤`.

* `Label.AreSmallOld.exists_eventually_pairSource_mem_lie`: **the projection of the source is real** at the members near a point at which the pair has values in `G` and `𝔤`, if the configuration at the point is the transform of a small move of the trivial one.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators Transports Label PairConcrete ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- **A matrix of `𝔤ᶜ` whose pairings with `𝔤` are real lies in `𝔤`** (Core, `lem:lie-algebra`). -/
theorem mem_lie_of_forall_ntr_mul_im_eq_zero {A : Mat} (hA : A ∈ G.lieC) (h : ∀ B ∈ G.lie, (ntr (A * B)).im = 0) : A ∈ G.lie := by
  obtain ⟨A₁, hA₁, B, hB, rfl⟩ := hA
  have h₂ : (ntr ((A₁ + Complex.I • B) * B)).im = 0 := h B hB
  have h₃ : ntr ((A₁ + Complex.I • B) * B) = ntr (A₁ * B) + Complex.I * ntr (B * B) := by
    simp only [ntr, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [h₃, Complex.add_im, SFBounds.ntr_herm_im hA₁.1 hB.1, Complex.I_mul_im, zero_add] at h₂
  have h₄ : hs2 B = 0 := by rw [hs2, hB.1]; exact h₂
  rw [WalkFamilies.eq_zero_of_hs2_eq_zero h₄, smul_zero, add_zero]
  exact hA₁

/-- **The projection of the adjoint average is real** (Core, `eq:cut-source`): the projection of `Q^*ν` onto `𝔤ᶜ` at a bond has its value in `𝔤`, if `ν` has values in `𝔤` and the averages of fields with values in `𝔤` have values in `𝔤` at the bonds of the layers at which `ν` is not zero. -/
theorem piProj_QseqStar_mem_lie {S : SeqDom} (hG : G.LieInput) {W : Config N (SequenceAverages.N0 S)} {ν : LBond S → Mat} (hν : ∀ c, ν c ∈ G.lie)
    (hQ : ∀ c, ν c ≠ 0 → ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → Qseq S (fun _ ↦ True) logM W A c ∈ G.lie) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    piProj hG (QseqStar S (fun _ ↦ True) logM W ν i x) ∈ G.lie := by
  classical
  refine mem_lie_of_forall_ntr_mul_im_eq_zero (proj_mem hG _) fun B hB ↦ ?_
  rw [CriticalSequence.ntr_proj_symm, RelativeAverage.piProj_self hG (G.lie_subset_lieC hB)]
  -- the form which is `B` at the bond
  obtain ⟨A, hA⟩ : ∃ A : Form1 N (SequenceAverages.N0 S), A = Pi.single i (Pi.single x B) := ⟨_, rfl⟩
  have hAl (i' : Fin 4) (x' : Site (SequenceAverages.N0 S)) : A i' x' ∈ G.lie := by
    rw [hA]
    by_cases h₁ : i' = i
    · subst h₁
      rw [Pi.single_eq_same]
      by_cases h₂ : x' = x
      · subst h₂
        rw [Pi.single_eq_same]
        exact hB
      · rw [Pi.single_eq_of_ne h₂]
        exact G.zero_mem_lie
    · rw [Pi.single_eq_of_ne h₁]
      exact G.zero_mem_lie
  have h₁ : pairForm1 ((a0 S : ℝ) : ℂ) (QseqStar S (fun _ ↦ True) logM W ν) A = pairLB S N ν (Qseq S (fun _ ↦ True) logM W A) := QseqStar_spec S (fun _ ↦ True) logM W ν A
  have h₂ : pairForm1 ((a0 S : ℝ) : ℂ) (QseqStar S (fun _ ↦ True) logM W ν) A = (((a0 S) ^ 4 : ℝ) : ℂ) * ntr (QseqStar S (fun _ ↦ True) logM W ν i x * B) := by
    rw [pairForm1_apply', Finset.sum_eq_single i, wpair_apply, Finset.sum_eq_single x]
    · rw [hA, Pi.single_eq_same, Pi.single_eq_same, Complex.ofReal_pow]
    · intro x' _ hx'
      rw [hA, Pi.single_eq_same, Pi.single_eq_of_ne hx', mul_zero]
      simp [ntr]
    · exact fun h ↦ absurd (Finset.mem_univ x) h
    · intro i' _ hi'
      rw [wpair_apply]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      rw [hA, Pi.single_eq_of_ne hi', Pi.zero_apply, mul_zero]
      simp [ntr]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have h₃ : (pairLB S N ν (Qseq S (fun _ ↦ True) logM W A)).im = 0 := by
    have h₄ : pairLB S N ν (Qseq S (fun _ ↦ True) logM W A) = pairLB S N ν (fun c ↦ if ν c = 0 then 0 else Qseq S (fun _ ↦ True) logM W A c) := by
      rw [pairLB, wpair_apply, wpair_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : ν c = 0
      · rw [hc, zero_mul, zero_mul]
      · rw [ite_eq_right hc]
    rw [h₄]
    have h₅ (c : LBond S) : (if ν c = 0 then 0 else Qseq S (fun _ ↦ True) logM W A c).conjTranspose = if ν c = 0 then 0 else Qseq S (fun _ ↦ True) logM W A c := by
      split_ifs with hc
      · exact Matrix.conjTranspose_zero
      · exact (hQ c hc A hAl).1
    exact BlockFormDirichlet.wpair_real (fun c : LBond S ↦ c.ac ^ 4) ν (fun c ↦ if ν c = 0 then 0 else Qseq S (fun _ ↦ True) logM W A c) (fun c ↦ (hν c).1) h₅
  rw [← h₁, h₂, Complex.im_ofReal_mul] at h₃
  exact (mul_eq_zero.1 h₃).resolve_left (pow_pos (a0_pos S) 4).ne'

namespace Label.AreSmallOld

/-- **The source of the third field is real at real pairs near a point** (Core, `eq:cut-source`, `prop:chain-membership`(iii)): for `L ≥ 3` there is `a > 0`, depending on `G` and `L` only, with the following property. In and between the blocks of the contributing bonds `c` with `x` in their blocks let `U z₀` be the transform by `v` of `e^{ia₀A}` with `a_h‖A‖ ≤ a`, where `v` has values in `G`, and let `U` be continuous at `z₀` near `x`. Then at every `z` near `z₀` at which `U z` near `x` has values in `G` and `J z μ x` lies in `𝔤`, the projection onto `𝔤ᶜ` of the source at the bond `(x, μ)` lies in `𝔤`. -/
theorem exists_eventually_pairSource_mem_lie (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) :
    ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {θ θ₁ : Site C.size → ℝ} {U : ℂ → Config N C.size} {J : ℂ → Form1 N C.size} {z₀ : ℂ} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size} {μ : Fin 4},
      (∀ y ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), v y ∈ G.carrier) →
      (∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) → ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)),
        U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      (∀ b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), ContinuousAt (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      ∀ᶠ z in 𝓝 z₀, (∀ b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), U z b.1 b.2 ∈ G.carrier) → J z μ x ∈ G.lie → piProj 𝔟.hG (h𝒳.pairSource 𝔟 hL θ θ₁ (U z) (J z) μ x) ∈ G.lie := by
  classical
  obtain ⟨a₂, ha₂, hlift⟩ := exists_bondLift_mem_lie G hL₃
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min (1 / 8) (a₂ / 8) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact lt_min (by norm_num) (by linarith only [ha₂])
  have haa₀ : a ≤ 1 / 8 := by rw [ha_def]; exact min_le_left _ _
  have haa₂ : a ≤ a₂ / 8 := by rw [ha_def]; exact min_le_right _ _
  refine ⟨a, ha, fun {C} hCL {n ℓ P 𝒳 h𝒳 𝔟 hL} he {θ θ₁ U J z₀ v x μ} hv hA hUa ↦ ?_⟩
  have hspos : 0 < C.spacing 0 := C.spacing_pos 0
  have hpow : 1 ≤ (C.L : ℝ) ^ P.oldOrder n := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hspow : C.spacing (P.oldOrder n) = (C.L : ℝ) ^ P.oldOrder n * C.spacing 0 := C.spacing_eq_pow_mul _
  have hmT : 2 ≤ outerSeq[h𝒳, hL, 𝔟].toSeqDom.mT := by
    change 2 ≤ C.mT
    have h₁ : C.eM₂ + 2 ≤ C.eM := C.eM₂_add_two_le
    have h₂ : C.eM ≤ C.mT := C.eM_le_mT
    omega
  -- the sites in the blocks of the contributing bonds lie near `x`
  have hcells {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom} (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) (hxc : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) {y : Site C.size} (hy : y ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
      siteNbhd {y} 1 ⊆ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) := fun w hw ↦ by
    obtain ⟨y', hy', hwy⟩ : ∃ y' ∈ ({y} : Finset (Site C.size)), Blocks.dinf w y' ≤ 1 := mem_siteNbhd.1 hw
    rw [mem_singleton.1 hy'] at hwy
    have h₁ : Blocks.dinf y x + 1 ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := dinf_add_one_le_of_mem_liftBonds he hc hxc hy
    have h₂ : Blocks.dinf w x ≤ Blocks.dinf w y + Blocks.dinf y x := Blocks.dinf_triangle w y x
    exact mem_siteNbhd.2 ⟨x, mem_singleton_self x, by omega⟩
  have hself (y : Site C.size) : y ∈ siteNbhd {y} 1 := subset_siteNbhd _ _ (mem_singleton_self y)
  -- the pure gauge with the values of `v` near `x`, which has values in `G`
  obtain ⟨w, hw⟩ : ∃ w : Site C.size → GLN, ∀ y, w y = if y ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) then v y else 1 := ⟨_, fun _ ↦ rfl⟩
  have hwG (y : Site C.size) : w y ∈ G.carrier := by
    rw [hw]
    split_ifs with hy
    · exact hv y hy
    · exact G.carrier.one_mem
  have hwu (y : Site C.size) (T : Mat) : ‖Ad (w y) T‖ = ‖T‖ := SupportCont.opNorm_Ad_unitary (G.unitary _ (hwG y)) T
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → Form1 N C.size, ∀ z i y, Y z i y = (-Complex.I) • LogM ((U z i y * ((1 : Config N C.size).gauge w i y)⁻¹ : GLN) : Mat) := ⟨_, fun _ _ _ ↦ rfl⟩
  -- near `z₀` the configuration is a small move of the pure gauge on the blocks of the contributing bonds
  have hnear : ∀ᶠ z in 𝓝 z₀, ∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) → ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)),
      U z b.1 b.2 = expU (Complex.I • Y z b.1 b.2) * (1 : Config N C.size).gauge w b.1 b.2 ∧ (C.L : ℝ) ^ P.oldOrder n * ‖Y z b.1 b.2‖ ≤ a₂ := by
    refine eventually_all.2 fun c ↦ eventually_imp_distrib_left.2 fun hc ↦ eventually_imp_distrib_left.2 fun hxc ↦ eventually_all.2 fun b ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    obtain ⟨A, hA₁⟩ : ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)), U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA c hc hxc
    obtain ⟨h₁, h₂⟩ : U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA₁ b hb
    obtain ⟨hb₁, hb₂⟩ : b.2 ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ∧ b.2 + unit _ b.1 ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := mem_bondsIn.1 hb
    have hbx : b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) := mem_bondsIn.2 ⟨hcells hc hxc hb₁ (hself _), hcells hc hxc hb₂ (hself _)⟩
    obtain ⟨hw₁, hw₂⟩ : w b.2 = v b.2 ∧ w (b.2 + unit _ b.1) = v (b.2 + unit _ b.1) := ⟨by rw [hw, ite_eq_left (mem_bondsIn.1 hbx).1], by rw [hw, ite_eq_left (mem_bondsIn.1 hbx).2]⟩
    obtain ⟨T, hT⟩ : ∃ T : Mat, T = (C.spacing 0 : ℂ) • A b.1 b.2 := ⟨_, rfl⟩
    have hTn : ‖T‖ = C.spacing 0 * ‖A b.1 b.2‖ := by rw [hT, norm_smul, Complex.norm_real, Real.norm_of_nonneg hspos.le]
    have hTa : (C.L : ℝ) ^ P.oldOrder n * ‖T‖ ≤ a := by rwa [hTn, ← mul_assoc, ← hspow]
    have hTa' : ‖T‖ ≤ (C.L : ℝ) ^ P.oldOrder n * ‖T‖ := le_mul_of_one_le_left (norm_nonneg _) hpow
    have h₃ : ((U z₀ b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1 = Ad (w b.2) (((expU (Complex.I • T) : GLN) : Mat) - 1) := by
      have h₄ : expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 = expU (Complex.I • T) := by rw [expMul, Pi.one_apply, Pi.one_apply, mul_one, hT, smul_smul]
      have h₅ : U z₀ b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ = w b.2 * expU (Complex.I • T) * (w b.2)⁻¹ := by
        rw [h₁, Config.gauge, Config.gauge, h₄, hw₁, hw₂, Pi.one_apply, Pi.one_apply, mul_one, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rw [h₅, Ad, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    have h₄ : (C.L : ℝ) ^ P.oldOrder n * ‖((U z₀ b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * a := by
      have h₅ : ‖((expU (Complex.I • T) : GLN) : Mat) - 1‖ ≤ 2 * ‖T‖ := norm_expU_I_smul_sub_one_le_two_mul (by linarith only [hTa, hTa', haa₀])
      have h₆ : (C.L : ℝ) ^ P.oldOrder n * ‖((expU (Complex.I • T) : GLN) : Mat) - 1‖ ≤ (C.L : ℝ) ^ P.oldOrder n * (2 * ‖T‖) := mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hpow)
      rw [h₃, hwu]
      linarith only [h₆, hTa]
    have hcont : ContinuousAt (fun z ↦ (C.L : ℝ) ^ P.oldOrder n * ‖((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖) z₀ := by
      simp only [Units.val_mul]
      exact continuousAt_const.mul (((hUa b hbx).mul continuousAt_const).sub continuousAt_const).norm
    filter_upwards [hcont.eventually_lt_const (h₄.trans_lt (show 2 * a < min (1 / 2) (a₂ / 2) from lt_min (by linarith only [haa₀]) (by linarith only [haa₂, ha₂])))] with z hz
    have h₅ : ‖((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ (C.L : ℝ) ^ P.oldOrder n * ‖((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ := le_mul_of_one_le_left (norm_nonneg _) hpow
    have h₆ : ‖((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1 / 2 := h₅.trans_lt (hz.trans_le (min_le_left _ _))
    refine ⟨?_, ?_⟩
    · have h₇ : expU (Complex.I • Y z b.1 b.2) = U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ := by
        refine Units.ext ?_
        rw [expU_val, hY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        exact exp_LogM (h₆.trans (by norm_num))
      rw [h₇, inv_mul_cancel_right]
    · have h₇ : ‖LogM ((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat)‖ ≤ 2 * ‖((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ := RegularAverages.norm_LogM_le h₆.le
      have h₈ : (C.L : ℝ) ^ P.oldOrder n * ‖Y z b.1 b.2‖ ≤ (C.L : ℝ) ^ P.oldOrder n * (2 * ‖((U z b.1 b.2 * ((1 : Config N C.size).gauge w b.1 b.2)⁻¹ : GLN) : Mat) - 1‖) := by
        rw [hY, norm_smul, norm_neg, Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_left h₇ (zero_le_one.trans hpow)
      have h₉ := hz.trans_le (min_le_right _ _)
      linarith only [h₈, h₉]
  filter_upwards [hnear] with z hz hUG hJG
  obtain ⟨x', hx'⟩ : ∃ x' : Site (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom), x' = x.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 := ⟨_, rfl⟩
  have hxx' : x'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm = x := by rw [hx', Site.cast_cast, Site.cast_rfl]
  have hbB {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom} {i : Fin 4} {y : Site (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)} (hy : (SeqDom.ef _ y, i) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2) :
      (i, y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm) ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) := mem_bondsIn.2 (mem_bondCells_of_mem_Bc hy)
  -- the lifts and the averages at the contributing bonds with `x` in their blocks are real
  have hreal (c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom) (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) (hxc : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
      (∀ Z ∈ G.lie, ∀ i y, bondLift outerSeq[h𝒳, hL, 𝔟].toSeqDom ((U z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) c Z i y ∈ G.lie) ∧
        ∀ A : Form1 N (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom), (∀ i y, A i y ∈ G.lie) → Qseq outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) A c ∈ G.lie := by
    have hzc := hz c hc hxc
    have hset : IsBondLiftSetting G a₂ (((1 : Config N C.size).gauge w).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 (Y z)) c := by
      refine ⟨fun i y ↦ ?_, fun i j y _ ↦ ?_, fun i y hy hy' ↦ ?_⟩
      · rw [Config.cast_apply_eq, Config.gauge]
        exact G.carrier.mul_mem (G.carrier.mul_mem (hwG _) G.carrier.one_mem) (G.carrier.inv_mem (hwG _))
      · have h₁ : ((1 : Config N C.size).gauge w).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 = (1 : Config N (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)).gauge fun y ↦ w (y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm) := by
          funext i y
          rw [Config.cast_apply_eq, Config.gauge, Config.gauge, Site.cast_add_unit]
          rfl
        have h₂ : plaq ((1 : Config N (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)).gauge fun y ↦ w (y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) i j y = 1 := by
          rw [plaq_gauge]
          simp [plaq]
        have h₃ : 0 ≤ a₂ * (a0 outerSeq[h𝒳, hL, 𝔟].toSeqDom / sp outerSeq[h𝒳, hL, 𝔟].toSeqDom.L outerSeq[h𝒳, hL, 𝔟].toSeqDom.k (c.1.1 - 1)) ^ 2 := by positivity
        rw [h₁, h₂, Units.val_one, sub_self, SupportCont.hs_zero]
        exact h₃
      · rw [SFBounds.ef_add_unit] at hy'
        have h₁ : (C.L : ℝ) ^ P.oldOrder n * ‖Y z i (y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)‖ ≤ a₂ := (hzc _ (hbB ⟨hy, hy'⟩)).2
        have h₂ : (C.L : ℝ) ^ c.1.1 = (C.L : ℝ) ^ P.oldOrder n := by rw [show c.1.1 = P.oldOrder n from hc.1]
        rw [← h₂] at h₁
        rw [Form1.cast_apply_eq]
        exact h₁
    refine hlift outerSeq[h𝒳, hL, 𝔟].toSeqDom hCL hmT (W := (U z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (U := ((1 : Config N C.size).gauge w).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (X := Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 (Y z)) (c := c) hset (fun i y hy ↦ ?_) fun i y hy ↦ ?_
    · rw [Config.cast_apply_eq, (hzc _ (hbB hy)).1, AverageHolo.moveC, Form1.cast_apply_eq, Config.cast_apply_eq]
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 (hbB hy)
      rw [Config.cast_apply_eq]
      exact hUG (i, _) (mem_bondsIn.2 ⟨hcells hc hxc h₁ (hself _), hcells hc hxc h₂ (hself _)⟩)
  -- the data at the bonds with `x` in their blocks, zero at the other ones
  obtain ⟨ν, hν⟩ : ∃ ν : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom → Mat, ∀ c, ν c = if (SeqDom.ef _ x', μ) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2 then (θ₁ (DomainSeq.lbondCentre _ c) : ℂ) • h𝒳.pairLiftData 𝔟 hL (U z) c else 0 := ⟨_, fun _ ↦ rfl⟩
  have hνc (c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom) (hc : ν c ≠ 0) : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟] ∧ x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := by
    rw [hν] at hc
    split_ifs at hc with hxB
    · refine ⟨by_contra fun h ↦ hc ?_, ?_⟩
      · rw [pairLiftData, Set.indicator_of_notMem h, smul_zero]
      · have h₁ : x'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := (mem_bondCells_of_mem_Bc hxB).1
        rwa [hxx'] at h₁
    · exact absurd rfl hc
  have hνl (c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom) : ν c ∈ G.lie := by
    by_cases h₀ : ν c = 0
    · rw [h₀]
      exact G.zero_mem_lie
    obtain ⟨hc, hxc⟩ := hνc c h₀
    rw [hν]
    split_ifs
    swap
    · exact G.zero_mem_lie
    rw [pairLiftData, Set.indicator_of_mem hc]
    refine G.smul_mem_lie (bondLiftAdjoint_mem_lie 𝔟.hG (hreal c hc hxc).1 fun i y hy ↦ ?_) _
    rw [Form1.cast_apply_eq]
    have hy₁ : siteNbhd {y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm} 1 ⊆ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) := hcells hc hxc (mem_bondsIn.1 (hbB hy)).1
    -- the configuration which is trivial away from `x`
    obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Config N C.size, ∀ i' y', U₁ i' y' = if (i', y') ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) then U z i' y' else 1 := ⟨_, fun _ _ ↦ rfl⟩
    have hUU₁ : EqOnBondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) (U z) U₁ := fun b hb ↦ by rw [hU₁, ite_eq_left (show (b.1, b.2) ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) from hb)]
    have hcut : current (C.spacing 0 : ℂ) 𝔟.hG (U z) i (y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm) = current (C.spacing 0 : ℂ) 𝔟.hG U₁ i (y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm) :=
      current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) 𝔟.hG hUU₁ (b := (i, y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) (innerBondsIn_mono hy₁ (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self _) i))
    rw [hcut]
    refine current_mem_lie 𝔟.hG (C.spacing 0) (fun i' y' ↦ ?_) i _
    rw [hU₁]
    split_ifs with h₁
    · exact hUG (i', y') h₁
    · exact G.carrier.one_mem
  have hstar : QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (fun c ↦ (θ₁ (DomainSeq.lbondCentre _ c) : ℂ) • h𝒳.pairLiftData 𝔟 hL (U z) c) μ x' =
      QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) ν μ x' := by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← Pi.sub_apply, ← map_sub]
    refine QseqStar_apply_eq_zero fun c hc hxc ↦ hc ?_
    rw [Pi.sub_apply, hν, ite_eq_left hxc, sub_self]
  have hsrc : h𝒳.pairSource 𝔟 hL θ θ₁ (U z) (J z) μ x = (θ x : ℂ) • J z μ x + (1 - θ x : ℂ) • QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) ν μ x' := by
    rw [← hstar, pairSource, Form1.cast_apply_eq, cutSource, ← hx', Form1.cast_apply_eq, hxx']
  rw [hsrc, proj_add, proj_smul, proj_smul, RelativeAverage.piProj_self 𝔟.hG (G.lie_subset_lieC hJG)]
  have h₁ : (1 - θ x : ℂ) = ((1 - θ x : ℝ) : ℂ) := by rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [h₁]
  exact 𝔟.hG.add_mem _ (G.smul_mem_lie hJG _) _ (G.smul_mem_lie (piProj_QseqStar_mem_lie 𝔟.hG hνl (fun c hc ↦ (hreal c (hνc c hc).1 (hνc c hc).2).2) μ x') _)

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
