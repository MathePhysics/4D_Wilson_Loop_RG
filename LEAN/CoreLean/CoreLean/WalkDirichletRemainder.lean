module

public import CoreLean.WalkDirichletBridge
public import CoreLean.WalkFBound

@[expose] public section

/-! The scalar walk-factor estimate on the retained Dirichlet sites. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)

private lemma dir_cutoff_mem (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) :
    0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
  (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)

/-- Nonzero Dirichlet cutoffs have support inside the corresponding torus
cutoff, so the torus neighborhood count also bounds the Dirichlet factors. -/
theorem dir_cutoff_ne_zero {q : (WalkBridge.toScales S hM hR).Idx} {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0) :
    hW S hM hR q x ≠ 0 := by
  classical
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra h
    exact hx (by simp [hWDir, Domains.hpu, h])
  have ht := inD_of_inDdir S hM hR hD hq
  intro hzero
  simp only [hW, Domains.hpu, ite_eq_left ht, div_eq_mul_inv] at hzero
  have hp : 0 < max (Real.sqrt ((WalkBridge.toDomains S hM hR).N2 (lift S x))) 1 :=
    (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right _ _)
  have hφ := (mul_eq_zero.mp hzero).resolve_right (inv_ne_zero hp.ne')
  exact hx (by simp [hWDir, Domains.hpu, hq, hφ])

private lemma dir_cutoff_add_unit (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) (i : Fin 4) :
    hWDir S hM hR hD q (x + unit _ i) = (toDomainsDirichlet S hM hR hD).hpu q
      (lift S x + eta S.L S.k • Pi.single i (1 : ℝ)) := by
  obtain ⟨w, hw, he⟩ := lift_add_unit x i
  simp only [hWDir, he]
  exact hpu_periodic _ q _ w hw

private lemma dir_cutoff_sub_unit (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) (i : Fin 4) :
    hWDir S hM hR hD q (x - unit _ i) = (toDomainsDirichlet S hM hR hD).hpu q
      (lift S x - eta S.L S.k • Pi.single i (1 : ℝ)) := by
  obtain ⟨w, hw, he⟩ := lift_add_unit (x - unit _ i) i
  rw [sub_add_cancel] at he
  have e : lift S x - eta S.L S.k • Pi.single i (1 : ℝ) = lift S (x - unit _ i) + w := by
    rw [he]
    abel
  simp only [hWDir, e]
  exact (hpu_periodic _ q _ w hw).symm

lemma dir_cutoff_first {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) (i : Fin 4) :
    |hWDir S hM hR hD q (x + unit _ i) - hWDir S hM hR hD q x| ≤
        (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k ∧
      |hWDir S hM hR hD q (x - unit _ i) - hWDir S hM hR hD q x| ≤
        (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k := by
  have hK : 0 ≤ (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 := by
    have := (WalkBridge.toScales S hM hR).s_pos q.1
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have heta := eta_pos (k := S.k) S.Lpos
  have h₀ : ((Blocks.dinf (x + unit (SequenceAverages.N0 S) i) x : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast dinf_add_unit x i
  have h₁ : ((Blocks.dinf (x - unit (SequenceAverages.N0 S) i) x : ℕ) : ℝ) ≤ 1 := by
    have h := dinf_add_unit (x - unit (SequenceAverages.N0 S) i) i
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    exact_mod_cast h
  exact ⟨(hWDir_lip S hM hR hD hC0 hC q _ x).trans (mul_le_mul_of_nonneg_left (by nlinarith) hK),
    (hWDir_lip S hM hR hD hC0 hC q _ x).trans (mul_le_mul_of_nonneg_left (by nlinarith) hK)⟩

/-- The centered second difference at a retained site has the full
inverse-square cube-size bound, including at the Dirichlet boundary. -/
theorem dir_cutoff_second {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2) (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|)) (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) (hx : S.ef x ∈ ΩD) (i : Fin 4) :
    |hWDir S hM hR hD q (x + unit _ i) + hWDir S hM hR hD q (x - unit _ i) -
      2 * hWDir S hM hR hD q x| ≤
        (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2 := by
  let D := toDomainsDirichlet S hM hR hD
  have hDmem : lift S x ∈ D.ΩD := by
    change qT (ellT S.L S.mT) (lift S x) ∈ ΩD
    rwa [qT_lift]
  set e : Fin 4 → ℝ := eta S.L S.k • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)
  have he : ‖e‖ ≤ (WalkBridge.toScales S hM hR).η := norm_smul_single_le _ (eta_pos S.Lpos).le i
  have hn : ‖-e‖ ≤ (WalkBridge.toScales S hM hR).η := by simpa only [norm_neg] using he
  have h := D.pu_second hC10 hC1 hC20 hC2 q hDmem he hn
  rw [dir_cutoff_add_unit hM hR hD, dir_cutoff_sub_unit hM hR hD]
  have e₀ : lift S x + e + -e = lift S x := by abel
  have e₁ : lift S x + -e = lift S x - e := by abel
  rw [e₀, e₁] at h
  have e₂ : D.hpu q (lift S x + e) + D.hpu q (lift S x - e) - 2 * hWDir S hM hR hD q x =
      -(D.hpu q (lift S x) - D.hpu q (lift S x + e) - D.hpu q (lift S x - e) + D.hpu q (lift S x)) := by
    simp only [D, hWDir]
    ring
  rw [e₂, abs_neg]
  exact h

section CubeFactor

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
variable {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
-- The local gauge, lattice coordinates and block summations are dependent.
/-- The scale-sensitive scalar factor estimate on a retained Dirichlet site.
The local small-field estimates may be taken on a clipped cube domain. -/
theorem factor_dirichlet [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (Dloc : Set (Site (SequenceAverages.N0 S)))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) Dloc B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) Dloc B))) η
      Dloc δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) Dloc =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) Dloc B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) Dloc B)))
          Dloc * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) Dloc *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) Dloc *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) Dloc B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) Dloc B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) Dloc B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) Dloc B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) Dloc B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) Dloc B))))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) (hxloc : x ∈ Dloc) (hxΩ : S.ef x ∈ ΩD)
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → ‖μ x'‖ ≤ ν z) :
    ‖commE S.toDomSeq U (Wf S U) (hWDir S hM hR hD q) x
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) Dloc
          (hmul (hWDir S hM hR hD q) μ))‖ ≤
      ∑ z ∈ ptsQ hM hR (q := q), Kfac (cubeT hM hR hq hme heM) N δ α₁
          ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k)
          ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2)
          ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
            ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k)) ((S.toDomSeq).sc y) *
        (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set h := hWDir S hM hR hD q
  have hWc := isWalkCube_of_InD hM hR hq
  have hnear := near_of_ptsQ hM hR hq hM3 hy hx
  have hsM := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  -- the scales agree at `x`, and `x` lies in the Dirichlet domain
  have hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x
      (hnear.trans (by push_cast; linarith)) n
  -- the factor in the frame of the local sequence
  refine (factor_U D Dloc U
    (cfgX (truncD T Dloc B)) u hu hGp hDl hDg h hsc hxloc μ).trans_le ?_
  -- `y` as a point of the local sequence
  have hbcT : bc (D.toSeqDom).toDomSeq x = y := by
    have : bc (D.toSeqDom).toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hsc]; rfl
    exact this.trans hx
  have hyT : y ∈ detB (D.toSeqDom).toDomSeq := hbcT ▸ Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have hxT : x ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc y) y := by
    have := mem_blk_bc D.toSeqDom x
    rwa [hbcT] at this
  have hscy : (D.toSeqDom).toDomSeq.sc y = S.toDomSeq.sc y := by
    have h1 : (D.toSeqDom).toDomSeq.sc y = (D.toSeqDom).toDomSeq.sc x := by
      have := sc_bc (D.toSeqDom).toDomSeq x
      rwa [hbcT] at this
    have h2 : S.toDomSeq.sc y = S.toDomSeq.sc x := by rw [← hx, sc_bc]
    exact h1.trans (hsc.trans h2.symm)
  have hs0 := (WalkBridge.toScales S hM hR).s_pos q.1
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hm1p : 0 ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k := by positivity
  have hm3p : 0 ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
      ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) := by positivity
  -- the bounds of `h_□` at `x` and in its block
  have hm3 : ∀ x' ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc y) y, |h x - h x'| ≤
      (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
        ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) := by
    intro x' hx'
    refine (hWDir_lip S hM hR hD hC10 hC1 q x x').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ heta.le
    have d1 := dinf_le_half D.toSeqDom hxT
    have d2 := dinf_le_half D.toSeqDom hx'
    have ht := Blocks.dinf_triangle x y x'
    rw [Blocks.dinf_comm y x'] at ht
    have hh : (2 * Blocks.half S.L ((D.toSeqDom).toDomSeq.sc y) + 1 : ℝ) = (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      rw [← hscy]; exact_mod_cast Blocks.two_half_add_one S.L_odd _
    have e1 : (Blocks.dinf x x' : ℝ) ≤ Blocks.dinf x y + Blocks.dinf x' y := by exact_mod_cast ht
    have e2 : (Blocks.dinf x y : ℝ) ≤ Blocks.half S.L ((D.toSeqDom).toDomSeq.sc y) := by exact_mod_cast d1
    have e3 : (Blocks.dinf x' y : ℝ) ≤ Blocks.half S.L ((D.toSeqDom).toDomSeq.sc y) := by exact_mod_cast d2
    linarith
  -- the bounds of the argument on the blocks of the local sequence
  set lam := SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ) with hlam
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hΛ : ∀ z, 0 ≤ Λ z := fun z => by simp only [hΛdef]; split_ifs; exacts [hν0 z, le_rfl]
  have hbd : ∀ z : Site (SequenceAverages.N0 S), z ∈ detB (D.toSeqDom).toDomSeq →
      ∀ x' ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc z) z, hs (lam x') ≤ Λ z := by
    intro z hz x' hx'
    by_cases h0 : h x' = 0
    · have : lam x' = 0 := by
        simp only [hlam, SFCov.AdL0_apply, hmul, h0, Complex.ofReal_zero, zero_smul]
        simp [Ad]
      rw [this]
      simpa [hs, hs2, ntr] using hΛ z
    · have hnx' := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
      have hsc' : (D.toSeqDom).toDomSeq.sc x' = S.toDomSeq.sc x' :=
        sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x'
          (hnx'.le.trans (by push_cast; linarith)) n
      have hbz : bc (D.toSeqDom).toDomSeq x' = z := bc_of_mem_blk _ hz hx'
      have hbS : bc S.toDomSeq x' = z := by
        have : bc (D.toSeqDom).toDomSeq x' = bc S.toDomSeq x' := by unfold bc; rw [hsc']; rfl
        exact this.symm.trans hbz
      have hzP : z ∈ ptsQ hM hR (q := q) := by
        unfold ptsQ
        simp only [Finset.mem_filter]
        exact ⟨hbS ▸ Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩,
          x', hbS, x', by rw [dinf_self'' S x']; omega, dir_cutoff_ne_zero hM hR hD h0⟩
      have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      have hmem := dir_cutoff_mem hM hR hD q x'
      calc hs (lam x') = hs (((h x' : ℝ) : ℂ) • μ x') := by
            simp only [hlam, SFCov.AdL0_apply, hmul]
            have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (((h x' : ℝ) : ℂ) • μ x'))
            rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
            exact e.symm
        _ = |h x'| * hs (μ x') := by rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * hs (μ x') := mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hmem.1]; exact hmem.2) (hs_nonneg _)
        _ = hs (μ x') := one_mul _
        _ ≤ ‖μ x'‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
        _ ≤ ν z := hν z hzP x' hbS
  have hF := factor_frame H h hm1p hm3p hyT hxT (fun μ' => dir_cutoff_first hM hR hD hC10 hC1 q x μ')
    (fun μ' => dir_cutoff_second hM hR hD hC10 hC1 hC20 hC2 q x hxΩ μ') hm3 lam Λ hΛ hbd
  refine hF.trans ?_
  rw [hscy]
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hCv := hcn.1
  have hCg := hcn.2
  have hδ := H.hδ0
  have hK : 0 ≤ Kfac T N δ α₁ ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k)
      ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2)
      ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k))
      ((S.toDomSeq).sc y) := by
    unfold Kfac
    positivity
  refine sum_conv _ _ _ hK _ _ ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z

end CubeFactor

end WalkLocal
end CoreLean
