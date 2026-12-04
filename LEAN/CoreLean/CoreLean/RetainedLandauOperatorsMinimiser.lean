import CoreLean.PairDirichletMinimiser

/-! The constrained minimisation statement for the first supported lift. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  ConcretePairing PairConcrete SFBounds SequenceSymmetry CompressedInverse
  BlockFormDirichlet BlockFormDirichlet.LayerBump Blocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxHeartbeats 1500000 in
/-- Both ends of a positive-scale layer bond meet the wide fine-lattice condition. -/
private theorem retained_landau_positive_layer_mem
    (ΩD : Set (Tor (ellT S.L S.mT))) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (c : LBond S) (hj : 0 < c.scale) :
    c ∈ retainedLayerBonds S ΩD := by
  let x := initialFine S c
  let z := ynext S c.scale x c.1.2.2
  have hx : S.ef x = c.1.2.1 := ef_initialFine S c
  have hz : S.ef z = S.bend c.scale c.1.2.1 c.1.2.2 := by rw [ef_ynext, hx]; rfl
  have hEnds : S.ef x ∈ S.Ω c.scale ∨ S.ef z ∈ S.Ω c.scale := by
    have hstep : c.1.2.1 + SequenceIndex.step S c.scale c.1.2.2 =
        S.bend c.scale c.1.2.1 c.1.2.2 := by
      unfold SeqDom.bend
      congr 1
      funext i
      simp [SequenceIndex.step, Pi.single_apply]
    rw [hx, hz, ← hstep]
    exact c.property.2.2.1
  have hNear : dist (S.ef x) (S.ef z) ≤ sp S.L S.k c.scale := by
    rw [hx, hz]
    exact S.dist_bend _ _ _
  have hBoth (u v : Site (SequenceAverages.N0 S)) (hu : S.ef u ∈ S.Ω c.scale)
      (hv : dist (S.ef v) (S.ef u) ≤ sp S.L S.k c.scale) : v ∈ S.ef ⁻¹' ΩD := by
    by_cases hj1 : c.scale = 1
    · rw [hj1] at hu hv
      apply hWide v u hu
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), sp, pow_one] at hv
      have hη := eta_pos (k := S.k) S.Lpos
      have hn := le_of_mul_le_mul_right hv hη
      have hh : (S.L : ℝ) ≤ 5 * S.L := by linarith [Nat.cast_nonneg (α := ℝ) S.L]
      exact_mod_cast hn.trans hh
    · have hp := S.layer_bonds_i_two hRM c.property.1 hu
        (hv.trans (by
          have hsp : 0 < sp S.L S.k c.scale := Lattices.sp_pos S.Lpos _
          calc
            _ = 1 * sp S.L S.k c.scale := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hsp.le))
      exact (hWide.hwide v (S.Ω_anti (show 1 ≤ c.scale - 1 by omega) hp)).1
  rcases hEnds with h | h
  · exact ⟨hx ▸ hBoth x x h (by simpa only [dist_self] using (Lattices.sp_pos S.Lpos c.scale).le),
      hz ▸ hBoth x z h (by rwa [dist_comm])⟩
  · exact ⟨hx ▸ hBoth z x h hNear,
      hz ▸ hBoth z z h (by simpa only [dist_self] using (Lattices.sp_pos S.Lpos c.scale).le)⟩

set_option maxRecDepth 4096 in
omit [NeZero N] in
/-- The full average of a supported field vanishes on each layer bond
missing from the wide Dirichlet domain. -/
theorem retained_landau_Qseq_zero_off_layer {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (V : Config N (SequenceAverages.N0 S)) (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) :
    Qseq S (fun _ => True) logM V A c = 0 := by
  have hj : c.scale = 0 := by
    by_contra h
    exact hc (retained_landau_positive_layer_mem ΩD hRM hWide c (Nat.pos_of_ne_zero h))
  let x := initialFine S c
  let i := c.1.2.2
  have hx : S.ef x = c.1.2.1 := ef_initialFine S c
  have hx' : S.ef (x + unit _ i) = S.bend c.scale c.1.2.1 c.1.2.2 := by
    rw [ef_add_unit, hx, hj]
  have hOff : x ∉ bondsOf (S.ef ⁻¹' ΩD) i := by
    intro h
    apply hc
    exact ⟨hx ▸ h.1, hx' ▸ h.2⟩
  have hZ := congrFun (congrFun hA i) x
  change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun y => piProj hG (A i y)) x = A i x at hZ
  rw [Set.indicator_of_notMem hOff] at hZ
  rw [Qseq_scale_zero S _ _ _ _ c hj, ← hx, crd_zero_emb]
  exact hZ.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency true in
-- Compare energies in the same supported precision, dropping both constraints on the variation.
/-- The supported first-order lift is the unique minimiser of the
physical Hessian energy on the real affine Landau constraint space. -/
theorem retained_landau_Hpi_unique_minimum {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (ν : retainedLayerBonds S ΩD → Mat)
    (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (hAreal : ∀ i x, A i x ∈ G.lie) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let d := data[V,J,ΩD]
    let Q := Qseq S (fun _ => True) logM V
    let Rd := RsD S hG (fun _ => True) logM V 1 D ∘ₗ Ds1L (aC S) V
    let H := dirichletHpi hG ΩD V J (extendLayerData S ν)
    let Cπ := dirichletDeltaPi S hG d
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - Cπ
    let Hess := hessLin (aC S) hG (aC_ne S) V
    IsUnit (ckern P T) →
    (∀ B : Forms, P B = B → (∀ i x, B i x ∈ G.lie) → B ≠ 0 →
      0 < (pairForm1 (aC S) B (T B)).re) →
    (∀ i x, H i x ∈ G.lie) →
    Rd H = 0 → Rd A = 0 →
    (∀ c : retainedLayerBonds S ΩD, Q H c.val = ν c) →
    (∀ c : retainedLayerBonds S ΩD, Q A c.val = ν c) →
    A ≠ H →
    (1 / 2 : ℝ) * (pairForm1 (aC S) H (Hess H)).re <
      (1 / 2 : ℝ) * (pairForm1 (aC S) A (Hess A)).re := by
  intro D P d Q Rd H Cπ T Hess hT hPos hHR hRH hRA hQH hQA hNe
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let W := A - H
  let F := dirichletGpi S hG d
  let Qs := QseqStar S (fun _ => True) logM V
  let μ := retainedLayerInverseL hG ΩD V F (extendLayerData S ν)
  have hHE : H = F (Qs μ) := rfl
  have hH : P H = H := P_cinv (T := T) (piF1_idem hG D) _
  have hW : P W = W := by dsimp only [W]; rw [map_sub, hA, hH]
  have hWR (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : W i x ∈ G.lie := by
    change A i x - H i x ∈ G.lie
    simpa only [sub_eq_add_neg] using hG.add_mem _ (hAreal i x) _ (G.neg_mem_lie (hHR i x))
  have hWne : W ≠ 0 := sub_ne_zero.mpr hNe
  have hQEq : Q A = Q H := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · exact (hQA ⟨c,hc⟩).trans (hQH ⟨c,hc⟩).symm
    · exact (retained_landau_Qseq_zero_off_layer hG ΩD hRM hWide V A hA c hc).trans
        (retained_landau_Qseq_zero_off_layer hG ΩD hRM hWide V H hH c hc).symm
  have hQW : Q W = 0 := by dsimp only [W]; rw [map_sub, hQEq, sub_self]
  have hTH : P (T H) = P (Qs μ) := by
    rw [hHE]
    change P (T (cinv P T (Qs μ))) = P (Qs μ)
    exact P_T_cinv (piF1_idem hG D) hT (Qs μ)
  have hPW (Y : Forms) : B W (P Y) = B W Y := by
    change B W (piF1 hG D Y) = B W Y
    rw [← CriticalSequence.piF1_symm hG D (aC S), hW]
  have hCross : B W (T H) = 0 := by
    calc
      _ = B W (P (T H)) := (hPW _).symm
      _ = B W (P (Qs μ)) := by rw [hTH]
      _ = B W (Qs μ) := hPW _
      _ = B (Qs μ) W := pairForm1_symm _ W (Qs μ)
      _ = pairLB S N μ (Q W) := QseqStar_spec S _ _ V μ W
      _ = 0 := by rw [hQW, map_zero (pairLB S N μ)]
  have hSym : B W (T H) = B H (T W) := by
    let ΔA := DeltaAD S hG d.inN d.log V 1 D (aC_ne S)
    have hΔ : B (ΔA W) H = B W (ΔA H) := DAD_symm S hG d hK0 hKD W H hW hH
    have hCs : B (Cπ W) H = B W (Cπ H) := deltaPiFor_symm S d _ _ _
    change B W ((ΔA - Cπ) H) = B H ((ΔA - Cπ) W)
    simp only [LinearMap.sub_apply, map_sub]
    rw [← hΔ, ← hCs, pairForm1_symm _ (ΔA W) H, pairForm1_symm _ (Cπ W) H]
  have hCross' : B H (T W) = 0 := hSym.symm.trans hCross
  have hEnergy (X : Forms) (hR : Rd X = 0) :
      B X (T X) = B X (Hess X) + B X (constraintOp S (fun _ => True) logM V 1 X) := by
    have hΛ : dirichletGaugeFunction S hG d X = 0 := by
      change Gp S hG d.inN d.log V 1 D (Rd X) = 0
      rw [hR, map_zero]
    have hC : B X (Cπ X) = 0 := by
      change pairForm1 (aC S) X (deltaPiFor S d (dirichletGaugeFunction S hG d) X) = 0
      rw [pairForm1_symm, deltaPiFor, symOp_diag]
      change pairForm1 (aC S)
        (defect1 V (dirichletGaugeFunction S hG d X) X +
          defect3 (aC S) V (dirichletGaugeFunction S hG d X) (dirichletGaugeFunction S hG d X)) J = 0
      simp only [hΛ, map_zero, LinearMap.zero_apply, add_zero]
    change B X (Hess X + D0L (aC S) V (Rd X) +
      constraintOp S (fun _ => True) logM V 1 X - Cπ X) = _
    rw [hR, map_zero (D0L (aC S) V), add_zero, map_sub, map_add, hC, sub_zero]
  have hQEnergy : B A (constraintOp S (fun _ => True) logM V 1 A) =
      B H (constraintOp S (fun _ => True) logM V 1 H) := by
    let weight := mulW (N := N) (fun c : LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ)^2)⁻¹)
    change B A (Qs (weight (Q A))) = B H (Qs (weight (Q H)))
    calc
      _ = pairLB S N (weight (Q A)) (Q A) :=
        (pairForm1_symm (aC S) A _).trans (QseqStar_spec S _ _ V _ A)
      _ = pairLB S N (weight (Q H)) (Q H) := by rw [hQEq]
      _ = _ := (QseqStar_spec S _ _ V _ H).symm.trans (pairForm1_symm (aC S) _ H)
  have hSplit : B A (T A) = B H (T H) + B W (T W) := by
    have he : A = H + W := by rw [add_comm]; exact (sub_add_cancel A H).symm
    conv_lhs => rw [he]
    rw [map_add T, LinearMap.map_add₂, map_add (B H), map_add (B W), hCross, hCross',
      add_zero, zero_add]
  have hEnergySplit : B A (Hess A) = B H (Hess H) + B W (T W) := by
    rw [hEnergy A hRA, hEnergy H hRH, hQEnergy] at hSplit
    rw [add_right_comm] at hSplit
    exact add_right_cancel hSplit
  have hp := hPos W hW hWR hWne
  have he := congrArg Complex.re hEnergySplit
  rw [Complex.add_re] at he
  change (1 / 2 : ℝ) * (B H (Hess H)).re < (1 / 2 : ℝ) * (B A (Hess A)).re
  linarith

end

end CoreLean.WalkLocal
