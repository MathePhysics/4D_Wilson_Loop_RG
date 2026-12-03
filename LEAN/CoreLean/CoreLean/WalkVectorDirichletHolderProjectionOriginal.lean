import CoreLean.WalkVectorDirichletHolderEllipticOriginal
import CoreLean.WalkVectorDirichletProjectionCommTranspose

/-! The transposed projection commutator on original determining blocks. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  BlockCalc Transports SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 7800000 in
/-- The transposed projection commutator has the cutoff Hölder row
with an inverse-large-block coefficient on the original lattice. -/
theorem vector_dirichlet_transposed_projection_commutator_holder_original
    {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    {Bv Bg b H ρ γ c C₁ β A Z₀ Zβ : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hJ : ∀ i x, ‖J i x‖ ≤ H) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2) (hc : 0 ≤ c)
    (hC₁ : 0 ≤ C₁) (hprof : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ)
    (hM3 : 3 ≤ S.mM) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hA : 1 ≤ A)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hyQ : q ∈ holderCutoffCubes hM hR y)
    (hp : p ∈ inF hM hR (q := q)) (ζ : Site (SequenceAverages.N0 S) → ℝ) (i : Fin 4)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hTrans : VectorBlockTransports S U y A)
    (hsrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let Q : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U D
    let h := hWDir S hM hR hD q
    let K := (776 * max C₁ 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
      (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (ρ ≤ 7 / 8 * dsf1 T N) → ClippedVectorKernel T U F Bv Bg →
    (2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c) →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ →
    2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F (HL h (Q J) - Q (HL h J))) i x) ≤
      vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ * (S.L : ℝ) ^ 2 * c *
        Real.exp (-(ρ / 8 * dB S y p)) *
        (SequenceAverages.a0 S ^ 2 * c * (S.L : ℝ) ^ 4 * (b * K * Real.exp (4 * γ) * (4 * H))) := by
  classical
  dsimp only
  intro hρ' hF hε₂ hsum hQ hRM
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hpnear := inF_near hM hR hqt p hp
  have hdet : p.1 ∈ detB T.toDomSeq := (detB_near_iff hM hR hqt hme heM
    (hpnear.trans (by linarith [sM_pos (S := S) q.1]))).mpr p.2
  let p' : Bp T := ⟨p.1, hdet⟩
  let JT : Form1 N (SequenceAverages.N0 T) := J
  have hlocal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : J i x ≠ 0) :
      bc T.toDomSeq x = p.1 := by
    have hbS : bc S.toDomSeq x = p.1 := by
      by_contra hh
      exact hx (hsrc i x hh)
    have h : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = p := Subtype.ext hbS
    have hnear := blkI_ne_near hM hR hqt (inF_near hM hR hqt) (x := x) (by simp [blkI, h, hp])
    exact (bc_local_eq hM hR hqt hme heM hnear).trans hbS
  have hnorm : nrmB1 T JT p' ≤ 4 * H := by
    unfold nrmB1
    calc
      _ ≤ ∑ _i : Fin 4, H := Finset.sum_le_sum fun i _ =>
        nrmB_le_of (S := T) (v := JT i) (y := p') hH (fun x _ => hJ i x)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hzero (z : Bp T) (hz : z ≠ p') : nrmB1 T JT z = 0 := by
    unfold nrmB1
    refine Finset.sum_eq_zero fun i _ =>
      le_antisymm (nrmB_le_of (S := T) (v := JT i) (y := z) le_rfl (fun x hx => ?_)) (nrmB_nonneg _ _)
    have hbc := bc_of_mem_blk T.toDomSeq z.2 hx
    have hf : J i x = 0 := by
      by_contra hh
      exact hz (Subtype.ext (hbc.symm.trans (hlocal i x hh)))
    exact (norm_eq_zero.mpr (show JT i x = 0 from hf)).le
  let D := scalarCubeDir hM hR hme heM hD q
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let Q : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U D
  let h := hWDir S hM hR hD q
  let K := (776 * max C₁ 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
    (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
  have hK : 0 ≤ K := by
    have h := sub_pos.mpr hγS
    have hmax : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [K]
    positivity
  have hvar (x : Site (SequenceAverages.N0 S)) (hx : x ∈ D)
      (z : Site (SequenceAverages.N0 S)) : |h z - h x| ≤ K * Real.exp (γ * T.dF x z) := by
    dsimp only [D, scalarCubeDir] at hx
    rw [dite_eq_left hq] at hx
    have hdist : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 :=
      hx.2
    have hr := rho_zero_add_le hM hR hme heM (r := 0) hqt
    have hη := eta_pos (k := S.k) S.Lpos
    have hs := sM_pos (S := S) q.1
    have hn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
      push_cast at hr
      linarith
    exact dir_cutoff_weighted_variation hM hR hD hme heM hq S.one_le_R hC₁ hprof hn hγS z
  have hRead (f : Form1 N (SequenceAverages.N0 S)) :
      F (fun i => (bondsOf D i).indicator (f i)) = F f := by
    have he : piF1 hG D (fun i => (bondsOf D i).indicator (f i)) = piF1 hG D f := by
      funext i x
      change (bondsOf D i).indicator (fun z => piProj hG ((bondsOf D i).indicator (f i) z)) x =
        (bondsOf D i).indicator (fun z => piProj hG (f i z)) x
      by_cases hx : x ∈ bondsOf D i
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx]
    have hp (v : Form1 N (SequenceAverages.N0 S)) : F (piF1 hG D v) = F v :=
      cinv_P (piF1_idem hG D) v
    rw [← hp (fun i => (bondsOf D i).indicator (f i)), he, hp]
  let L := (S.L : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let zβ := Zβ + Z₀ * (k₁ * L)
  have hTL : T.L = S.L := rfl
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hA₀ := zero_le_one.trans hA
  have hzβ : 0 ≤ zβ := by dsimp only [zβ, k₁]; positivity
  obtain ⟨yT, hyval, hySc, hCut, hTT⟩ :=
    vector_dirichlet_transfer_holder_test hM hR hme heM hD q hq hM3 U y hyQ ζ
      hβ₀ hβ₁ hZ₀ hZβ hC₁ hprof hζ hTrans
  have hbound := clipped_vector_transposed_projection_commutator_holder T U D F Q h J p'
    hBv hBg hb (by positivity : 0 ≤ 4 * H) hK hρ hγ hγρ hc hρ' hF hε₂ hsum hQ
    hnorm hzero hvar hRead yT i (fun x => ζ x * h x) hβ₀ hβ₁ hA hZ₀ hzβ hRM hLink hTT hCut
  dsimp only at hbound
  rw [show T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 from hySc, hTL] at hbound
  let W := HL h (Q J) - Q (HL h J)
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F W) i x) =
      (fun (_ : Unit) x => ((ζ x * h x : ℝ) : ℂ) • F W i x) := by
    funext _ x
    simp only [HL_apply, hmul, Complex.ofReal_mul, mul_smul]
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F W) i x) ≤ _
  rw [he]
  refine hbound.trans ?_
  let ε := Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G₀ := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M (e : ℝ) := V * L ^ 2 * Real.exp (2 * (e * (8 * L)) + ρ * (8 * L))
  let C (e : ℝ) := A * (G₀ * (2 * L) * Real.exp (ρ * (L + 2))) * L *
    Real.exp (e * (8 * L) + ρ * (8 * L + 2))
  have hε : ε ≤ Real.log S.L := by
    dsimp only [ε]
    apply div_le_self (Real.log_nonneg hL)
    change 1 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    rw [hTL] at hRM
    linarith only [hRM, hL]
  have hMCmp : M ε ≤ M (Real.log S.L) := by dsimp only [M, V]; gcongr
  have hC : C ε ≤ C (Real.log S.L) := by dsimp only [C, G₀]; gcongr
  have hValue : Z₀ * C ε + A * zβ * M ε ≤ vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ := by
    change _ ≤ Z₀ * C (Real.log S.L) + A * zβ * M (Real.log S.L)
    gcongr
  have hDist : Real.exp (-(ρ / 8 * dB T yT p')) ≤ Real.exp (-(ρ / 8 * dB S y p)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    change S.dF y.1 p.1 ≤ T.dF yT.1 p.1
    rw [hyval]
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  gcongr
  unfold vectorValueHolderFactorConstant
  positivity

set_option maxHeartbeats 2800000 in
/-- The separation of the cutoff and the exterior source supplies the
inverse-large-block factor before the Green composition. -/
theorem vector_dirichlet_exterior_projection_BB
    {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 < ρ) :
    let D := S.ef ⁻¹' ΩD
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D
    let A := vectorDirichletDP hG S U D
    let I := ptsB hM hR q
    let O := outF hM hR (q := q)
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (DfwL S U κ * P * DbwL S U ν : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
      (nrmB S) (nrmB S) Finset.univ Finset.univ b (-2) ρ) →
    BB (aB S) (dB S)
      (HL (blkI S I) * A * HL (blkI S O) : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
      (nrmB1 S) (nrmB1 S) I O
      (4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 *
        (b * ((8 * (S.L : ℝ) ^ 3 / ρ) / (S.L : ℝ) ^ S.mM))) (-2) (ρ / 2) := by
  classical
  dsimp only
  intro hP
  let hqt := inD_of_inDdir S hM hR hD hq
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 (S.ef ⁻¹' ΩD)
  let I := ptsB hM hR q
  let O := outF hM hR (q := q)
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let gap := M / (4 * L ^ 3)
  let b' := b * ((8 * L ^ 3 / ρ) / M)
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hb' : 0 ≤ b' := by dsimp only [b']; positivity
  have hgap (y : Bp S) (hy : y ∈ I) (z : Bp S) (hz : z ∈ O) : gap ≤ dB S y z :=
    (projectionNearF_distance hM hR hqt hML y (ptsB_subset_projectionNearF hM hR q hy)).2
      z.1 (Finset.mem_filter.mp hz).2
  have hgain : b * Real.exp (-(ρ / 2 * gap)) ≤ b' := by
    have hp : 0 < ρ / 2 * gap := by dsimp only [gap]; positivity
    have he : Real.exp (-(ρ / 2 * gap)) ≤ (ρ / 2 * gap)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hp ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    refine (mul_le_mul_of_nonneg_left he hb).trans_eq ?_
    dsimp only [b', gap]
    field_simp [hρ.ne', hM₀.ne', hL.ne'] <;> ring
  have hproj (κ ν : Fin 4) := BB_gain (fun f y => nrmB_nonneg f y) hρ.le
    (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le) hgap
    (BB_blk_out (BB_blk_in hb (hP κ ν)))
  have hv := BB_vector_of_mixed_scalar S U P ((SequenceAverages.a0 S : ℝ) : ℂ) I O
    hb' (fun κ ν => BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) hgain (hproj κ ν))
  exact hv

end WalkLocal
end CoreLean
