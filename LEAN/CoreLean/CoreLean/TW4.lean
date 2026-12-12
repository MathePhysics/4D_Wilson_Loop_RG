import CoreLean.TW3
import CoreLean.WalkScalarDirichlet
import CoreLean.WalkKerDsrc
import CoreLean.SFOpBridge
import CoreLean.SFL2Dual

/-! # `lem:transposed-walks`(iii): the identity `eq:transposed-laplacian`

BALABAN_CORE.tex, proof of `lem:transposed-walks`, "the identity" (l. 10146–10148). With `K'(h) = hΔ' - Δ'h` and
`Δ' = Δ_𝐔 + Q'^*𝖺Q'` on the `0`-forms (`DeltaP_eq`: `a₀²(Δ_𝐔 + Q'^*𝖺Q') = Δ'` at unit spacing, `Lap_scale'`),
`h_□Δ_𝐔f = Δ'(h_□f) + K'(h_□)f - h_□Q'^*𝖺Q'f`; and `G'_□Δ'(h_□f) = h_□f` on the support of `h_□`: the local operator
of `□` agrees with `Δ'` there (`scalar_cover`, `scalar_agree`, the steps of `scalar_first_remainder_cubes`), so
`h_□Δ'G'_□h_□ = h_□²` (`scalar_hloc_right`), and by the symmetry of `Δ'`, `h_□`, and `G'_□` for the pairing `P₀`
(`DeltaS_symm`, `P0_hmul`, `cinv_symm`) also `h_□G'_□Δ'h_□ = h_□²` (`scalar_hloc_left`). Applying `h_□G'_□` gives
`eq:transposed-laplacian` (`transposed_laplacian_identity`), at every configuration at which the compressed local
operator of `□` is invertible.
* `dist_dir_cutoff'`, `scalar_cover`, `scalar_agree`, `scalar_hloc_right`, `P0_piD`, `hloc_left_End`,
  `scalar_hloc_left`, `transposed_laplacian_identity`. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldDecay SFBounds WalkBridge PartitionUnity CompressedInverse Set
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

lemma dist_dir_cutoff' {q : Cube} {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0) :
    dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := by
  apply lt_of_not_ge fun h => hx (hWDir_support S hM hR hD q ?_)
  have heq : dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S x)
      (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) = dist (S.ef x) (cubeC hM hR (q := q)) := by
    rw [dT_eq, dist_eq_norm]
    rfl
  rwa [heq]

variable {N : ℕ}

local notation "Form" => Fine → Matrix (Fin N) (Fin N) ℂ

/-- The sites at which `h_□` does not vanish lie in the clipped domain of `□`. -/
lemma scalar_cover (q : Cube) (x : Fine) (hx : S.ef x ∈ ΩD) (hn : hWDir S hM hR hD q x ≠ 0) :
    x ∈ scalarCubeDir hM hR hme heM hD q := by
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hq
    exact hn (by simp [hWDir, Domains.hpu, hq])
  simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
  refine ⟨hx, ?_⟩
  have hd := dist_dir_cutoff' hM hR hD hn
  have hpos := sM_pos (S := S) q.1
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤
    (5 + 0 : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
  have hsum : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
  nlinarith

-- Agreement uses the two dependent local-sequence bridges at a retained site (as in `scalar_first_remainder_cubes`).
/-- The global and the local operator agree after `h_□` on the retained domain. -/
lemma scalar_agree (U : Config N (SequenceAverages.N0 S)) (q : Cube) :
    piD (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * DeltaS S.toDomSeq U (Wf S U) *
        cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) * hCDir S hM hR hD q =
      piD (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * scalarCubeOp hM hR hme heM hD U q *
        cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) * hCDir S hM hR hD q := by
  classical
  refine LinearMap.ext fun f => ?_
  funext x
  simp only [mul_apply_eq_comp, piD_apply]
  by_cases hx : x ∈ S.ef ⁻¹' ΩD
  · simp only [ite_eq_left hx]
    by_cases hn : hWDir S hM hR hD q x = 0
    · simp [hCDir, hn]
    have hq : (toDomainsDirichlet S hM hR hD).InD q := by
      by_contra hq
      exact hn (by simp [hWDir, Domains.hpu, hq])
    let hq' := inD_of_inDdir S hM hR hD hq
    have hd := dist_dir_cutoff' hM hR hD hn
    have hpos := sM_pos (S := S) q.1
    have hsc : (cubeDS hM hR hme heM (r := 0) hq').sc x = S.toDomSeq.sc x :=
      sc_local_eq (cubeLoc hM hR hme heM (r := 0) hq') fun n =>
        agree hR hme heM (by omega : 0 ≤ 4) (isWalkCube_of_InD hM hR hq') x (hd.le.trans (by nlinarith)) n
    have he (v : Form) : scalarCubeOp hM hR hme heM hD U q v x = DeltaS S.toDomSeq U (Wf S U) v x := by
      simp only [scalarCubeOp, dite_eq_left hq]
      exact DeltaS_local_eq (cubeLoc hM hR hme heM (r := 0) hq') U v hsc
    let v := cinv (piD (scalarCubeDir hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q) (hCDir S hM hR hD q f)
    change (hWDir S hM hR hD q x : ℂ) • DeltaS S.toDomSeq U (Wf S U) v x =
      (hWDir S hM hR hD q x : ℂ) • scalarCubeOp hM hR hme heM hD U q v x
    rw [he]
  · simp only [ite_eq_right hx]


/-- **`h_□Δ'G'_□h_□ = h_□²`** on the retained domain, when the compressed local operator of `□` is invertible
(the per-cube step of `scalar_first_remainder_dirichlet`). -/
theorem scalar_hloc_right (U : Config N (SequenceAverages.N0 S)) (q : Cube)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q))) :
    piD (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * DeltaS S.toDomSeq U (Wf S U) *
        cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) * hCDir S hM hR hD q =
      piD (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * hCDir S hM hR hD q := by
  classical
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let T := scalarCubeOp hM hR hme heM hD U q
  let G := cinv (piD D) T
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · have hqP : P * H * piD D = P * H := by
      refine LinearMap.ext fun f => ?_
      funext x
      by_cases hx : x ∈ S.ef ⁻¹' ΩD
      · by_cases hh : hWDir S hM hR hD q x = 0
        · simp [P, H, hCDir, piD_apply, hx, hh, mul_apply_eq_comp]
        · simp [P, H, D, hCDir, piD_apply, hx, scalar_cover hM hR hme heM hD q x hx hh, mul_apply_eq_comp]
      · simp [P, piD_apply, hx, mul_apply_eq_comp]
    have hInv : piD D * T * G = piD D := LinearMap.ext (P_T_cinv (piD_idem _) (hK hq))
    change P * H * DeltaS S.toDomSeq U (Wf S U) * G * H = P * H * H
    rw [scalar_agree hM hR hme heM hD U q]
    change P * H * T * G * H = P * H * H
    calc
      _ = P * H * (piD D * T * G) * H := by
        simpa only [mul_assoc] using (congrArg (fun Z : Module.End ℂ Form => Z * T * G * H) hqP).symm
      _ = _ := by rw [hInv, hqP]
  · have hzero : H = 0 := by
      refine LinearMap.ext fun f => ?_
      funext x
      simp [H, hCDir, hWDir, PartitionUnity.Domains.hpu, hq]
    change P * H * DeltaS S.toDomSeq U (Wf S U) * G * H = P * H * H
    rw [hzero]
    simp

/-- `π_D` is symmetric for `P₀`. -/
lemma P0_piD (X : Set Fine) (a b : Form) : P0 (piD X a) b = P0 a (piD X b) := by
  rw [P0_apply', P0_apply']
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ X <;> simp [piD_apply, hx]

/-- **The locality on the left from the locality on the right** for linear endomorphisms symmetric for a
nondegenerate form (`hloc_left_of` for `Module.End`). -/
lemma hloc_left_End {V : Type*} [AddCommGroup V] [Module ℂ V] (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    (Δ hq Gq : Module.End ℂ V) (hΔ : ∀ v w, B (Δ v) w = B v (Δ w)) (hh : ∀ v w, B (hq v) w = B v (hq w))
    (hG : ∀ v w, B (Gq v) w = B v (Gq w)) (hloc : hq * Δ * Gq * hq = hq * hq) :
    hq * Gq * Δ * hq = hq * hq := by
  refine LinearMap.ext fun v => ?_
  have key : ∀ w, B ((hq * Gq * Δ * hq) v - (hq * hq) v) w = 0 := fun w => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simp only [Module.End.mul_apply]
    rw [hh, hG, hΔ, hh]
    have := congrArg (fun T : Module.End ℂ V => T w) hloc
    simp only [Module.End.mul_apply] at this
    rw [this, ← hh, ← hh]
  exact sub_eq_zero.1 (hB.1 _ key)

/-- **`h_□G'_□Δ'h_□ = h_□²`** at `Ω_D = 𝕋`, when the compressed local operator of `□` is invertible. -/
theorem scalar_hloc_left [NeZero N] (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S)) (q : Cube)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q))) :
    hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) *
        DeltaS S.toDomSeq U (Wf S U) * hCDir S hM hR hD q =
      hCDir (N := N) S hM hR hD q * hCDir S hM hR hD q := by
  classical
  have hr := scalar_hloc_right hM hR hme heM hD U q hK
  simp only [Set.preimage_univ, CoreLean.WalkLocal.piD_univ, one_mul] at hr
  refine hloc_left_End P0 P0_nondeg _ _ _ (fun v w => DeltaS_symm S.toDomSeq U (Wf S U) v w)
    (fun v w => P0_hmul S (hWDir S hM hR hD q) v w) (fun v w => ?_) (by simpa only [mul_assoc] using hr)
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · refine cinv_symm P0 (piD_idem _) (P0_piD _) (fun a b _ _ => ?_) (hK hq) v w
    simp only [scalarCubeOp, dite_eq_left hq]
    exact DeltaS_symm _ U _ a b
  · have hD0 : scalarCubeDir (S := S) hM hR hme heM hD q = ∅ := by simp [scalarCubeDir, hq]
    have h0 : ∀ v : Form, cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) v = 0 :=
      fun v => by
        have := P_cinv (P := piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (T := scalarCubeOp hM hR hme heM hD U q) (piD_idem _) v
        rw [← this, hD0]
        funext x; simp [piD_apply]
    rw [h0, h0, map_zero, LinearMap.zero_apply, map_zero]

/-- **`eq:transposed-laplacian`**: `F_□Δ_𝐔f = h_□²f + E'_□f - F_□Q'^*𝖺Q'f`, with `F_□ = a₀²h_□G'_□h_□`,
`E'_□ = h_□G'_□K'(h_□)` at unit spacing, at a configuration at which the compressed local operator of `□` is
invertible. -/
theorem transposed_laplacian_identity [NeZero N]
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S)) (q : Cube)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (f : Form) :
    let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
    let H := hCDir (N := N) S hM hR hD
    let Gl := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    (a0c ^ 2 • (H q * Gl * H q)) (Lap (PairConcrete.aC S) U f) =
      H q (H q f) + (H q * Gl * WalksG.Kp Δ (H q)) f -
        (a0c ^ 2 • (H q * Gl * H q))
          (SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 f) := by
  intro a0c H Gl Δ
  have ha : a0c ^ 2 ≠ 0 := pow_ne_zero 2 (PairConcrete.aC_ne S)
  -- `a₀²Δ_𝐔f = Δ'f - a₀²Q'^*𝖺Q'f`
  have hP := congrArg (fun T : Module.End ℂ Form => T f) (SFBounds.DeltaP_eq S U)
  simp only [SequenceOperators.DeltaP, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hP
  have hLap : SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U
      (SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U f) = Lap (PairConcrete.aC S) U f := rfl
  rw [hLap] at hP
  have hL : a0c ^ 2 • Lap (PairConcrete.aC S) U f = Δ f -
      a0c ^ 2 • SequenceOperators.constraintOp0 S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 f := by
    have h2 := congrArg (fun v => a0c ^ 2 • v) hP
    have hc : a0c ^ 2 * (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [smul_add, smul_smul, hc, one_smul] at h2
    rw [← h2]; abel
  have hloc := congrArg (fun T : Module.End ℂ Form => T f) (scalar_hloc_left hM hR hme heM hD U q hK)
  simp only [Module.End.mul_apply] at hloc
  have hKp : H q (Δ f) = Δ (H q f) + WalksG.Kp Δ (H q) f := by
    simp only [WalksG.Kp, LinearMap.sub_apply, Module.End.mul_apply]; abel
  simp only [LinearMap.smul_apply, Module.End.mul_apply]
  calc a0c ^ 2 • H q (Gl (H q (Lap (PairConcrete.aC S) U f)))
      = H q (Gl (H q (a0c ^ 2 • Lap (PairConcrete.aC S) U f))) := by simp only [map_smul]
    _ = H q (Gl (H q (Δ f))) - a0c ^ 2 • H q (Gl (H q (SequenceOperators.constraintOp0 S (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 f))) := by
        rw [hL]; simp only [map_sub, map_smul]
    _ = _ := by rw [hKp, map_add, map_add, hloc]

end WalkLocal
end CoreLean
