module

public import CoreLean.WalkHolderTE2
public import CoreLean.WalkScalarDirichletMixedHolderOutput
public import CoreLean.TW5

@[expose] public section

/-! # `lem:transposed-walks`(ii): the Hölder bound of the length-zero transposed term with the identity source

BALABAN_CORE.tex, proof of `lem:transposed-walks`(ii), the operator (b) `k ↦ (0, F_□k, 0)` (l. 10140): as
`scalar_dirichlet_transpose_terminal_holder` for the source `D^*_{𝐔}f`, with `holder_F` in the frame of the cube
(`FL_gauge` carries the term to the frame) and with `M₀(z, A, 0) = 16LC_{sc}a_z³A` in place of the two terms of
`holder_FD`; the scales of `y` and `z` differ by at most two, so `a_z³ ≤ L⁶a_y³`.
* `scalarTransposeTerminalHolderCoeffId`, `scalar_dirichlet_transpose_terminal_holder_id`. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- Coefficient of the transposed term of length zero with the identity source in the local Hölder norm. -/
noncomputable def scalarTransposeTerminalHolderCoeffId (S : SeqDom) (N : ℕ) (δ α β C₁ Z I : ℝ) : ℝ :=
  (1 + 12 * S.L * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β) *
    (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) * (S.L : ℝ) ^ 6)

/-- **The length-zero transposed term with the identity source** in the local Hölder norm at a retained output block. -/
theorem scalar_dirichlet_transpose_terminal_holder_id (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    {y z : Fine} (hy : y ∈ ptsQt hM hR (q := q)) (hz : z ∈ ptsQ hM hR (q := q))
    (hyD : S.ef y ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y < SequenceAverages.N0 S)
    {β A : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hA : 0 ≤ A)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z) z → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I)
    (hζZ : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y) ^ β) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    Transports.holderNorm S.L (S.toDomSeq.sc y) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • (H * G * H) f x) ≤
      scalarTransposeTerminalHolderCoeffId S N δ α β C₁ Z I * ((S.L : ℝ) ^ S.toDomSeq.sc y) ^ 2 *
        Real.exp (-(δ * S.dF y z)) * A := by
  classical
  intro H G
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let w := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
  let m := mh1 hM hR (q := q) C₁
  let u (x : Fine) := (ζ x : ℂ) • FL T V (Wf T V) D h w x
  have hTL : T.L = S.L := rfl
  have hδ := F.estimate.hδ0.le
  have hh (x : Fine) : |h x| ≤ 1 := by
    obtain ⟨hp, hu⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hp).trans_le hu
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hzT, hsz⟩ := ptsQ_T hM hR hqt hme heM hM₃ hz
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc z = _ at hsz
  have hws (x : Fine) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z) : w x = 0 := by
    rw [hsz] at hx
    change Ad (F.gauge x)⁻¹ (f x) = 0
    simp [hf x hx, Ad]
  have hwb (x : Fine) : hs (w x) ≤ A := by
    change hs (Ad (F.gauge x)⁻¹ (f x)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary x))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfA x)
  have hm i x := dir_cutoff_first hM hR hD hC₁ hLip q x i
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (hm 0 y).1
  have hzS (x : Fine) (hx : (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ)) : ζ x = 0 := by
    apply hζs x
    rwa [hsy, hTL] at hx
  have hzM : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β := by
    rw [hsy, hTL]
    exact hζZ
  have hraw := holder_F (T := T) F.estimate h hh (m1 := m) hm
    (LipSteps.lip_of_steps h (fun x μ => (hm μ x).1)) (y := y) hzT hA hws hwb hβ₀ hβ₁ ζ hZ hI hzS hζI hzM
  let a := (T.L : ℝ) ^ T.toDomSeq.sc y
  let a' := (T.L : ℝ) ^ T.toDomSeq.sc z
  let Q := QV T N δ β (Z + I * m * a) I (T.toDomSeq.sc y)
  let E := Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3
  let df := Real.exp (-phiY T δ z y)
  let K := (Z + I * Km1 S C₁ + I) * Qc T N δ β * E * (16 * T.L * Csc T N) * (T.L : ℝ) ^ 6
  have hQ : 0 ≤ Q := QV_nonneg T N hβ₀ hβ₁ (by positivity) hI (T.toDomSeq.sc y)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hQc : 0 ≤ Qc T N δ β := by
    have ho := QV_nonneg T N (δ := δ) hβ₀ hβ₁ zero_le_one le_rfl (T.toDomSeq.sc y)
    have he := QV_mul T N δ β 1 0 (T.toDomSeq.sc y)
    change QV T N δ β 1 0 (T.toDomSeq.sc y) * a = (1 + 0 : ℝ) * Qc T N δ β at he
    rw [add_zero, one_mul] at he
    rw [← he]
    exact mul_nonneg ho (by dsimp only [a]; positivity)
  have hma : m * a ≤ Km1 S C₁ := by
    dsimp only [a]
    rw [hsy, hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy)
  have hma' : m * a' ≤ Km1 S C₁ := by
    dsimp only [a']
    rw [hsz, hTL]
    exact mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ hz).2
  have hKm : 0 ≤ Km1 S C₁ := (mul_nonneg hm₀ (by dsimp only [a]; positivity)).trans hma
  have hK : 0 ≤ K := by dsimp only [K, E]; positivity
  have hQmul : Q * a ≤ (Z + I * Km1 S C₁ + I) * Qc T N δ β := by
    have he : Q * a = (Z + I * m * a + I) * Qc T N δ β := QV_mul T N δ β _ _ (T.toDomSeq.sc y)
    rw [he, mul_assoc I]
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hma hI)) le_rfl) hQc
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hya : (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 :=
    sc_ge_of_near hM hR hqt (x := y) ((ptsQt_mem_walk_cube hM hR hM₃ q hy).trans
      (by have hp := sM_pos (S := S) q.1; linarith))
  have hza := (ptsQ_scale hM hR hqt hM₃ hz).2
  have haScale : a' ^ 3 ≤ (T.L : ℝ) ^ 6 * a ^ 3 := by
    dsimp only [a, a']
    rw [← pow_mul, ← pow_mul, ← pow_add, hsy, hsz]
    exact pow_le_pow_right₀ hL (by omega)
  have hP : Q * E * (df * M0 T (Csc T N) z A 0) ≤ K * a ^ 2 * df * A := by
    have he : Q * E * (df * M0 T (Csc T N) z A 0) = Q * E * (16 * T.L * Csc T N) * a' ^ 3 * df * A := by
      unfold M0
      dsimp only [a']
      rw [← pow_mul, mul_comm (T.toDomSeq.sc z) 3]
      ring
    rw [he]
    have hdf : 0 ≤ df := (Real.exp_pos _).le
    have hEC : 0 ≤ Q * E * (16 * T.L * Csc T N) := by dsimp only [E]; positivity
    calc Q * E * (16 * T.L * Csc T N) * a' ^ 3 * df * A
        ≤ Q * E * (16 * T.L * Csc T N) * ((T.L : ℝ) ^ 6 * a ^ 3) * df * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haScale hEC) hdf) hA
      _ = (Q * a) * (E * (16 * T.L * Csc T N) * (T.L : ℝ) ^ 6) * a ^ 2 * df * A := by ring
      _ ≤ ((Z + I * Km1 S C₁ + I) * Qc T N δ β) * (E * (16 * T.L * Csc T N) * (T.L : ℝ) ^ 6) * a ^ 2 * df * A := by
        have hh : 0 ≤ E * (16 * T.L * Csc T N) * (T.L : ℝ) ^ 6 := by dsimp only [E]; positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQmul hh) (by dsimp only [a]; positivity))
          hdf) hA
      _ = _ := by dsimp only [K]; ring
  have hd : df ≤ Real.exp (-(δ * S.dF y z)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y z) hδ))
  have hb : Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => u) ≤
      K * a ^ 2 * Real.exp (-(δ * S.dF y z)) * A := by
    have hr : Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => u) ≤
        Q * E * (df * M0 T (Csc T N) z A 0) :=
      hraw.trans_eq (by dsimp only [Q, E, a, df]; ring)
    exact (hr.trans hP).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by dsimp only [a]; positivity)) hA)
  let yT : Bp T := ⟨y, hyT⟩
  have hyRet : yT.1 ∈ D := by
    change y ∈ scalarCubeDir (S := S) hM hR hme heM hD q
    simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hyD, ptsQt_cubeD hM hR hqt hme heM hM₃ hy ?_⟩
    rw [dinf_self'' S, Nat.cast_zero]
    positivity
  have hSizeT : 2 * T.L ^ T.toDomSeq.sc yT.1 < SequenceAverages.N0 T := by
    change 2 * T.L ^ T.toDomSeq.sc y < SequenceAverages.N0 S
    rwa [hsy, hTL]
  have hAct := clipped_scalar_output_holder_from_frame (T := T) D hW U F hbond yT hyRet hSizeT
    hβ₀.le hβ₁.le u (fun x hx => by
      change (ζ x : ℂ) • _ = 0
      rw [hzS x (by exact_mod_cast hx), Complex.ofReal_zero, zero_smul]) hb
  have hG : H * G * H = FL T U (Wf T U) D h := by
    have he : G = Gp' T.toDomSeq U (Wf T U) D := by simp only [G, scalarCubeOp, dite_eq_left hq]; rfl
    rw [he]
    rfl
  have hEq : FL T U (Wf T U) D h f = SFCov.AdL0 T F.gauge (FL T V (Wf T V) D h w) :=
    FL_gauge (T := T) D U V F.gauge F.inverse_cov h f
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • (H * G * H) f x) =
      (fun (_ : Unit) x => Ad (F.gauge x) (u x)) := by
    funext i x
    have hh : (H * G * H) f = SFCov.AdL0 T F.gauge (FL T V (Wf T V) D h w) :=
      (LinearMap.congr_fun hG f).trans hEq
    exact (congrArg (fun v : Form => (ζ x : ℂ) • v x) hh).trans (Ad_smul _ _ _).symm
  rw [he]
  change Transports.holderNorm T.L (T.toDomSeq.sc y) U β (fun (_ : Unit) x => Ad (F.gauge x) (u x)) ≤ _ at hAct
  rw [hsy, hTL] at hAct
  refine hAct.trans_eq ?_
  dsimp only [K, E, a, scalarTransposeTerminalHolderCoeffId, Qc]
  rw [hsy, hTL, show Csc T N = Csc S N from rfl,
    show C2 T δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) from rfl,
    show CTh T δ (Csc S N) = CTh S δ (Csc S N) from rfl]
  ring

end CoreLean.WalkLocal
