import CoreLean.WalkScalarDirichletMixedHolderOutput
import CoreLean.WalkScalarDirichletMixedChain
import CoreLean.WalkHolderW
import CoreLean.WalksGH

/-! The first output Hölder bound for the clipped scalar inverse factor. -/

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
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The coefficient in the first-factor estimate, apart from the output spacing. -/
noncomputable def scalarFirstHolderCoeff (T S : SeqDom) (N : ℕ) (δ α β C₁ C₂ Z I : ℝ) : ℝ :=
  max 0 ((1 + 12 * S.L * α) *
    (QDFu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) Z I * (16 * T.L * Csc T N * (T.L : ℝ) ^ 6)))

omit [NeZero N] in
/-- The first difference of a cutoff field vanishes on an enlarged block
whose centre lies outside the cutoff stencil. -/
theorem scalar_dirichlet_holder_stencil_zero (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (y : Bp S) (hy : y.1 ∉ ptsQt hM hR (q := q))
    (b : Bool) (κ : Fin 4) (f : Fine → Mat) {x : Fine}
    (hx : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1) :
    Dd b U κ (hCDir (N := N) S hM hR hD q f) x = 0 := by
  have hz (z : Fine) (hd : Blocks.dinf z x ≤ 1) : hCDir (N := N) S hM hR hD q f z = 0 := by
    have hcut : hWDir S hM hR hD q z = 0 := by
      by_contra hz
      exact hy (Finset.mem_filter.2 ⟨y.2, x, hx, z, hd, dir_cutoff_ne_zero hM hR hD hz⟩)
    change (hWDir S hM hR hD q z : ℂ) • f z = 0
    rw [hcut, Complex.ofReal_zero, zero_smul]
  rw [Dd_congr_at b U κ (l' := 0) (w := x) (hz x (by rw [dinf_self'' S]; omega))
    (hz _ (dinf_sh_le b κ x))]
  cases b <;> simp [Dd, Dfw, Dbw, Ad]

set_option maxHeartbeats 1400000 in
-- The derivative only tests two sites of the first cutoff factor.
/-- A localized first derivative of a concrete walk vanishes in the local
Hölder seminorm if the enlarged output block misses the first stencil. -/
theorem scalar_dirichlet_walk_holder_outside_first (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (y : Bp S) (hy : y.1 ∉ ptsQt hM hR (q := q))
    (b : Bool) (κ : Fin 4) (f : Fine → Mat) (β : ℝ) (ζ : Fine → ℝ)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → ζ z = 0) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ (WalksG.walkTerm Δ H G q l f) z) = 0 := by
  intro H G Δ
  let v := G q (H q ((l.map fun r => WalksG.Kp Δ (H r) * G r * H r).prod f))
  have hzero (z : Fine) : (ζ z : ℂ) • Dd b U κ (H q v) z = 0 := by
    by_cases hz : (Blocks.dinf z y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1
    · rw [scalar_dirichlet_holder_stencil_zero hM hR hD U q y hy b κ v hz, smul_zero]
    · rw [hζs z (le_of_not_gt hz), Complex.ofReal_zero, zero_smul]
  refine le_antisymm ((Transports.holderNorm_le_iff le_rfl).2 ?_) Transports.holderNorm_nonneg
  intro i x x' path hne hd hp
  change _ * ‖Ad (U.hol path) ((ζ x' : ℂ) • Dd b U κ (H q v) x') -
    (ζ x : ℂ) • Dd b U κ (H q v) x‖ ≤ 0
  rw [hzero x', hzero x]
  simp [Ad]

set_option maxHeartbeats 3200000 in
-- The cube embedding identifies block scales while the norms use the ambient configuration.
/-- A signed first difference of the concrete first factor maps a block source
to the transported local Hölder space with one power of the output spacing. -/
theorem scalar_dirichlet_first_factor_holder (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4)
    {y y' : Fine} (hy : y ∈ ptsQt hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (hyD : S.ef y ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y < SequenceAverages.N0 S)
    {β A : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hA : 0 ≤ A)
    (f : Fine → Mat) (hf : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y ≤ (Blocks.dinf z y : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y) ^ β) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let C := QDFu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) Z I * (16 * T.L * Csc T N * (T.L : ℝ) ^ 6)
    Transports.holderNorm S.L (S.toDomSeq.sc y) U β
      (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ ((H * K * H) f) z) ≤
      (1 + 12 * S.L * α) * C * (S.L : ℝ) ^ S.toDomSeq.sc y * Real.exp (-(7 / 8 * δ * S.dF y y')) * A := by
  intro T H K C
  let hqt := inD_of_inDdir S hM hR hD hq
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let Y (z : Fine) := (ζ z : ℂ) • Dd b V κ (FL T V (Wf T V) D h v) z
  have hTL : T.L = S.L := rfl
  have hh (z : Fine) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hvs (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y') : v z = 0 := by
    rw [hsy'] at hz
    change Ad (F.gauge z)⁻¹ (f z) = 0
    simp [hf z hz, Ad]
  have hv (z : Fine) : hs (v z) ≤ A := by
    change hs (Ad (F.gauge z)⁻¹ (f z)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary z))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfA z)
  have hm₁ i z := dir_cutoff_first hM hR hD hC₁ hLip q z i
  have hm₂ : 0 ≤ m₂ := by
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    dsimp only [m₂, mh2]
    positivity
  have hzS (z : Fine) (hz : (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf z y : ℝ)) : ζ z = 0 := by
    apply hζs z
    rwa [hsy, hTL] at hz
  have hzM : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β := by
    rw [hsy, hTL]
    exact hζZ
  have hraw := holder_DF2_on' (T := T) (m1 := m₁) (m2 := m₂) F.estimate h hh hm₁
    (LipSteps.lip_of_steps h (fun z μ => (hm₁ μ z).1)) hm₂
    (fun s i t j z hz => dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hSecond q z
      (scalarCubeDir_subset hM hR hme heM hD q hz) s i t j)
    b κ (y := y) hy'T hA hvs hv hβ₀ hβ₁ ζ hZ hI hzS hζI hzM
  let aj := (T.L : ℝ) ^ T.toDomSeq.sc y
  let B := 16 * T.L * Csc T N * (T.L : ℝ) ^ 6
  let Q := QDF T N δ α β m₁ m₂ Z I (T.toDomSeq.sc y)
  let Q' := QDFu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) Z I
  have hK₁ : m₁ * aj ≤ Km1 S C₁ := by
    dsimp only [aj]
    rw [hsy, hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy)
  have hK₂ : m₂ * (T.L : ℝ) ^ (2 * T.toDomSeq.sc y) ≤ Km2 S C₁ C₂ := by
    rw [hsy, hTL]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQt_scale hM hR hqt hM₃ hy)
  have hQbound := QDF_le T N (δ := δ) F.estimate.hα0 hβ₀ hβ₁ hZ hI (T.toDomSeq.sc y) hK₁ hK₂
  change Q * (T.L : ℝ) ^ (3 * T.toDomSeq.sc y) ≤ Q' * aj at hQbound
  have hsc : T.toDomSeq.sc y' ≤ T.toDomSeq.sc y + 2 := by
    rw [hsy, hsy']
    have hy₀ := sc_ge_of_near hM hR hqt (x := y) ((ptsQt_mem_walk_cube hM hR hM₃ q hy).trans
      (by have hpos := sM_pos (S := S) q.1; linarith))
    have hy'₀ := (ptsQ_scale hM hR hqt hM₃ hy').2
    omega
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hM₀ : M0 T (Csc T N) y' A 0 ≤ B * (T.L : ℝ) ^ (3 * T.toDomSeq.sc y) * A := by
    have hs := pow_le_pow_right₀ hL (show 3 * T.toDomSeq.sc y' ≤ 6 + 3 * T.toDomSeq.sc y by omega)
    rw [pow_add] at hs
    unfold M0
    simp only [mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hA) (by positivity)).trans_eq (by unfold B; ring)
  have hQ₀ : 0 ≤ Q := by
    have hzero := holder_DF2_on' (T := T) (m1 := m₁) (m2 := m₂) F.estimate h hh hm₁
      (LipSteps.lip_of_steps h (fun z μ => (hm₁ μ z).1)) hm₂
      (fun s i t j z hz => dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hSecond q z
        (scalarCubeDir_subset hM hR hme heM hD q hz) s i t j)
      b κ (y := y) hy'T zero_le_one (lam := 0) (fun _ _ => rfl)
      (fun x => by rw [Pi.zero_apply, SupportCont.hs_zero]; exact zero_le_one)
      hβ₀ hβ₁ ζ hZ hI hzS hζI hzM
    have hP : 0 < Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' 1 0 := by unfold M0 Csc; positivity
    exact nonneg_of_mul_nonneg_left (Transports.holderNorm_nonneg.trans hzero) hP
  have hM₀₀ : 0 ≤ M0 T (Csc T N) y' A 0 := by unfold M0; positivity
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have hdec := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have hdec' : Real.exp (-phiY T δ y' y) ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) := by
    unfold phiY
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith only [F.estimate.hδ0]) (S.dF_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left hdec F.estimate.hδ0.le)
  have hbS : Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => Y) ≤
      C * aj * Real.exp (-(7 / 8 * δ * S.dF y y')) * A := by
    refine hraw.trans ?_
    change Q * (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' A 0) ≤ _
    calc
      _ ≤ Q * (Real.exp (-(7 / 8 * δ * S.dF y y')) * (B * (T.L : ℝ) ^ (3 * T.toDomSeq.sc y) * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hdec' hM₀ hM₀₀ (Real.exp_pos _).le) hQ₀
      _ = (Q * (T.L : ℝ) ^ (3 * T.toDomSeq.sc y)) * (B * Real.exp (-(7 / 8 * δ * S.dF y y')) * A) := by ring
      _ ≤ (Q' * aj) * (B * Real.exp (-(7 / 8 * δ * S.dF y y')) * A) :=
        mul_le_mul_of_nonneg_right hQbound (by positivity)
      _ = _ := by change _ = (Q' * B) * aj * Real.exp _ * A; ring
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
    hβ₀.le hβ₁.le Y (fun z hz => by
      change (ζ z : ℂ) • _ = 0
      rw [hzS z (by exact_mod_cast hz), Complex.ofReal_zero, zero_smul]) hbS
  have hG : H * K * H = FL T U (Wf T U) D h := by
    have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
      simp only [K, scalarCubeOp, dite_eq_left hq]
      rfl
    rw [hK]
    rfl
  have hY : (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ ((H * K * H) f) z) =
      (fun (_ : Unit) z => Ad (F.gauge z) (Y z)) := by
    funext _ z
    rw [hG]
    have hz := clipped_scalar_factor_Dd_gauge (T := T) D U F hbond h b κ f z
    exact (congrArg (fun X : Mat => (ζ z : ℂ) • X) hz).trans (Ad_smul _ _ _).symm
  rw [hY]
  change Transports.holderNorm T.L (T.toDomSeq.sc y) U β (fun (_ : Unit) z => Ad (F.gauge z) (Y z)) ≤ _ at hAct
  dsimp only [aj] at hAct
  rw [hTL, hsy] at hAct
  exact hAct.trans_eq (by ring)

set_option maxHeartbeats 2100000 in
-- Block decomposition applies before the differentiated factor and the output cutoff.
/-- The first Hölder factor controls an arbitrary source by its block suprema. -/
theorem scalar_dirichlet_first_holder_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4) (y : Bp S) (hy : y.1 ∈ ptsQt hM hR (q := q))
    (hyD : S.ef y.1 ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (f : Fine → Mat)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ ((H * K * H) f) z) ≤
      (scalarFirstHolderCoeff T S N δ α β C₁ C₂ Z I * (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S f z := by
  classical
  intro T H K
  let A := DdL b U κ * (H * K * H)
  let C := scalarFirstHolderCoeff T S N δ α β C₁ C₂ Z I
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let Iq := ptsB hM hR q
  have hA (z : Bp S) (hz : z ∉ Iq) : A (blkPart S.toDomSeq z.1 f) = 0 := by
    change DdL b U κ (H (K (H (blkPart S.toDomSeq z.1 f)))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero, map_zero]
  have hEq : (fun (_ : Unit) x => (ζ x : ℂ) • A f x) =
      (fun (_ : Unit) x => ∑ z ∈ Iq, (ζ x : ℂ) • A (blkPart S.toDomSeq z.1 f) x) := by
    funext _ x
    rw [apply_of_supported_blocks A f Iq hA, Finset.sum_apply, Finset.smul_sum]
  change Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • A f x) ≤ _
  rw [hEq]
  refine (holderNorm_sum_le S Iq (fun z x => (ζ x : ℂ) • A (blkPart S.toDomSeq z.1 f) x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hbd (x : Fine) : ‖blkPart S.toDomSeq z.1 f x‖ ≤ nrmB S f z :=
    (norm_blkPart_le S z f x).trans (blkPart_nrmB_le S z f)
  have hb := scalar_dirichlet_first_factor_holder hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
    F hW hbond b κ hy ((mem_ptsB hM hR).1 hz) hyD hSize hβ₀ hβ₁
    (nrmB_nonneg _ _) (blkPart S.toDomSeq z.1 f) (blkPart_supp S.toDomSeq z.2 f) hbd ζ hZ hI hζs hζI hζZ
  refine hb.trans ?_
  calc
    _ ≤ C * a * Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S f z := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg S.L) _)) (Real.exp_pos _).le) (nrmB_nonneg _ _)
      exact le_max_right _ _
    _ = _ := by ring

set_option maxHeartbeats 2750000 in
-- The first factor changes the output norm and the remaining factors keep the block sup norm.
/-- The first-difference Hölder estimate for concrete scalar walks of any length
at a retained output block. -/
theorem scalar_dirichlet_walk_first_holder (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S))
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hframe : ∀ r (hr : (toDomainsDirichlet S hM hR hD).InD r),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hr) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD r) U α (dsf0 S)))
    (hB : 0 ≤ B) (hCoeff : Cw S N (dsf0 S) α C₁ C₂ ≤ B)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (b : Bool) (κ : Fin 4) (y : Bp S) (hy : y.1 ∈ ptsQt hM hR (q := q))
    (hyD : S.ef y.1 ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (l : List Cube) (f : Fine → Mat)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β)
    (Dω : Bp S → ℝ) (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q l),
      WalksG.IsLow (ptsB hM hR) (fun (w z : Bp S) => S.dF w.1 z.1) l y z (Dω z)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H := hCDir (N := N) S hM hR hD
    let K := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD U r)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let C := scalarFirstHolderCoeff T S N (dsf0 S) α β C₁ C₂ Z I
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ (WalksG.walkTerm Δ H K q l f) z) ≤
      (C * (S.L : ℝ) ^ S.toDomSeq.sc y.1) * ((B / (S.L : ℝ) ^ S.mM) * c) ^ l.length *
        ∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(7 / 16 * dsf0 S * Dω z)) * nrmB S f z := by
  classical
  intro T H K Δ C c
  let P : Module.End ℂ (Fine → Mat) := piD (S.ef ⁻¹' ΩD)
  let Fq (r : Cube) := H r * K r * H r
  let E (r : Cube) := P * (WalksG.Kp Δ (H r) * K r * H r)
  let d (w z : Bp S) := S.dF w.1 z.1
  let ρ := 7 / 8 * dsf0 S
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let k := B / (S.L : ℝ) ^ S.mM
  let Φ (g : Fine → Mat) := Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ g z)
  have hL : (0 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos.le
  have hCa : 0 ≤ C * a := mul_nonneg (le_max_left _ _) (pow_nonneg hL _)
  have hk : 0 ≤ k := div_nonneg hB (pow_nonneg hL _)
  have hF (g : Fine → Mat) : Φ (Fq q g) ≤ C * a *
      ∑ z ∈ ptsB hM hR q, Real.exp (-(ρ * d y z)) * nrmB S g z :=
    scalar_dirichlet_first_holder_blocks hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
      F hW hbond b κ y hy hyD hSize hβ₀ hβ₁ g ζ hZ hI hζs hζI hζZ
  have hE (r : Cube) : WalksG.FBound (nrmB S) d ρ (fun g => E r g) (ptsB hM hR r) (fun _ => k) :=
    (scalar_dirichlet_walk_block_factors hM hR hme heM hD U hM₃
      hC₁ hLip hC₂ hSecond hframe hB hCoeff r).2
  have hρ : 0 < ρ := mul_pos (by norm_num) (dsf0_pos S)
  have heq : WalksG.walkTerm Δ H K q l f = Fq q (WalksG.applyE (fun r g => E r g) l f) :=
    scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U q l f
  change Φ (WalksG.walkTerm Δ H K q l f) ≤ _
  rw [heq]
  have h := WalksG.walk_bound_phi (pts := ptsB hM hR) (d := d) (δ := ρ) (nrm := nrmB S)
    (fun _ _ => nrmB_nonneg _ _) (fun _ _ => S.dF_nonneg _ _) hρ Φ
    (fun r g => Fq r g) (fun r g => E r g) hCa hk q y hF hE (hsum_inst S hsum) l f Dω hDω
  have hr : ρ / 2 = 7 / 16 * dsf0 S := by dsimp only [ρ]; ring
  simpa only [hr] using h

end CoreLean.WalkLocal
