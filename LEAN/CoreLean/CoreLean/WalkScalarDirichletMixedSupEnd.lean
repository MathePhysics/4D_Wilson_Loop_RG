module

public import CoreLean.WalkScalarDirichletMixedHolder
public import CoreLean.WalkScalarDirichletMixedEnd

@[expose] public section

/-! The source-side bound of the differentiated last scalar factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

-- The commutator and source modulus use the clipped sequence at the two block indices.
/-- The differentiated last scalar factor at a retained site, with
one inverse large-block size and one inverse output spacing. -/
theorem scalar_dirichlet_walk_end_mixed_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (ν : Fin 4)
    {y y' x : Fine} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQt hM hR (q := q))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) (hxR : S.ef x ∈ ΩD)
    {β A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : Fine → Mat)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ) → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc y') U β (fun (_ : Unit) => f) ≤ B) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let E := piD (S.ef ⁻¹' ΩD) * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
    (S.L : ℝ) ^ S.toDomSeq.sc y * ‖E (Dd b U ν f) x‖ ≤
      Real.sqrt N * KEu T S N δ α β C₁ C₂ * (B + 3 * A) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let E := piD (S.ef ⁻¹' ΩD) * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K * H)
  let V := cfgX (truncD T D F.field)
  let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
  let c := commE T.toDomSeq V (Wf T V) h x
    (Gp' T.toDomSeq V (Wf T V) D (hmul h (Dd b V ν v)))
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let p := (S.L : ℝ) ^ S.toDomSeq.sc y
  let a := m₁ * p
  let a' := m₁ * (S.L : ℝ) ^ S.toDomSeq.sc y'
  let P := B + 3 * A
  let Λm := B + (12 * T.L * α + 2) * A
  have hTL : T.L = S.L := rfl
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hp : 0 < p := pow_pos hLp _
  have hα := F.estimate.hα0
  have hδ := F.estimate.hδ0.le
  have hβ' : β < 1 := by linarith only [hβ₁]
  have hΛm : 0 ≤ Λm := by dsimp only [Λm]; positivity
  have hh (z : Fine) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by rw [hsy]; exact hx
  have hsupp (z : Fine) (hz : (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ)) : f z = 0 := by
    apply hf
    rwa [hsy', hTL] at hz
  have hvs (z : Fine) (hz : (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ)) : v z = 0 := by
    change Ad (F.gauge z)⁻¹ (f z) = 0
    simp [hsupp z hz, Ad]
  have hv (z : Fine) : hs (v z) ≤ A := by
    change hs (Ad (F.gauge z)⁻¹ (f z)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary z))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfA z)
  let yT' : Bp T := ⟨y', hy'T⟩
  have hmod (z w : Fine) (hzw : (Blocks.d1 z w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y') :
      hs (v z - v w) ≤ Λm * ((Blocks.d1 z w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β :=
    clipped_scalar_source_frame_modulus (T := T) D hW U F hbond yT'
      hβ₀.le hβ'.le hA hB f (fun z hz => hsupp z (by exact_mod_cast hz)) hfA
      (by change Transports.holderNorm T.L (T.toDomSeq.sc y') U β (fun (_ : Unit) => f) ≤ B
          rwa [hsy', hTL]) z w (by exact_mod_cast hzw)
  have hm₁ : 0 ≤ m₁ := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC₁ hLip q y 0).1
  have ha : 0 ≤ a := mul_nonneg hm₁ hp.le
  have hm₂ : 0 ≤ m₂ := (abs_nonneg _).trans (dir_cutoff_second hM hR hD hC₁ hLip hC₂ hSecond q x hxR 0)
  have hos (z : Fine) (hz : z ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y) : |h x - h z| ≤ a := by
    rw [hsy] at hz
    exact dirichlet_cutoff_osc_in_block hM hR hD hC₁ hLip hx hz
  have hraw := sup_EDp (T := T) F.estimate h hh (m1 := m₁) (m2 := m₂)
    (fun i z => dir_cutoff_first hM hR hD hC₁ hLip q z i) ha hyT hy'T hxT
    (dir_cutoff_second hM hR hD hC₁ hLip hC₂ hSecond q x hxR)
    hos hA hΛm hβ₀ hβ₁ hvs hv hmod b ν
  let k₁ := Km1 S C₁
  let k₂ := Km2 S C₁ C₂
  let z := Real.sqrt N
  let Cv' := Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)
  let Cg' := Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α
  let Cv₀ := 2 * Cv' * NSf T δ
  let Cg₀ := 4 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg' * NSf T δ
  let G₀ := KDV1 T N δ α β A (Λm + a' * A)
  let J := 8 * z * a * (G₀ + Cg₀ * (a * A)) +
    4 * z * Cv₀ * (m₂ * p ^ 2) * ((1 + a) * A) + 4 * z ^ 3 * Cv₀ * a * ((1 + a) * A)
  have hscaled : p * ‖c‖ ≤ J * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
    refine (mul_le_mul_of_nonneg_left hraw hp.le).trans_eq ?_
    rw [hsy, hsy', hTL, pow_mul]
    dsimp only [J, G₀, Cv₀, Cg₀, Cv', Cg', a, a']
    have hp₀ : (S.L : ℝ) ^ S.toDomSeq.sc y ≠ 0 := hp.ne'
    field_simp
    ring
  have hk₁ : a ≤ k₁ := mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ hy).2
  have hk₁' : a' ≤ k₁ := mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy')
  have hk₂ : m₂ * p ^ 2 ≤ k₂ := by
    rw [show p ^ 2 = (S.L : ℝ) ^ (2 * S.toDomSeq.sc y) by rw [mul_comm 2, pow_mul]]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQ_scale hM hR hqt hM₃ hy).2
  have hk₁₀ : 0 ≤ k₁ := ha.trans hk₁
  have hk₂₀ : 0 ≤ k₂ := (mul_nonneg hm₂ (sq_nonneg _)).trans hk₂
  have ha' : 0 ≤ a' := by dsimp only [a']; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hAP : A ≤ P := by dsimp only [P]; linarith only [hA, hB]
  obtain ⟨hCv, hCg⟩ := consts_nonneg (N := N) F.estimate
  have hCv' : 0 ≤ Cv' := hCv
  have hCg' : 0 ≤ Cg' := hCg
  have hNS := NSf_nonneg T δ
  have hCv₀ : 0 ≤ Cv₀ := by dsimp only [Cv₀]; positivity
  have hCg₀ : 0 ≤ Cg₀ := by dsimp only [Cg₀]; positivity
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hA₁ : a * A ≤ k₁ * P := mul_le_mul hk₁ hAP hA hk₁₀
  have hA₂ : (1 + a) * A ≤ (1 + k₁) * P :=
    mul_le_mul (add_le_add le_rfl hk₁) hAP hA (by positivity)
  let K₀ := KDV1 T N δ α β 1 1
  let K₁ := K₀ * (1 + 12 * S.L * α + k₁)
  have hCc : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α β :=
    C2nd_nonneg T hδ (by unfold Csc; positivity) (by positivity) hα hβ₀ hβ' 1
  have hNW : 0 ≤ NW T := by unfold NW; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀, KDV1, Lw]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have h12 : 0 ≤ 12 * (S.L : ℝ) * α := by positivity
  have hG₀ : G₀ ≤ K₁ * P := by
    have hs : 0 ≤ Λm + a' * A := by positivity
    refine (KDV1_le T hδ hα hβ₀ hβ' hA hs).trans ?_
    have hsum : A + (Λm + a' * A) ≤ (1 + 12 * S.L * α + k₁) * P := by
      calc
        _ = P + (12 * (S.L : ℝ) * α + a') * A := by dsimp only [Λm, P]; rw [hTL]; ring
        _ ≤ P + (12 * (S.L : ℝ) * α + k₁) * P :=
          add_le_add le_rfl (mul_le_mul (add_le_add le_rfl hk₁') hAP hA (add_nonneg h12 hk₁₀))
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hsum hK₀).trans_eq (by dsimp only [K₁]; ring)
  have hJ : J ≤ KEu T S N δ α β C₁ C₂ * P := by
    have g₁ : a * (G₀ + Cg₀ * (a * A)) ≤ k₁ * (K₁ * P + Cg₀ * (k₁ * P)) := by
      exact (mul_le_mul_of_nonneg_left (add_le_add hG₀ (mul_le_mul_of_nonneg_left hA₁ hCg₀)) ha).trans
        (mul_le_mul_of_nonneg_right hk₁ (by positivity))
    have g₂ : m₂ * p ^ 2 * ((1 + a) * A) ≤ k₂ * ((1 + k₁) * P) :=
      mul_le_mul hk₂ hA₂ (by positivity) hk₂₀
    have g₃ : a * ((1 + a) * A) ≤ k₁ * ((1 + k₁) * P) :=
      mul_le_mul hk₁ hA₂ (by positivity) hk₁₀
    calc
      _ ≤ (8 * z) * (k₁ * (K₁ * P + Cg₀ * (k₁ * P))) +
          (4 * z * Cv₀) * (k₂ * ((1 + k₁) * P)) + (4 * z ^ 3 * Cv₀) * (k₁ * ((1 + k₁) * P)) := by
        have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left g₁ (by positivity : 0 ≤ 8 * z))
          (mul_le_mul_of_nonneg_left g₂ (by positivity : 0 ≤ 4 * z * Cv₀)))
          (mul_le_mul_of_nonneg_left g₃ (by positivity : 0 ≤ 4 * z ^ 3 * Cv₀))
        simpa only [J, mul_assoc] using h
      _ = _ := by unfold KEu; dsimp only [z, K₁, K₀, Cv₀, Cg₀, Cv', Cg', k₁, k₂]; ring
  have hJ₀ : 0 ≤ J := nonneg_of_le_mul_exp (mul_nonneg hp.le (norm_nonneg c)) hscaled (Real.exp_pos _)
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have hexp : Real.exp (-(7 / 8 * δ * T.dF y y')) ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hframe := scalar_dirichlet_commE_frame_at hM hR hme heM hD U hM₃ hq F hy hx hxR (Dd b U ν f)
  have hsrc := clipped_scalar_source_in_frame (T := T) D U F hbond h b ν f
  have hs₂ : hs2 (E (Dd b U ν f) x) = hs2 c :=
    hframe.trans (congrArg (fun w => hs2 (commE T.toDomSeq V (Wf T V) h x w)) hsrc)
  have hs₀ : hs (E (Dd b U ν f) x) = hs c := congrArg Real.sqrt hs₂
  have hnorm : ‖E (Dd b U ν f) x‖ ≤ z * ‖c‖ := by
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    rw [hs₀]
    exact mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) c) hz
  change p * ‖E (Dd b U ν f) x‖ ≤ _
  calc
    _ ≤ z * (p * ‖c‖) := (mul_le_mul_of_nonneg_left hnorm hp.le).trans_eq (mul_left_comm _ _ _)
    _ ≤ z * (KEu T S N δ α β C₁ C₂ * P * Real.exp (-(7 / 8 * δ * S.dF y y'))) :=
      mul_le_mul_of_nonneg_left (hscaled.trans (mul_le_mul hJ hexp (Real.exp_pos _).le (hJ₀.trans hJ))) hz
    _ = _ := by dsimp only [P, z]; ring

end CoreLean.WalkLocal
