import CoreLean.WalkScalarDirichletMixedHolder
import CoreLean.WalkScalarDirichletSupport
import CoreLean.WalkSecH2
import CoreLean.WalkVectorDirichletCutoff

/-! The output Hölder estimate of a scalar walk factor on a clipped cube. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {T : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2700000 in
-- The shortest-path comparison uses the fine lattice of the clipped sequence.
/-- A Hölder bound in the frame gives the bound with the transported
norm on an enlarged block centred at a retained point. -/
theorem clipped_scalar_output_holder_from_frame (D : Set Fine) (hW : WideDom T D)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (y : Bp T) (hyD : y.1 ∈ D) (hSize : 2 * T.L ^ T.toDomSeq.sc y.1 < SequenceAverages.N0 T)
    {β A : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (v : Fine → Mat) (hv : ∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → v x = 0)
    (hA : Transports.holderNorm T.L (T.toDomSeq.sc y.1) SmallPlaquettes.triv β
      (fun (_ : Unit) => v) ≤ A) :
    Transports.holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => Ad (F.gauge x) (v x)) ≤
      (1 + 12 * T.L * α) * A := by
  let j := T.toDomSeq.sc y.1
  let u := F.gauge
  let V := cfgX (truncD T D F.field)
  let f (x : Fine) := Ad (u x) (v x)
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hα := F.estimate.hα0
  have h32 : 32 * (T.L : ℝ) * α ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (show 32 * (T.L : ℝ) ≤ 64 * (T.L : ℝ) ^ 2 by nlinarith only [sq_nonneg ((T.L : ℝ) - 1), hL]) hα
    exact h.trans F.estimate.hα
  have hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    refine le_trans ?_ F.estimate.hRM8
    nlinarith only [sq_nonneg ((T.L : ℝ) - 1), hL]
  have hRM' : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith only [hRM, hL]
  have hsup (x : Fine) : ‖f x‖ ≤ A := by
    change ‖Ad (u x) (v x)‖ ≤ A
    rw [SupportCont.opNorm_Ad_unitary (F.unitary x)]
    exact (holderNorm_dominates_sup_on_block y SmallPlaquettes.triv hβ₀ hSize v hv x).trans hA
  have hpairs (x z : Fine) (γ : List (Bond (SequenceAverages.N0 T))) (_ : x ≠ z)
      (hd : Blocks.d1 x z ≤ T.L ^ j) (hγ : Transports.IsShortest x z γ) (hn : f z ≠ 0) :
      (∀ bd ∈ γ, U.val bd = (V.gauge u).val bd) ∧
        ∃ w, T.ef w ∈ T.Ω j ∧ Blocks.dinf z w ≤ T.L ^ j := by
    have hz : Blocks.dinf z y.1 < T.L ^ j := lt_of_not_ge fun h => hn (by simp [f, hv z h, Ad])
    have hnD (p : Fine) (hp : Blocks.d1 x p + Blocks.d1 p z = Blocks.d1 x z) : p ∈ nearD T D := by
      have hdist : Blocks.dinf p z ≤ T.L ^ j :=
        (Blocks.dinf_le_d1 p z).trans (by omega)
      by_cases hj : 1 ≤ j
      · apply mem_nearD_of_mem
        apply positive_scale_holder_sites_retained hW hRM' y hj
        have ht := Blocks.dinf_triangle p z y.1
        change Blocks.dinf p y.1 ≤ 2 * T.L ^ j
        omega
      · have hj₀ : j = 0 := by omega
        rw [hj₀, pow_zero] at hz hdist
        have he : z = y.1 := eq_of_dinf_zero T (by omega)
        exact ⟨y.1, hyD, he ▸ hdist⟩
    refine ⟨?_, y.1, T.ef_mem_sc y.1, hz.le⟩
    intro bd hbd
    have hb := Transports.between_of_shortest hγ bd hbd
    exact val_gauge_of_near U V u (nearD T D) hbond bd (hnD _ hb.1) (hnD _ hb.2)
  have hcmp := Transports.holderNorm_cmp_end T F.estimate.hX hα h32 hRM
    (T.toDomSeq.sc_le y.1) U u F.unitary hβ₀ hβ₁ f hsup hpairs
  have hu := SFBounds.holderNorm_gauge_unitary T.L j
    (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)) u F.unitary β (fun (_ : Unit) => v)
  change Transports.holderNorm T.L j (SmallPlaquettes.triv.gauge u) β
    (fun (_ : Unit) => f) = _ at hu
  change Transports.holderNorm T.L j U β (fun (_ : Unit) => f) ≤ _
  rw [hu] at hcmp
  exact hcmp.trans ((add_le_add hA le_rfl).trans_eq (by ring))

section Walk

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Ambient" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 6500000 in
-- The source and cutoff bounds are transported to the local block indices.
/-- The one-cube mixed scalar bound in the actual transported Hölder
norm at a retained output block. -/
theorem scalar_dirichlet_walk_single_mixed_holder (U : Config N (SequenceAverages.N0 S))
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
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y y' : Ambient} (hy : y ∈ ptsQt hM hR (q := q)) (hy' : y' ∈ ptsQt hM hR (q := q))
    (hyD : S.ef y ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y < SequenceAverages.N0 S)
    {β A B : ℝ} (hβ₀ : 0 < β) (hβ' : β < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : Ambient → Mat)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ) → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc y') U β (fun (_ : Unit) => f) ≤ B)
    (ζ : Ambient → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y ≤ (Blocks.dinf z y : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y) ^ β) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    Transports.holderNorm S.L (S.toDomSeq.sc y) U β
      (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ ((H * K * H) (Dd b' U ν f)) z) ≤
      (1 + 12 * S.L * α) * (KHu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) * (Z + I) * (B + 3 * A)) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Ambient := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let V := cfgX (truncD T D F.field)
  let v := SFCov.AdL0 T (fun z => (F.gauge z)⁻¹) f
  let m₁ := mh1 hM hR (q := q) C₁
  let m₂ := mh2 hM hR (q := q) C₁ C₂
  let P := B + 2 * A
  let Λm := P + 12 * T.L * α * A
  let Y (z : Ambient) := (ζ z : ℂ) • Dd b V κ (FL T V (Wf T V) D h (Dd b' V ν v)) z
  let J := KHu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) * (Z + I) * (B + 3 * A)
  have hTL : T.L = S.L := rfl
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hG : H * K * H = FL T U (Wf T U) D h := by rw [hK]; rfl
  have hh (z : Ambient) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hα := F.estimate.hα0
  have hδ := F.estimate.hδ0.le
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hΛm : 0 ≤ Λm := by dsimp only [Λm]; positivity
  have hsupp (z : Ambient) (hz : (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ)) : f z = 0 := by
    apply hf
    rwa [hsy', hTL] at hz
  have hvs (z : Ambient) (hz : (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ)) : v z = 0 := by
    change Ad (F.gauge z)⁻¹ (f z) = 0
    simp [hsupp z hz, Ad]
  have hv (z : Ambient) : hs (v z) ≤ A := by
    change hs (Ad (F.gauge z)⁻¹ (f z)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary z))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfA z)
  let yT' : Bp T := ⟨y', hy'T⟩
  have hmod (z w : Ambient) (hzw : (Blocks.d1 z w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y') :
      hs (v z - v w) ≤ Λm * ((Blocks.d1 z w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β := by
    have h := clipped_scalar_source_frame_modulus (T := T) D hW U F hbond yT'
      hβ₀.le hβ'.le hA hB f (fun z hz => hsupp z (by exact_mod_cast hz)) hfA
      (by change Transports.holderNorm T.L (T.toDomSeq.sc y') U β (fun (_ : Unit) => f) ≤ B
          rwa [hsy', hTL]) z w (by exact_mod_cast hzw)
    change hs (v z - v w) ≤ (B + (12 * T.L * α + 2) * A) *
      ((Blocks.d1 z w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β at h
    have he : B + (12 * T.L * α + 2) * A = Λm := by dsimp only [Λm, P]; ring
    rwa [he] at h
  have hm₁ : 0 ≤ m₁ := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC₁ hLip q y 0).1
  have hm₂ : 0 ≤ m₂ := by
    have hC : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
    dsimp only [m₂, mh2]
    positivity
  have hzS (z : Ambient) (hz : (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf z y : ℝ)) : ζ z = 0 := by
    apply hζs z
    rwa [hsy, hTL] at hz
  have hzM : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β := by
    rw [hsy, hTL]
    exact hζZ
  have hraw := holder_DFD2_on (T := T) F.estimate h hh (m1 := m₁) (m2 := m₂)
    (fun i z => dir_cutoff_first hM hR hD hC₁ hLip q z i) hm₂
    (fun s i t j z hz => dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hSecond q z
      (scalarCubeDir_subset hM hR hme heM hD q hz) s i t j)
    hyT hy'T hA hΛm hβ₀ hβ' hvs hv hmod ζ hZ hI hzS hζI hzM b κ b' ν
  change Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => Y) ≤
    HDFD2r T N δ α β m₁ m₂ Z I (T.toDomSeq.sc y) (T.toDomSeq.sc y') A Λm (T.dF y y') at hraw
  have hK₁ : m₁ * (T.L : ℝ) ^ T.toDomSeq.sc y ≤ Km1 S C₁ := by
    rw [hsy, hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy)
  have hK₁' : m₁ * (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ Km1 S C₁ := by
    rw [hsy', hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy')
  have hK₂ : m₂ * (T.L : ℝ) ^ (2 * T.toDomSeq.sc y) ≤ Km2 S C₁ C₂ := by
    rw [hsy, hTL]
    exact mh2_le hM hR q C₁ C₂ hC₂ (ptsQt_scale hM hR hqt hM₃ hy)
  have hsc : T.toDomSeq.sc y' ≤ T.toDomSeq.sc y + 2 := by
    rw [hsy, hsy']
    have hc := sc_ge_of_near hM hR hqt (x := y) ((ptsQt_mem_walk_cube hM hR hM₃ q hy).trans
      (by have hpos := sM_pos (S := S) q.1; linarith))
    have hc' := ptsQt_scale hM hR hqt hM₃ hy'
    omega
  obtain ⟨hCv, hCg⟩ := consts_nonneg (N := N) F.estimate
  have hbT : Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => Y) ≤
      J * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
    refine hraw.trans ((HDFD2_le (N := N) T hδ hα hβ₀ hβ' hm₁ hm₂ hZ hI hA hP
      (T.dF_nonneg _ _) hCv hCg hK₁ hK₁' hK₂ hsc).trans_eq ?_)
    dsimp only [J, P]
    ring
  have hJ : 0 ≤ J := nonneg_of_le_mul_exp Transports.holderNorm_nonneg hbT (Real.exp_pos _)
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have hdecay : Real.exp (-(7 / 8 * δ * T.dF y y')) ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hbS := hbT.trans (mul_le_mul_of_nonneg_left hdecay hJ)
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
    hβ₀.le hβ'.le Y (fun z hz => by
      change (ζ z : ℂ) • _ = 0
      rw [hzS z (by exact_mod_cast hz), Complex.ofReal_zero, zero_smul]) hbS
  have hY : (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ ((H * K * H) (Dd b' U ν f)) z) =
      (fun (_ : Unit) z => Ad (F.gauge z) (Y z)) := by
    funext _ z
    rw [hG]
    have hval := clipped_scalar_mixed_factor_gauge (T := T) D U F hbond h b κ b' ν f z
    exact (congrArg (fun X : Mat => (ζ z : ℂ) • X) hval).trans (Ad_smul _ _ _).symm
  change Transports.holderNorm S.L (S.toDomSeq.sc y) U β
    (fun (_ : Unit) z => (ζ z : ℂ) • Dd b U κ ((H * K * H) (Dd b' U ν f)) z) ≤ _
  rw [hY]
  change Transports.holderNorm T.L (T.toDomSeq.sc y) U β (fun (_ : Unit) z => Ad (F.gauge z) (Y z)) ≤ _ at hAct
  rw [hTL, hsy] at hAct
  refine hAct.trans_eq ?_
  simp only [J]
  ring

end Walk

end CoreLean.WalkLocal
