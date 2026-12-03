import CoreLean.WalkClippedScalarMixed
import CoreLean.WalkClippedVectorMixedHolder
import CoreLean.WalkSecFac

/-! Source Hölder moduli for the retained scalar walk factors. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {T : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat

set_option maxHeartbeats 2100000 in
-- The frame and regularity data use the same dependent fine lattice.
/-- A scalar source supported in an enlarged block has a Hölder
modulus in the clipped cube's unitary frame. -/
theorem clipped_scalar_source_frame_modulus (D : Set Fine) (hW : WideDom T D)
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (y : Bp T) {β A B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (f : Form)
    (hf : ∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A)
    (hfB : Transports.holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) => f) ≤ B)
    (x z : Fine) (hxz : Blocks.d1 x z ≤ T.L ^ T.toDomSeq.sc y.1) :
    let v := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
    hs (v x - v z) ≤ (B + (12 * T.L * α + 2) * A) *
      ((Blocks.d1 x z : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β := by
  let v := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
  let j := T.toDomSeq.sc y.1
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hL₀ : (0 : ℝ) ≤ T.L := zero_le_one.trans hL
  have hα := F.estimate.hα0
  have h12 : 0 ≤ 12 * (T.L : ℝ) * α := by positivity
  have h32 : 32 * (T.L : ℝ) * α ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (show 32 * (T.L : ℝ) ≤ 64 * (T.L : ℝ) ^ 2 by nlinarith only [sq_nonneg ((T.L : ℝ) - 1), hL]) hα
    exact h.trans F.estimate.hα
  have hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    refine le_trans ?_ F.estimate.hRM8
    nlinarith only [sq_nonneg ((T.L : ℝ) - 1), hL]
  change hs (v x - v z) ≤ (B + (12 * T.L * α + 2) * A) *
    ((Blocks.d1 x z : ℝ) / (T.L : ℝ) ^ j) ^ β
  by_cases hj : 1 ≤ j
  · have h := clipped_source_modulus_from_holder hW hRM F.estimate.hX hα h32 U F.gauge
      F.unitary hbond y hj hβ₀ hβ₁ f hf hfA hfB x z hxz
    change hs (v x - v z) ≤ (B + 12 * T.L * α * A) *
      ((Blocks.d1 x z : ℝ) / (T.L : ℝ) ^ j) ^ β at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) (Real.rpow_nonneg (by positivity) _))
  have hj₀ : j = 0 := by omega
  have hcoef : 0 ≤ B + (12 * (T.L : ℝ) * α + 2) * A := by positivity
  by_cases he : x = z
  · rw [he, sub_self, RegularAverages.hs_zero']
    exact mul_nonneg hcoef (Real.rpow_nonneg (by positivity) _)
  have hd : Blocks.d1 x z = 1 := by
    have hp := Transports.d1_pos he
    change Blocks.d1 x z ≤ T.L ^ j at hxz
    rw [hj₀, pow_zero] at hxz
    omega
  have hv (w : Fine) : hs (v w) ≤ A := by
    change hs (Ad (F.gauge w)⁻¹ (f w)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary w))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfA w)
  rw [hd, hj₀]
  simp only [Nat.cast_one, pow_zero, div_one, Real.one_rpow, mul_one]
  refine ((RegularAverages.hs_sub_le' _ _).trans (add_le_add (hv x) (hv z))).trans ?_
  linarith only [hB, mul_nonneg h12 hA]

section Walk

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Ambient" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 6100000 in
-- The transformed source uses the local scale while the norm uses the ambient block.
/-- The mixed pointwise estimate for the one-cube scalar walk, with
the Hölder norm formed with the actual transports of the configuration. -/
theorem scalar_dirichlet_walk_single_mixed_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C : ℝ} (hC : 0 ≤ C) (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y y' x : Ambient} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQt hM hR (q := q))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    {β A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : Ambient → Mat)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y' ≤ (Blocks.dinf z y' : ℝ) → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc y') U β (fun (_ : Unit) => f) ≤ B) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    ‖Dd b U κ ((H * K * H) (Dd b' U ν f)) x‖ ≤
      Real.sqrt N * KDu T S N δ α β C * (B + 3 * A) *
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
  let m := mh1 hM hR (q := q) C
  have hTL : T.L = S.L := rfl
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hG : H * K * H = FL T U (Wf T U) D h := by rw [hK]; rfl
  have hh (z : Ambient) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by rw [hsy]; exact hx
  let Λm := B + (12 * T.L * α + 2) * A
  have hα := F.estimate.hα0
  have hδ := F.estimate.hδ0.le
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
  let yT : Bp T := ⟨y', hy'T⟩
  have hmod (z w : Ambient) (hzw : (Blocks.d1 z w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y') :
      hs (v z - v w) ≤ Λm * ((Blocks.d1 z w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β :=
    clipped_scalar_source_frame_modulus (T := T) D hW U F hbond yT
      hβ₀.le (by linarith only [hβ₁]) hA hB f
      (fun z hz => hsupp z (by exact_mod_cast hz)) hfA
      (by change Transports.holderNorm T.L (T.toDomSeq.sc y') U β (fun (_ : Unit) => f) ≤ B
          rwa [hsy', hTL]) z w (by exact_mod_cast hzw)
  have hfr := sup_DFD (T := T) F.estimate h hh (m1 := m)
    (fun i z => dir_cutoff_first hM hR hD hC hLip q z i)
    hyT hy'T hxT hA hΛm hβ₀ hβ₁ hvs hv hmod b κ b' ν
  let a := m * (S.L : ℝ) ^ S.toDomSeq.sc y
  let a' := m * (S.L : ℝ) ^ S.toDomSeq.sc y'
  let k := Km1 S C
  let P := B + 3 * A
  let Cg' := Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α
  let Cv' := Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)
  let c₁ := 4 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg' * NSf T δ
  let c₂ := 2 * Cv' * NSf T δ
  let Lm := Λm + a' * A
  let Cfix := KDV1 T N δ α β A Lm + c₁ * (a * A) + c₂ * (a * A) + c₂ * (a ^ 2 * A)
  have hform : hs (Dd b V κ (FL T V (Wf T V) D h (Dd b' V ν v)) x) ≤
      Cfix * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
    refine hfr.trans (le_of_eq ?_)
    rw [hsy, hsy', hTL, pow_mul]
    dsimp only [Cfix, c₁, c₂, a, Lm, a', Cv', Cg']
    ring
  have hC₃ : 0 ≤ max C 3 := le_max_of_le_left hC
  have hm : 0 ≤ m := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC hLip q y 0).1
  have hk : 0 ≤ k := by dsimp only [k, Km1]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hka : a ≤ k := mh1_le hM hR q C (ptsQ_scale hM hR hqt hM₃ hy).2
  have hka' : a' ≤ k := mh1_le hM hR q C (ptsQt_scale hM hR hqt hM₃ hy')
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hAP : A ≤ P := by dsimp only [P]; linarith only [hA, hB]
  have hβ' : β < 1 := by linarith only [hβ₁]
  have hct := consts_nonneg (N := N) F.estimate
  have hCg : 0 ≤ Cg' := hct.2
  have hCv : 0 ≤ Cv' := hct.1
  have hNS := NSf_nonneg T δ
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  let K₀ := KDV1 T N δ α β 1 1
  have hK₀ : 0 ≤ K₀ := by
    have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
    have hs : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α β :=
      C2nd_nonneg T hδ hCs (by positivity) hα hβ₀ hβ' 1
    have hn : 0 ≤ NW T := by unfold NW; positivity
    dsimp only [K₀, KDV1, Lw]
    positivity
  have h12 : 0 ≤ 12 * (S.L : ℝ) * α := by positivity
  have hLm : 0 ≤ Lm := by dsimp only [Lm, a']; positivity
  have hLmP : A + Lm ≤ (1 + 12 * S.L * α + k) * P := by
    have hstep : (12 * (S.L : ℝ) * α + a') * A ≤ (12 * S.L * α + k) * P :=
      mul_le_mul (by linarith only [hka']) hAP hA (add_nonneg h12 hk)
    calc
      _ = P + (12 * (S.L : ℝ) * α + a') * A := by dsimp only [Λm, Lm, P]; rw [hTL]; ring
      _ ≤ P + (12 * (S.L : ℝ) * α + k) * P := add_le_add le_rfl hstep
      _ = _ := by ring
  have hterm₀ : KDV1 T N δ α β A Lm ≤ K₀ * (1 + 12 * S.L * α + k) * P := by
    refine (KDV1_le T hδ hα hβ₀ hβ' hA hLm).trans ?_
    exact (mul_le_mul_of_nonneg_left hLmP hK₀).trans_eq (by ring)
  have hterm₁ : a * A ≤ k * P := mul_le_mul hka hAP hA hk
  have hterm₂ : a ^ 2 * A ≤ k ^ 2 * P :=
    mul_le_mul (pow_le_pow_left₀ ha hka 2) hAP hA (sq_nonneg _)
  have hcoef : Cfix ≤ KDu T S N δ α β C * P := by
    calc
      _ ≤ K₀ * (1 + 12 * S.L * α + k) * P + c₁ * (k * P) + c₂ * (k * P) + c₂ * (k ^ 2 * P) :=
        add_le_add (add_le_add (add_le_add hterm₀ (mul_le_mul_of_nonneg_left hterm₁ hc₁))
          (mul_le_mul_of_nonneg_left hterm₁ hc₂)) (mul_le_mul_of_nonneg_left hterm₂ hc₂)
      _ = _ := by unfold KDu; dsimp only [K₀, c₁, c₂, Cg', Cv', k]; ring
  have hcoef₀ : 0 ≤ KDu T S N δ α β C * P := by
    refine mul_nonneg ?_ hP
    change 0 ≤ K₀ * (1 + 12 * S.L * α + k) + c₁ * k + c₂ * k + c₂ * k ^ 2
    positivity
  have hdist : S.dF y y' ≤ T.dF y y' := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have hdecay : Real.exp (-(7 / 8 * δ * T.dF y y')) ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hdist (by positivity)))
  have hgauge := clipped_scalar_mixed_factor_gauge (T := T) D U F hbond h b κ b' ν f x
  have hNorm : ‖Dd b U κ ((H * K * H) (Dd b' U ν f)) x‖ =
      ‖Dd b V κ (FL T V (Wf T V) D h (Dd b' V ν v)) x‖ := by
    rw [hG]
    exact (congrArg norm hgauge).trans (SupportCont.opNorm_Ad_unitary (F.unitary x) _)
  change ‖Dd b U κ ((H * K * H) (Dd b' U ν f)) x‖ ≤ _
  rw [hNorm]
  refine (opNorm_le_sqrt_mul_hs _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hform.trans
    (mul_le_mul hcoef hdecay (Real.exp_pos _).le hcoef₀)) (Real.sqrt_nonneg _)).trans_eq ?_
  simp only [P]
  ring

end Walk

end CoreLean.WalkLocal
