import CoreLean.WalkScalarDirichletKernel
import CoreLean.SFDirichletExist
import CoreLean.WalkGRemainder

/-! The exponential source profile persists through the scalar
Dirichlet Neumann series. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

private theorem scalar_exp_profile_conv (S : SeqDom)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 7 / 16 * dsf0 S)
    (y₀ : Site (SequenceAverages.N0 S)) {m : ℝ} (hm : 0 ≤ m) (y : Bp S) :
    (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) *
      (m * Real.exp (-(σ * S.dF z.1 y₀)))) ≤
      (S.toContSeq).c1 (7 / 16) (dsf0 S) * (m * Real.exp (-(σ * S.dF y.1 y₀))) := by
  let ρ := 7 / 16 * dsf0 S
  have hsumρ : (∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1))) ≤
      (S.toContSeq).c1 (7 / 16) (dsf0 S) := by
    have h := hsum_inst S hsum y
    have hrate : 7 / 8 * dsf0 S / 2 = ρ := by dsimp only [ρ]; ring
    rwa [hrate] at h
  change (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) *
      (m * Real.exp (-(σ * S.dF z.1 y₀)))) ≤
    (S.toContSeq).c1 (7 / 16) (dsf0 S) * (m * Real.exp (-(σ * S.dF y.1 y₀)))
  calc
    _ ≤ ∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) *
          (m * Real.exp (-(σ * S.dF y.1 y₀))) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [show Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) *
          (m * Real.exp (-(σ * S.dF z.1 y₀))) =
          m * Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1) - σ * S.dF z.1 y₀) by
        rw [sub_eq_add_neg, Real.exp_add]
        ring]
      rw [show Real.exp (-(ρ * S.dF y.1 z.1)) * (m * Real.exp (-(σ * S.dF y.1 y₀))) =
          m * Real.exp (-(ρ * S.dF y.1 z.1) - σ * S.dF y.1 y₀) by
        rw [sub_eq_add_neg, Real.exp_add]
        ring]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm
      have hd := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 y₀) hσ₀
      have hrate := mul_le_mul_of_nonneg_right hσ (S.dF_nonneg y.1 z.1)
      dsimp only [ρ]
      linarith only [hd, hrate]
    _ = (∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1))) *
          (m * Real.exp (-(σ * S.dF y.1 y₀))) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsumρ (by positivity)

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat

set_option maxHeartbeats 3800000 in
-- The scalar series converges in operator norm before evaluation at a site.
/-- An output map applied to the scalar Green operator preserves the
weighted bound of the mapped first approximation, times the geometric
series factor. -/
theorem scalar_dirichlet_green_profile_of_first_approx (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))
    (A : Module.End ℂ Form) (x : Fine) {b : ℝ}
    (hfirst : let H := hCDir (N := N) S hM hR hD
      let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)
      ∀ (μ : Form) (ν : Fine → ℝ), (∀ z, 0 ≤ ν z) →
        (∀ z, ‖μ z‖ ≤ ν (bc S.toDomSeq z)) →
        (∀ y : Bp S, (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * ν z.1) ≤
          (S.toContSeq).c1 (7 / 16) (dsf0 S) * ν y.1) →
        ‖A (WalksG.G0 H G μ) x‖ ≤ b * ν (bc S.toDomSeq x)) :
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    ‖A (Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' ΩD) f) x‖ ≤
      b * (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀))) / (1 - r) := by
  classical
  dsimp only
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
  let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv
    (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let R : Form →L[ℂ] Form := LinearMap.toContinuousLinearMap ((P * WalksG.Rp Δ H G) * P)
  let G₀ : Form →L[ℂ] Form := LinearMap.toContinuousLinearMap (WalksG.G0 H G)
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let w (z : Fine) := Real.exp (-(σ * S.dF z y₀))
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  have hr₀ : 0 ≤ r := mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hc
  have hr₁ : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hw (z : Fine) : 0 ≤ w z := (Real.exp_pos _).le
  have hRn : ‖R‖ < 1 :=
    scalar_remainder_cubes_norm_lt_one hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
      hsum hframe hsmall
  have hinv := (scalar_series_cubes hM hR hme heM hD U hK hRn).2
  have hpowers (n : ℕ) (z : Fine) : ‖(R ^ n) f z‖ ≤ (r ^ n * m) * w (bc S.toDomSeq z) := by
    induction n generalizing z with
    | zero => simpa only [pow_zero, one_mul, ContinuousLinearMap.one_apply] using hf z
    | succ n ih =>
      let μ : Form := (R ^ n) f
      let ν (z : Fine) := (r ^ n * m) * w z
      have hmₙ : 0 ≤ r ^ n * m := mul_nonneg (pow_nonneg hr₀ n) hm
      have hp := scalar_remainder_cubes_profile hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
        hframe hc μ ν (fun z => mul_nonneg hmₙ (hw z)) ih
        (scalar_exp_profile_conv S hsum hσ₀ hσ y₀ hmₙ) z
      change ‖R μ z‖ ≤ r * ν (bc S.toDomSeq z) at hp
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact hp.trans (le_of_eq (by dsimp only [ν]; rw [pow_succ]; ring))
  let Ev : (Form →L[ℂ] Form) →L[ℂ] Mat :=
    (ContinuousLinearMap.proj x).comp
      ((LinearMap.toContinuousLinearMap A).comp (G₀.comp (ContinuousLinearMap.apply ℂ Form f)))
  have hterms (n : ℕ) : ‖Ev (R ^ n)‖ ≤ (b * (m * w (bc S.toDomSeq x))) * r ^ n := by
    let ν (z : Fine) := (r ^ n * m) * w z
    have hmₙ : 0 ≤ r ^ n * m := mul_nonneg (pow_nonneg hr₀ n) hm
    have hp := hfirst ((R ^ n) f) ν (fun z => mul_nonneg hmₙ (hw z)) (hpowers n)
      (scalar_exp_profile_conv S hsum hσ₀ hσ y₀ hmₙ)
    change ‖Ev (R ^ n)‖ ≤ b * ν (bc S.toDomSeq x) at hp
    exact hp.trans (le_of_eq (by dsimp only [ν]; ring))
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  have hbound := hgeom.mul_left (b * (m * w (bc S.toDomSeq x)))
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterms hbound
  have hEv := (Ev.hasSum (summable_geometric_of_norm_lt_one hRn).hasSum).tsum_eq
  change ‖A (cinv P Δ f) x‖ ≤ b * (m * w (bc S.toDomSeq x)) / (1 - r)
  have hvalue : A (cinv P Δ f) x = ∑' n, Ev (R ^ n) := by
    rw [hinv]
    change Ev (∑' n, R ^ n) = _
    exact hEv.symm
  rw [hvalue]
  calc
    _ ≤ ∑' n, ‖Ev (R ^ n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, (b * (m * w (bc S.toDomSeq x))) * r ^ n :=
      Summable.tsum_le_tsum hterms hnorm hbound
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv]

set_option maxHeartbeats 3800000 in
-- The scalar series converges in operator norm before evaluation at a site.
/-- The global scalar Green operator on a Dirichlet domain preserves
exponential decay from any fixed source block. Its coefficient is the
first-approximation coefficient times the sum of the geometric series. -/
theorem scalar_dirichlet_green_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))
    (x : Fine) :
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    ‖Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' ΩD) f x‖ ≤
      (48 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)) *
        c * (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))) / (1 - r) := by
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (hsum_inst S hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  exact scalar_dirichlet_green_profile_of_first_approx hM hR hme heM hD U
    hM3 hC10 hC1 hC20 hC2 hsum hframe hK hsmall hσ₀ hσ y₀ f hm hf 1 x
    (fun μ ν h₀ h₁ h₂ => scalar_first_approx_profile hM hR hme heM hD U hM3 hframe hc μ ν h₀ h₁ h₂ x)

/-- The physical scalar Green value is bounded by the fine Green value
after a Lie-algebra projection and multiplication by the squared fine
spacing. -/
theorem block_scalar_green_value_le (T : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (SequenceOperators.piF0 hG Set.univ f))
    (hGK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (f : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T)) :
    ‖SequenceOperators.Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f x‖ ≤
      SequenceAverages.a0 T ^ 2 * Real.sqrt N * ‖Gp' T.toDomSeq U (Wf T U) D f x‖ := by
  have ha₀ := (SequenceAverages.a0_pos T).le
  let g := Gp' T.toDomSeq U (Wf T U) D f
  let a : ℂ := (SequenceAverages.a0 T : ℝ)
  rw [Gp_eq T hG U D hcomm hGK]
  change ‖a ^ 2 • SequenceOperators.piF0 hG Set.univ g x‖ ≤ _
  have he : SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := by
    change (Set.univ : Set (Site (SequenceAverages.N0 T))).indicator (fun t => piProj hG (g t)) x = _
    exact Set.indicator_of_mem (Set.mem_univ x) _
  rw [he, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha₀]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG (g x)) (by positivity)

/-- The local physical scalar block kernel from the local gauge estimates
and commutation with the Lie-algebra projection. -/
theorem clipped_block_green_values (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (SequenceOperators.piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (y' : Site (SequenceAverages.N0 T)) (hy' : y' ∈ detB T.toDomSeq)
    (f : Site (SequenceAverages.N0 T) → Mat) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ t, ‖f t‖ ≤ m) (hsupp : ∀ t, bc T.toDomSeq t ≠ y' → f t = 0)
    (x : Site (SequenceAverages.N0 T)) :
    ‖SequenceOperators.Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f x‖ ≤
      (SequenceAverages.a0 T ^ 2 * Real.sqrt N) *
        ((scalarValueCoeff T N δ * (T.L : ℝ) ^ (2 * T.toDomSeq.sc x)) *
          (m * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq x) y')))) :=
  (block_scalar_green_value_le T hG U D hcomm hK f x).trans
    (mul_le_mul_of_nonneg_left (clipped_frame_block_values T D U F y' hy' f hm hf hsupp x)
      (by positivity))

set_option maxHeartbeats 2000000 in
-- The Lie-algebra projection is applied after the scalar walk series.
/-- The block scalar propagator is invertible on retained data sources
and inherits the exponential profile after projecting to the
complexified Lie algebra. -/
theorem block_scalar_green_profile {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))
    (x : Fine) :
    let D := S.ef ⁻¹' ΩD
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    IsUnit (ckern (SequenceOperators.piF0 hG D)
      (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
    ‖SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f x‖ ≤
      SequenceAverages.a0 S ^ 2 * Real.sqrt N *
        ((48 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)) *
        c * (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))) / (1 - r)) := by
  dsimp only
  let D := S.ef ⁻¹' ΩD
  have hRn := scalar_remainder_cubes_norm_lt_one hM hR hme heM hD U hM3 hC10 hC1 hC20
    hC2 hsum hframe hsmall
  have hGK := (scalar_series_cubes hM hR hme heM hD U hK hRn).1
  refine ⟨Gp_exists_dir S hG U D hcomm hGK, ?_⟩
  have hval := scalar_dirichlet_green_profile hM hR hme heM hD U hM3 hC10 hC1 hC20
    hC2 hsum hframe hK hsmall hσ₀ hσ y₀ f hm hf x
  exact (block_scalar_green_value_le S hG U D hcomm hGK f x).trans
    (mul_le_mul_of_nonneg_left hval (by positivity))

end WalkLocal
end CoreLean
