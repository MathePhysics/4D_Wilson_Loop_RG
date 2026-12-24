module

public import CoreLean.RetainedCriticalRegularKernel
public import CoreLean.RetainedCriticalRegular
public import CoreLean.MovedPlaquette
public import CoreLean.RetainedLinearisingPairNorms
public import CoreLean.SFShellDecay

@[expose] public section

/-! The local plaquette estimate of the critical field in the auxiliary
Landau representation. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages LatticePaths RetainedGauge WalkLocal
  RelativeAverage PairConcrete SupportCont SequenceIndex BlockFormDirichlet SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- The local field and its two first differences control the original
plaquette after both gauge transformations on the observation torus. -/
theorem critical_regular_local_plaquette_from_gauge {G : GaugeGroup N}
    (hG : G.LieInput) (S T : SeqDom) (hL : T.L = S.L) (hk : T.k = S.k)
    (U : Cfg[S]) (P : Set CoverSite) (w u : Fine[T] → Matˣ)
    (hw : ∀ x, w x ∈ G.carrier) (hu : ∀ x, u x ∈ G.carrier)
    (hInjective : Set.InjOn (reduceCover (SequenceAverages.N0 T)) P)
    (A : Forms[T])
    (hMove : (gaugedCoverExtension P (fun i z => U i (reduceCover (SequenceAverages.N0 S) z)) w).gauge
      (fun x => (u x)⁻¹) = AverageHolo.moveC oneC (aC T • A))
    (i ν : Fin 4) (z : CoverSite) (hz : CoverPlaqIn P i ν z)
    (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 1 / 512)
    (hA : let a := sp S.L S.k m
     let x := reduceCover (SequenceAverages.N0 T) z
     a * ‖A i x‖ ≤ ρ ∧ a * ‖A ν (x + unit _ i)‖ ≤ ρ ∧
      a * ‖A i (x + unit _ ν)‖ ≤ ρ ∧ a * ‖A ν x‖ ≤ ρ ∧
      a ^ 2 * ‖Dfw (aC T) oneC i (A ν) x‖ ≤ ρ ∧ a ^ 2 * ‖Dfw (aC T) oneC ν (A i) x‖ ≤ ρ) :
    hs ((plaq U i ν (reduceCover (SequenceAverages.N0 S) z) : Mat) - 1) ≤
      10 * ρ * (a0 S / sp S.L S.k m)^2 := by
  let a := sp S.L S.k m
  let x := reduceCover (SequenceAverages.N0 T) z
  let V := fun i z => U i (reduceCover (SequenceAverages.N0 S) z)
  let W := gaugedCoverExtension P V w
  let W₀ := coverFieldOnTorus (SequenceAverages.N0 T) P V
  let U₀ : Cfg[T] := oneC
  let U' := AverageHolo.moveC U₀ (aC T • A)
  let J : Mat := plaq U i ν (reduceCover (SequenceAverages.N0 S) z)
  have hLink : BondsAgree W (W₀.gauge w) i ν x := gaugedCoverExtension_bondsAgree P V w i ν z hz
  have hEq : plaq W i ν x = plaq (W₀.gauge w) i ν x := by
    rw [plaq_eq, plaq_eq, hLink.1, hLink.2.1, hLink.2.2.1, hLink.2.2.2]
  have hP₀ : plaq W₀ i ν x = plaq U i ν (reduceCover (SequenceAverages.N0 S) z) :=
    (critical_regular_auxiliary_readings hG S T hL hk U P hInjective).1 i ν z hz
  have hNorm : hs ((plaq W i ν x : Mat) - 1) = hs (J - 1) := by
    rw [hEq, plaq_gauge, hP₀]
    change hs (Ad (w x) J - 1) = hs (J - 1)
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hw x)]
  have hNorm' : hs ((plaq U' i ν x : Mat) - 1) = hs ((plaq W i ν x : Mat) - 1) := by
    have h := congrArg (fun C : Cfg[T] => plaq C i ν x) hMove
    change plaq (W.gauge fun y => (u y)⁻¹) i ν x = plaq U' i ν x at h
    rw [← h, plaq_gauge]
    rw [show (((u x)⁻¹ * plaq W i ν x * ((u x)⁻¹)⁻¹ : Matˣ) : Mat) =
      Ad (u x)⁻¹ (plaq W i ν x : Mat) from rfl, Ad_sub_one,
      GaugeGroup.hs_Ad (G.carrier.inv_mem (hu x))]
  have ha : a0 T = a0 S := congrArg₂ eta hL hk
  have hη : a0 T ≤ a := by
    rw [ha]
    exact (by simp [a0, sp] : a0 S = sp S.L S.k 0).le.trans (S.sp_mono (Nat.zero_le m))
  have hU₀ : LatticeKappa.IsGField G U₀ := fun _ _ => G.carrier.one_mem
  have hP : plaq U₀ i ν x = 1 := by simp [U₀, plaq_eq, oneC]
  have hPsmall : hs ((plaq U₀ i ν x : Mat) - 1) ≤ 0 * (a0 T / a)^2 := by
    rw [hP, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  obtain ⟨hA₁, hA₂, hA₃, hA₄, hD₁, hD₂⟩ := hA
  have hDiff := MovedPlaquette.moved_plaquette G (NeZero.pos N) U₀ hU₀ A i ν x
    (a0_pos T) hη le_rfl hρ hPsmall hA₁ hA₂ hA₃ hA₄ hD₁ hD₂
    (by rw [mul_zero]; norm_num) hρSmall
  have hBound := hDiff.1.trans hDiff.2
  change hs ((plaq U' i ν x : Mat) - (plaq U₀ i ν x : Mat)) ≤ 10 * ρ * (a0 T / a)^2 at hBound
  rw [hP, Units.val_one, hNorm', hNorm, ha] at hBound
  exact hBound

private theorem critical_regular_weighted_sample {ι : Type*} [Finite ι]
    (S : SeqDom) (w : Bp S → ℝ) (d : ℕ) (f : ι → Fine[S] → Mat)
    {a wMin C : ℝ} (ha : 0 ≤ a) (hwMin : 0 < wMin)
    (hNorm : landauValueNorm w (-(d : ℝ)) f ≤ C)
    (i : ι) (x : Fine[S]) (hScale : a ≤ vectorBlockSpacing S x)
    (hWeight : wMin ≤ landauSiteWeight w x) :
    a ^ d * ‖f i x‖ ≤ C / wMin := by
  have hSample := landauValue_sample_le w (-(d : ℝ)) f i x
  rw [neg_neg, Real.rpow_natCast] at hSample
  apply (le_div_iff₀ hwMin).mpr
  rw [mul_comm]
  calc
    wMin * (a ^ d * ‖f i x‖) ≤ landauSiteWeight w x * (vectorBlockSpacing S x ^ d * ‖f i x‖) :=
      mul_le_mul hWeight
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hScale _) (norm_nonneg _))
        (mul_nonneg (pow_nonneg ha _) (norm_nonneg _)) (hwMin.le.trans hWeight)
    _ = landauSiteWeight w x * vectorBlockSpacing S x ^ d * ‖f i x‖ := (mul_assoc _ _ _).symm
    _ ≤ C := hSample.trans hNorm

private theorem critical_regular_local_sum {X : Type*} [NormedAddCommGroup X]
    (v u : X) {s C E : ℝ} (hs : 0 ≤ s)
    (hC : s * ‖u‖ ≤ C) (hE : s * ‖v - u‖ ≤ E) : s * ‖v‖ ≤ C + E := by
  calc
    _ = s * ‖u + (v - u)‖ := by congr 2; abel
    _ ≤ s * (‖u‖ + ‖v - u‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
    _ = s * ‖u‖ + s * ‖v - u‖ := mul_add _ _ _
    _ ≤ C + E := add_le_add hC hE

/-- At any site of the observation stencil, the weighted linear
response and the unweighted nonlinear correction give the local
value and first-difference bounds with the same coefficient. -/
theorem critical_regular_weighted_local_bounds (S : SeqDom) (U : Cfg[S]) (A H₀b : Forms[S])
    (w : Bp S → ℝ) {a wMin C E : ℝ} (ha : 0 ≤ a) (hwMin : 0 < wMin)
    (hLinear : landauFieldNorm U w H₀b ≤ C)
    (hNonlinear : landauFieldNorm U (fun _ => 1) (A - H₀b) ≤ E)
    (x : Fine[S]) (hScale : a ≤ vectorBlockSpacing S x) (hWeight : wMin ≤ landauSiteWeight w x) :
    (∀ i, a * ‖A i x‖ ≤ C / wMin + E) ∧
    ∀ i ν, a ^ 2 * ‖Dfw (aC S) U i (A ν) x‖ ≤ C / wMin + E := by
  let Grad := fun (B : Forms[S]) (p : Fin 4 × Fin 4) => Dfw (aC S) U p.1 (B p.2)
  have hValB : landauValueNorm w (-1) H₀b ≤ C := (le_max_left _ _).trans hLinear
  have hGradB : landauValueNorm w (-2) (Grad H₀b) ≤ C := (le_max_right _ _).trans hLinear
  have hValA : landauValueNorm (fun _ => 1) (-1) (A - H₀b) ≤ E :=
    (le_max_left _ _).trans hNonlinear
  have hGradA : landauValueNorm (fun _ => 1) (-2) (Grad (A - H₀b)) ≤ E :=
    (le_max_right _ _).trans hNonlinear
  have hOne : 1 ≤ landauSiteWeight (fun _ => 1) x := le_rfl
  constructor
  · intro i
    have hC := critical_regular_weighted_sample (C := C) S w 1 H₀b ha hwMin
      (by rw [Nat.cast_one]; exact hValB) i x hScale hWeight
    have hE := critical_regular_weighted_sample (C := E) S (fun _ => 1) 1 (A - H₀b)
      ha zero_lt_one (by rw [Nat.cast_one]; exact hValA) i x hScale hOne
    simp only [pow_one, div_one, Pi.sub_apply] at hC hE
    exact critical_regular_local_sum (A i x) (H₀b i x) ha hC hE
  · intro i ν
    have hC := critical_regular_weighted_sample (C := C) S w 2 (Grad H₀b) ha hwMin
      (by rw [Nat.cast_ofNat]; exact hGradB) (i, ν) x hScale hWeight
    have hE := critical_regular_weighted_sample (C := E) S (fun _ => 1) 2 (Grad (A - H₀b))
      ha zero_lt_one (by rw [Nat.cast_ofNat]; exact hGradA) (i, ν) x hScale hOne
    change a ^ 2 * ‖Dfw (aC S) U i (fun z => A ν z - H₀b ν z) x‖ ≤ E / 1 at hE
    rw [Dfw_sub', div_one] at hE
    exact critical_regular_local_sum _ _ (sq_nonneg a) hC hE

/-- Exponential weight centred at the observation point. -/
def criticalRegularObservationWeight (S : SeqDom) (z : Fine[S]) (θ : ℝ) : Bp S → ℝ :=
  fun x => Real.exp (-θ * S.dF x.val z)

theorem critical_regular_observation_weight_rate (S : SeqDom) (z : Fine[S]) {θ : ℝ}
    (hθ : 0 ≤ θ) : landauWeightOfRate θ (criticalRegularObservationWeight S z θ) := by
  refine ⟨fun _ => Real.exp_pos _, fun x y => ?_⟩
  unfold criticalRegularObservationWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := S.dF_triangle y.val x.val z
  rw [S.dF_comm y.val x.val] at h
  have ht := mul_le_mul_of_nonneg_left h hθ
  change -θ * S.dF x.val z ≤ θ * S.dF x.val y.val + -θ * S.dF y.val z
  nlinarith only [ht]

/-- The fine stencil sees a bounded distance to the observation centre.
The lifted segment lies in the preceding domain. -/
theorem critical_regular_observation_stencil_distance (S : SeqDom) {t : ℕ} (ht : 1 ≤ t)
    (x z : Fine[S]) (x₀ v : Fin 4 → ℝ)
    (hx : projT (ellT S.L S.mT) x₀ = S.ef x)
    (hz : projT (ellT S.L S.mT) (x₀ + v) = S.ef z)
    (hSize : ∀ i, |v i| ≤ 2 * sp S.L S.k t)
    (hSeg : ∀ s ∈ Set.Icc (0 : ℝ) 1, projT (ellT S.L S.mT) (x₀ + s • v) ∈ S.Ω (t - 1)) :
    S.dF (bc S.toDomSeq x) z ≤ 12 * S.L := by
  have ha : 0 < sp S.L S.k (t - 1) := Lattices.sp_pos S.Lpos _
  have hSeg' (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      projT (ellT S.L S.mT) (x₀ + s • v) ∈ (S.toContSeq).D.Ω (t - 1) := by
    rw [D_Ω]
    exact hSeg s hs
  have h := wdist_seg_le (S.toContSeq).D x₀ v (t - 1) hSeg'
  rw [hx, hz, D_a] at h
  have hSum : ∑ i, |v i| ≤ 8 * sp S.L S.k t := by
    calc
      _ ≤ ∑ _ : Fin 4, 2 * sp S.L S.k t := Finset.sum_le_sum fun i _ => hSize i
      _ = _ := by simp; ring
  have hSp : sp S.L S.k t = (S.L : ℝ) * sp S.L S.k (t - 1) := by
    calc
      _ = sp S.L S.k (t - 1 + 1) := congrArg (sp S.L S.k) (Nat.sub_add_cancel ht).symm
      _ = _ := SeqDom.sp_succ S.L S.k (t - 1)
  have hRatio : (sp S.L S.k (t - 1))⁻¹ * (8 * sp S.L S.k t) = 8 * (S.L : ℝ) := by
    rw [hSp]
    field_simp [ha.ne']
  have hDist : S.dF x z ≤ 8 * (S.L : ℝ) := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr ha.le)).trans_eq hRatio
  have hCentre : S.dF (bc S.toDomSeq x) x ≤ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (S.wdist_block_le (bc_mem_detB S x) (mem_blk_bc S x))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact (S.dF_triangle _ x z).trans (by linarith only [hDist, hCentre, hL])

/-- The small inner data and the damped outer data give the two norms
of the actual constraint field used by the weighted lift estimate. -/
theorem critical_regular_constraint_weight_bounds (S : SeqDom)
    (Ω : Set (Tor (ellT S.L S.mT))) (z : Fine[S]) (θ r K κ β : ℝ)
    (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (b : retainedLayerBonds S Ω → Mat) (inside : retainedLayerBonds S Ω → Prop)
    (hAll : ∀ c, c.val.ac * ‖b c‖ ≤ K * β)
    (hSmall : ∀ c, inside c → c.val.ac * ‖b c‖ ≤ K * κ)
    (hFar : ∀ c, ¬ inside c → r - 2 ≤ S.dF (layerInitialCenter c.val).val z) :
    retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ K * β ∧
    retainedLinearisingLayerNorm Ω (criticalRegularObservationWeight S z θ) b ≤
      K * max κ (Real.exp (-θ * (r - 2)) * β) := by
  constructor
  · apply (retainedLinearisingLayerNorm_le Ω _ b (mul_nonneg hK hβ)).2
    intro c
    simpa only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul] using hAll c
  have hBound : 0 ≤ K * max κ (Real.exp (-θ * (r - 2)) * β) :=
    mul_nonneg hK (hκ.trans (le_max_left _ _))
  apply (retainedLinearisingLayerNorm_le Ω _ b hBound).2
  intro c
  let d := S.dF (layerInitialCenter c.val).val z
  change Real.exp (-θ * d) * c.val.ac ^ (-(-1 : ℝ)) * ‖b c‖ ≤ _
  rw [neg_neg, Real.rpow_one, mul_assoc]
  by_cases hIn : inside c
  · have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hw : Real.exp (-θ * d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hθ hd])
    have h := mul_le_mul hw (hSmall c hIn) (mul_nonneg c.val.ac_pos.le (norm_nonneg _)) (by norm_num)
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)
  · have hw : Real.exp (-θ * d) ≤ Real.exp (-θ * (r - 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hFar c hIn) (neg_nonpos.mpr hθ))
    have h := mul_le_mul hw (hAll c) (mul_nonneg c.val.ac_pos.le (norm_nonneg _)) (by positivity)
    have he : Real.exp (-θ * (r - 2)) * (K * β) = K * (Real.exp (-θ * (r - 2)) * β) := by ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)

/-- For zero current budget, the actual fixed point and linearising
correction contribute only a quadratic error to the lifted data. -/
theorem critical_regular_quadratic_reconstruction {G : GaugeGroup N} (hG : G.LieInput)
    {S : SeqDom} (U : Cfg[S]) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hEst : RetainedCriticalSolutionEstimates d 0)
    (b : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) → Mat)
    {X : ℝ} (hX : 0 ≤ X) (hC₆ : 0 ≤ C₆) (hXa₄ : X ≤ a₄) (hCX : C₆ * X ≤ 1) :
    let B := retainedCriticalLiftZero hG U b
    let C₅ := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄)
    B ∈ lieForms hG → landauFieldNorm U (fun _ => 1) B ≤ X → 0 ≤ C₅ →
    landauFieldNorm U (fun _ => 1) (retainedCriticalSolution d b - B) ≤ (C₆ + 4 * C₅) * X ^ 2 := by
  intro B C₅ hLie hB hC₅
  let Ω : Set (Tor (ellT S.L S.mT)) := Set.univ
  let n := landauFieldNorm U (fun _ => 1)
  let v : Forms[S] → ℝ := landauValueNorm (fun _ => 1) (-1)
  let E := d.F₀ (retainedLieProjection hG B)
  let Y := E + B
  let H := retainedLinearisingHpi hG Ω U (current (aC S) hG U)
  have hProj : (retainedLieProjection hG B).val = B := by
    let P : lieForms hG := ⟨B, hLie⟩
    exact congrArg Subtype.val (retainedLieProjection_self hG P)
  have hBall : n (retainedLieProjection hG B).val ≤ a₄ := by
    rw [hProj]
    exact hB.trans hXa₄
  have hE : n E ≤ C₆ * X ^ 2 := by
    have h := (hEst.fixed (retainedLieProjection hG B) hBall).1
    change n E ≤ C₆ * (0 + n (retainedLieProjection hG B).val ^ 2) at h
    rw [hProj, zero_add] at h
    have hN := landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) B
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN hB _) hC₆)
  have hE' : n E ≤ X := hE.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCX hX])
  have hY : n Y ≤ 2 * X :=
    ((landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) E B).trans
      (add_le_add hE' hB)).trans_eq (by ring)
  have hvY : v Y ≤ 2 * X := (le_max_left _ _).trans hY
  have hRad : v Y ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B :=
    (hvY.trans (mul_le_mul_of_nonneg_left hXa₄ (by norm_num))).trans d.argument_small.le
  have hV₀ : 0 ≤ v Y := by
    have hp := landauValue_sample_le (fun _ => 1) (-1) Y (0 : Fin 4) 0
    exact (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
      (norm_nonneg _)).trans hp
  have hT := (d.linearising.transform_bound Y hRad).1
  change n ((Y - H (d.D Y)) - Y) ≤ C₅ * v Y ^ 2 at hT
  have hCorrection : n ((Y - H (d.D Y)) - Y) ≤ 4 * C₅ * X ^ 2 := by
    exact (hT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV₀ hvY _) hC₅)).trans_eq (by ring)
  have hEq : retainedCriticalSolution d b - B = ((Y - H (d.D Y)) - Y) + E := by
    change (Y - H (d.D Y)) - B = _
    dsimp only [Y]
    abel
  rw [hEq]
  exact ((landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) _ _).trans
    (add_le_add hCorrection hE)).trans_eq (by ring)

/-- The actual weighted lift and the quadratic reconstruction error
control each value and first difference on the observation stencil. -/
theorem critical_regular_observation_response {G : GaugeGroup N} (hG : G.LieInput)
    {S : SeqDom} (U : Cfg[S]) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hEst : RetainedCriticalSolutionEstimates d 0)
    (b : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) → Mat)
    (z : Fine[S]) (r θ θb Bb K κ β : ℝ)
    (hθ : 0 ≤ θ) (hθb : θ ≤ θb / 2) (hBb : 0 ≤ Bb) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (hC₆ : 0 ≤ C₆)
    (hLift : RetainedPairMinimiserBound Set.univ U (dirichletH0 hG Set.univ U) θb Bb)
    (inside : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) → Prop)
    (hAll : ∀ c, c.val.ac * ‖b c‖ ≤ K * β)
    (hSmall : ∀ c, inside c → c.val.ac * ‖b c‖ ≤ K * κ)
    (hFar : ∀ c, ¬ inside c → r - 2 ≤ S.dF (layerInitialCenter c.val).val z) :
    let X := Bb * (K * β)
    let C₅ := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄)
    let wMin := Real.exp (-θ * (12 * S.L))
    let ρ := Bb * (K * max κ (Real.exp (-θ * (r - 2)) * β)) / wMin + (C₆ + 4 * C₅) * X ^ 2
    retainedCriticalLiftZero hG U b ∈ lieForms hG → X ≤ a₄ → C₆ * X ≤ 1 → 0 ≤ C₅ →
    ∀ (a : ℝ), 0 ≤ a → ∀ x : Fine[S], a ≤ vectorBlockSpacing S x →
      S.dF (bc S.toDomSeq x) z ≤ 12 * S.L →
      (∀ i, a * ‖retainedCriticalSolution d b i x‖ ≤ ρ) ∧
      ∀ i ν, a ^ 2 * ‖Dfw (aC S) U i ((retainedCriticalSolution d b) ν) x‖ ≤ ρ := by
  intro X C₅ wMin ρ hLie hXa₄ hCX hC₅ a ha x hScale hNear
  let Ω : Set (Tor (ellT S.L S.mT)) := Set.univ
  let w := criticalRegularObservationWeight S z θ
  let A := retainedCriticalSolution d b
  let B := retainedCriticalLiftZero hG U b
  have hX : 0 ≤ X := mul_nonneg hBb (mul_nonneg hK hβ)
  obtain ⟨hLayer₁, hLayerW⟩ :=
    critical_regular_constraint_weight_bounds S Ω z θ r K κ β hθ hK hκ hβ b inside hAll hSmall hFar
  have hOne : landauWeightOfRate 0 (fun _ : Bp S => 1) := by
    constructor
    · intro p
      exact one_pos
    · simp only [zero_mul, Real.exp_zero, one_mul, le_refl, implies_true]
  have hBounds₁ := (retainedLinearisingLayerNorm_le Ω _ b (mul_nonneg hK hβ)).1 hLayer₁
  have hθ₀ : 0 ≤ θb / 2 := hθ.trans hθb
  have hB₁ : landauFieldNorm U (fun _ => 1) B ≤ X := by
    have h := hLift (fun _ => 1) 0 le_rfl hθ₀ hOne b (K * β) (mul_nonneg hK hβ) hBounds₁
    change landauFieldNorm U (fun _ => 1) (dirichletH0 hG Ω U (retainedLayerExtendL Ω b)) ≤ X
    rw [retainedLayerExtendL_eq]
    exact h
  let M := K * max κ (Real.exp (-θ * (r - 2)) * β)
  have hM : 0 ≤ M := mul_nonneg hK (hκ.trans (le_max_left _ _))
  have hBoundsW := (retainedLinearisingLayerNorm_le Ω _ b hM).1 hLayerW
  have hBW : landauFieldNorm U w B ≤ Bb * M := by
    have h := hLift w θ hθ hθb (critical_regular_observation_weight_rate S z hθ) b M hM hBoundsW
    change landauFieldNorm U w (dirichletH0 hG Ω U (retainedLayerExtendL Ω b)) ≤ Bb * M
    rw [retainedLayerExtendL_eq]
    exact h
  have hE : landauFieldNorm U (fun _ => 1) (A - B) ≤ (C₆ + 4 * C₅) * X ^ 2 :=
    critical_regular_quadratic_reconstruction hG U d hEst b hX hC₆ hXa₄ hCX hLie hB₁ hC₅
  have hW : wMin ≤ landauSiteWeight w x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hNear (neg_nonpos.mpr hθ))
  exact critical_regular_weighted_local_bounds S U A B w ha (Real.exp_pos _) hBW hE x hScale hW

end

end CoreLean.RetainedVariational
