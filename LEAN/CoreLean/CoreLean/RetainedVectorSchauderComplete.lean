import CoreLean.RetainedVectorSchauderEquation
import CoreLean.RetainedVectorSchauderRemainder

/-! The vector Schauder corollary assembled on the physical operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SFBounds SmallFieldBlocks SequenceAverages SequenceOperators
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => a0 S
local notation "spacing[" y "]" => (a * aB S y)
set_option quotPrecheck false in
local notation "K[" y "]" => (S.L ^ S.toDomSeq.sc (y : Bp S).1)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The uniform coefficient of the projection part of the remainder. -/
def retainedVectorSchauderProjectionCoefficient (L : ℕ) (r B₀ B'₀ : ℝ) : ℝ :=
  (4 * B₀ * (2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (r / 2))) *
      (1 / 2 * (r / 2))⁻¹ ^ 4)) *
    ((L : ℝ) * Real.exp (r / 4 * (4 * L * (4 + 2 * L)))) * B'₀

/-- The coefficient of the two curvature terms, the projection, and the
averaging constraint in the Lie-algebra component equation. -/
def retainedVectorSchauderRemainderCoefficient (L N : ℕ) (r qQ B₀ B'₀ : ℝ) : ℝ :=
  Real.sqrt N * ((60 + 252 * ((N : ℝ) * Real.sqrt N)) *
    (3 * retainedVectorSchauderGaugeCutoff N) + retainedVectorSchauderProjectionCoefficient L r B₀ B'₀ +
      qQ * (L : ℝ) ^ 2)

/-- A uniform coefficient in the vector Schauder corollary. -/
def retainedVectorSchauderConstant (L N : ℕ) (r β qQ B₀ B'₀ : ℝ) : ℝ :=
  (InteriorSchauder.CI β * (1 + retainedVectorSchauderRemainderCoefficient L N r qQ B₀ B'₀ + 3 * L) + 1) *
    (2 * retainedSchauderInputConstant L r B₀ B'₀)

private theorem retained_vector_schauder_remainder_coefficient_nonneg
    (L : ℕ) {r qQ B₀ B'₀ : ℝ} (hqQ : 0 ≤ qQ) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀) :
    0 ≤ retainedVectorSchauderRemainderCoefficient L N r qQ B₀ B'₀ := by
  unfold retainedVectorSchauderRemainderCoefficient retainedVectorSchauderProjectionCoefficient
    retainedVectorSchauderGaugeCutoff
  positivity

private theorem retained_vector_schauder_component_holder_le
    (V : Config N (SequenceAverages.N0 S)) (p : Bp S) (β : ℝ) (J : Forms) (i : Fin 4) :
    holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => J i) ≤
      holderNorm S.L (S.toDomSeq.sc p.1) V β J :=
  (holderNorm_le_iff holderNorm_nonneg).2 fun _ _ _ _ hx hd hp => le_holderNorm i hx hd hp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
-- Assemble the four residual terms in the one component equation used by the interior estimate.
/-- The physical vector estimate from the propagator and transport bounds at the pair. -/
theorem retained_vector_schauder_of_physical_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {U V : Config N (SequenceAverages.N0 S)} {r β qQ B₀ Bβ B'₀ B'β : ℝ}
    (hP : PhysicalPropagatorBounds hG Set.univ U V r β β B₀ Bβ B'₀ B'β)
    (hInv : RetainedPropagatorInvertible hG Set.univ V)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hGroup : ∀ w ∈ G.carrier, w ∈ G.complexified)
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1) (hqQ : 0 ≤ qQ)
    (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀) (hRM : 4 * (S.L : ℝ) ^ 2 ≤ RMS)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RMS) (hTorus : 16 ≤ ellT S.L S.mT)
    (hRef : ∀ (p : Bp S) (J : Forms), (∀ i z, z ∉ block[p] → J i z = 0) →
      holderNorm S.L (S.toDomSeq.sc p.1) U β J ≤
        holderNorm S.L (S.toDomSeq.sc p.1) V β J + ‖J‖) :
    RetainedVectorSchauderClaims hG V r β qQ (retainedVectorSchauderConstant S.L N r β qQ B₀ B'₀) := by
  classical
  intro y p hGauge hConstraint ζ Z₀ Zβ hZ₀ hZβ hζ J hJ hSupp κ ν G' v
  obtain ⟨u, A, hu, _, hChart, hdA⟩ := hGauge
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let V' := V.gauge u
  let f' := AdF1 u J
  let v' := AdF1 u v
  let ρ' := AdF1 u (retainedVectorSchauderRemainder hG V D v)
  let W := retainedSchauderInputConstant S.L r B₀ B'₀
  let θ := Real.exp (-(r / 4 * dB S y p))
  let H := holderNorm S.L (S.toDomSeq.sc p.1) V β J
  let Λ := H + ‖J‖
  let ΛU := holderNorm S.L (S.toDomSeq.sc p.1) U β J + ‖J‖
  let T := 2 * W * θ * Λ
  let q := retainedVectorSchauderRemainderCoefficient S.L N r qQ B₀ B'₀
  let C := InteriorSchauder.CI β * (1 + q + 3 * S.L)
  let Aₚ := retainedVectorSchauderProjectionCoefficient S.L r B₀ B'₀
  let Aₖ := 60 * (3 * retainedVectorSchauderGaugeCutoff N)
  let Aₕ := 252 * ((N : ℝ) * Real.sqrt N) * (3 * retainedVectorSchauderGaugeCutoff N)
  let Aᵩ := qQ * (S.L : ℝ)^2
  have ha : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hWexp : Real.exp (r * (4 * (S.L : ℝ) * (4 + 2 * S.L))) ≤ W :=
    le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left _ _)
  have hW : 1 ≤ W := (Real.one_le_exp (by positivity)).trans hWexp
  have hθ : 0 ≤ θ := (Real.exp_pos _).le
  have hH : 0 ≤ H := holderNorm_nonneg
  have hΛ : 0 ≤ Λ := add_nonneg hH (norm_nonneg _)
  have hΛU : 0 ≤ ΛU := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hq : 0 ≤ q := retained_vector_schauder_remainder_coefficient_nonneg S.L hqQ hB₀ hB'₀
  have hC : 0 ≤ C := mul_nonneg (InteriorSchauder.CI_nonneg hβ hβ₁) (by positivity)
  have hUnit (x : Fine) := G.unitary _ (hu x)
  have hα : retainedVectorSchauderGaugeCutoff N ≤ 1 / 32 := min_le_left _ _
  have hA (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y 4)
      (hx' : x + unit _ i ∈ schauderCube y 4) :
      spacing[y] * ‖A i x‖ ≤ retainedVectorSchauderGaugeCutoff N ∧
        V' i x = expU (Complex.I • ((a : ℂ) • A i x)) :=
    (hChart i x hx hx').2
  have hA₁ (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y 4)
      (hx' : x + unit _ i ∈ schauderCube y 4) :
      spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧ V' i x = expU (Complex.I • ((a : ℂ) • A i x)) :=
    ⟨(hA i x hx hx').1.trans hα, (hA i x hx hx').2⟩
  have hΛcompare : ΛU ≤ 2 * Λ := by
    have hm := hRef p J hSupp
    change _ ≤ H + ‖J‖ at hm
    dsimp only [Λ, ΛU]
    linarith only [hm, hH]
  have hCube := retained_vector_schauder_cube_inputs hG hP.vector hr.le hB₀ hB'₀
    hRM y p J hSupp κ
  have hRate : Real.exp (-(r * dB S y p)) ≤ θ := by
    apply Real.exp_le_exp.2
    nlinarith only [mul_nonneg hr.le (dB_nonneg S y p)]
  have hCompare : W * Real.exp (-(r * dB S y p)) * ΛU ≤ T := by
    calc
      _ ≤ (W * θ) * (2 * Λ) := mul_le_mul
        (mul_le_mul_of_nonneg_left hRate (by linarith only [hW])) hΛcompare hΛU
        (mul_nonneg (by linarith only [hW]) hθ)
      _ = _ := by dsimp only [T]; ring
  have hVVal (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
      ‖v i x‖ ≤ T * spacing[y] :=
    (hCube x hx i).1.trans (mul_le_mul_of_nonneg_right hCompare ha.le)
  have hv'Val (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
      ‖v' i x‖ ≤ T * spacing[y] := by
    change ‖Ad (u x) (v i x)‖ ≤ _
    rw [SupportCont.opNorm_Ad_unitary (hUnit x)]
    exact hVVal i x hx
  have hVGrad (i j : Fin 4) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
      ‖Dfw (a : ℂ) V' j (v' i) x‖ ≤ T := by
    change ‖Dfw (a : ℂ) (V.gauge u) j (AdF0 u (v i)) x‖ ≤ _
    rw [Dfw_gauge, AdF0, SupportCont.opNorm_Ad_unitary (hUnit x)]
    have hh := (hCube x hx i).2 true j
    rw [vectorSignedDiff_apply] at hh
    exact hh.trans hCompare
  have hInn (x : Fine) (hx : x ∈ schauderCube y 4) : x ∈ schauderCube y (4 + S.L) :=
    hx.trans (Nat.mul_le_mul_right _ (by omega))
  have hEq (i : Fin 4) (x : Fine) (_hx : x ∈ schauderEquationCube y) :
      Lap (a : ℂ) V' (v' i) x = Dbw (a : ℂ) V' κ (f' i) x + ρ' i x :=
    retained_vector_schauder_gauged_equation hG V hInv hV J hJ u κ i x
  have hFixed : piF1 hG D v = v := CompressedInverse.P_cinv (piF1_idem hG D) _
  have hGlobalGrad (q' : Bp S) (i : Fin 4) (z : Fine) (hz : z ∈ block[q']) :
      ‖Dbw (a : ℂ) V i (v i) z‖ ≤ (B'₀ * ΛU) * Real.exp (-(r * dB S q' p)) := by
    have h := (retained_vector_schauder_source_rows hG hP.vector q' p z hz J hSupp κ i).2 false i
    rw [vectorSignedDiff_apply] at h
    exact h.trans_eq (by dsimp only [ΛU]; ring)
  have hProj (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
      ‖vectorDirichletDP hG S V D v i x‖ ≤ Aₚ * T / spacing[y] := by
    have h := retained_vector_schauder_projection_cube hG hP.projection hr hB₀
      (mul_nonneg hB'₀ hΛU) hSum hRM hV y p v hFixed hGlobalGrad i x hx
    have hθΛ : θ * ΛU ≤ T := by
      calc
        _ ≤ θ * (2 * Λ) := mul_le_mul_of_nonneg_left hΛcompare hθ
        _ ≤ W * (θ * (2 * Λ)) := le_mul_of_one_le_left (by positivity) hW
        _ = _ := by dsimp only [T]; ring
    have hp : 0 ≤ Aₚ := by
      dsimp only [Aₚ, retainedVectorSchauderProjectionCoefficient]
      positivity
    refine h.trans ?_
    calc
      _ = (Aₚ / spacing[y]) * (θ * ΛU) := by
        dsimp only [Aₚ, retainedVectorSchauderProjectionCoefficient, θ, Summation.ContSeq.c1]
        rw [show S.toContSeq.L = S.L from rfl]
        ring
      _ ≤ (Aₚ / spacing[y]) * T := mul_le_mul_of_nonneg_left hθΛ (div_nonneg hp ha.le)
      _ = _ := by ring
  have hρ (i : Fin 4) (x : Fine) (hx : x ∈ schauderEquationCube y) :
      ‖ρ' i x‖ ≤ q * T / spacing[y] := by
    have hx' : 2 * Blocks.dinf x y.1 ≤ 5 * K[y] := hx
    have hx₀ : x ∈ schauderCube y 4 := by change Blocks.dinf x y.1 ≤ 4 * K[y]; omega
    have h := retained_vector_schauder_remainder_norm_le hG V D v i x
    have hg := retained_vector_schauder_curvature hG V' A v' y hA hdA hv'Val i x hx'
    have hK : ‖Kop (a : ℂ) V v i x‖ ≤ Aₖ * T / spacing[y] := by
      rw [schauder_Kop_gauge (S := S) V u v] at hg
      change ‖Ad (u x) (Kop (a : ℂ) V v i x)‖ ≤ _ ∧ _ at hg
      rw [SupportCont.opNorm_Ad_unitary (hUnit x)] at hg
      exact hg.1
    have hHess : ‖hessOp' (a : ℂ) hG V v i x‖ ≤ Aₕ * T / spacing[y] := by
      have hEq := SFCov.hessOp'_gauge (a : ℂ) hG (aC_ne S) v V u (fun z => hGroup _ (hu z))
      have hh := hg.2
      change ‖hessOp' (a : ℂ) hG (V.gauge u) (AdF1 u v) i x‖ ≤ _ at hh
      rw [hEq, AdF1, SupportCont.opNorm_Ad_unitary (hUnit x)] at hh
      exact hh
    have hQ := retained_vector_schauder_constraint_bound V y hqQ hT hRM hConstraint v hVVal i x hx'
    change ‖Ad (u x) (retainedVectorSchauderRemainder hG V D v i x)‖ ≤ _
    rw [SupportCont.opNorm_Ad_unitary (hUnit x)]
    refine h.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hK hHess) (hProj i x (hInn x hx₀))) hQ)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    change Real.sqrt N *
        (Aₖ * T / spacing[y] + Aₕ * T / spacing[y] + Aₚ * T / spacing[y] + Aᵩ * T / spacing[y]) =
      q * T / spacing[y]
    dsimp only [q, Aₖ, Aₕ, Aᵩ, retainedVectorSchauderRemainderCoefficient]
    ring
  have hFNorm (i : Fin 4) : ‖f' i‖ ≤ ‖J‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg J)).2 fun x => ?_
    change ‖Ad (u x) (J i x)‖ ≤ _
    rw [SupportCont.opNorm_Ad_unitary (hUnit x)]
    exact (norm_le_pi_norm (J i) x).trans (norm_le_pi_norm J i)
  have hFHolder (i : Fin 4) : holderNorm S.L (S.toDomSeq.sc p.1) V' β
      (fun (_ : Unit) => f' i) ≤ H := by
    have h := holderNorm_gauge_unitary S.L (S.toDomSeq.sc p.1) V u hUnit β
      (fun (_ : Unit) => J i)
    exact h.le.trans (retained_vector_schauder_component_holder_le V p β J i)
  have hNear (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y 4) (hf' : f' i x ≠ 0) :
      aB S y ≤ S.L * aB S p ∧ Λ ≤ T := by
    have hxP : x ∈ block[p] := by
      by_contra hn
      apply hf'
      change Ad (u x) (J i x) = 0
      rw [hSupp i x hn]
      simp [Ad]
    obtain ⟨hScale, hDist⟩ := retained_schauder_source_near hRM y p x hx hxP
    have hDecay : 1 ≤ W * θ := by
      calc
        _ ≤ Real.exp (r * (4 * (S.L : ℝ) * (4 + 2 * S.L))) * θ := by
          dsimp only [θ]
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have hD := mul_le_mul_of_nonneg_left hDist hr.le
          nlinarith only [hD, mul_nonneg hr.le (dB_nonneg S y p)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hWexp hθ
    have h := mul_le_mul_of_nonneg_right hDecay hΛ
    exact ⟨hScale, by dsimp only [T]; linarith only [h, hΛ]⟩
  have hf (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y 4) : ‖f' i x‖ ≤ 3 * S.L * T := by
    by_cases he : f' i x = 0
    · rw [he, norm_zero]
      positivity
    have h := (norm_le_pi_norm (f' i) x).trans ((hFNorm i).trans
      ((le_add_of_nonneg_left hH).trans (hNear i x hx he).2))
    exact h.trans (le_mul_of_one_le_left hT (by linarith only [hL]))
  have hmod (i : Fin 4) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
      (hx : x ∈ schauderCube y 4) (hx' : x' ∈ schauderCube y 4)
      (hd : Blocks.d1 x x' ≤ K[y]) (hγ : IsShortest x x' γ) :
      ‖Ad (V'.hol γ) (f' i x') - f' i x‖ ≤ 3 * S.L * T * ((Blocks.d1 x x' : ℝ) / aB S y)^β := by
    by_cases hz : f' i x = 0 ∧ f' i x' = 0
    · rw [hz.1, hz.2]
      simp only [Ad, Matrix.mul_zero, Matrix.zero_mul, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hT)
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
    obtain ⟨hScale, hT'⟩ : aB S y ≤ S.L * aB S p ∧ Λ ≤ T := by
      by_cases he : f' i x = 0
      · exact hNear i x' hx' (fun hh => hz ⟨he, hh⟩)
      · exact hNear i x hx he
    have h := retained_schauder_source_modulus V' A y p hTorus hβ hβ₁.le hA₁ hScale
      (f' i) x x' γ hx hx' hd hγ
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((add_le_add (hFHolder i) (hFNorm i)).trans hT') (by positivity))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _))
  have hSmallCube (x : Fine) (hx : Blocks.dinf x y.1 ≤ 2 * K[y] - 1) :
      x ∈ schauderCube y (4 + S.L) := by
    change Blocks.dinf x y.1 ≤ (4 + S.L) * K[y]
    rw [add_mul]
    omega
  let g (i : Fin 4) := hmulL ζ (Dfw (a : ℂ) V' ν (v' i))
  have hB : 0 ≤ Z₀ * (C * T) + Zβ * T := add_nonneg
    (mul_nonneg hZ₀ (mul_nonneg hC hT)) (mul_nonneg hZβ hT)
  have hCut (i : Fin 4) : holderNorm S.L (S.toDomSeq.sc y.1) V' β (fun (_ : Unit) => g i) ≤
      Z₀ * (C * T) + Zβ * T := by
    refine retained_schauder_cutoff V' y hZ₀ hZβ (mul_nonneg hC hT) hT ζ hζ
      (Dfw (a : ℂ) V' ν (v' i)) (fun x hx => hVGrad i ν x (hSmallCube x hx)) ?_
    intro x x' γ hx hx' hd hp
    have hh := retained_schauder_interior_on_torus_of_inner_equation V' A y hTorus hβ hβ₁ hT hq
      (mul_nonneg (by positivity) hT) hA₁
      (fun j k w hw hwj hwk hwjk => (hdA j k w hw hwj hwk hwjk).trans hα)
      (v' i) (f' i) (ρ' i) κ (hEq i) (fun w hw => hv'Val i w (hInn w hw))
      (fun j w hw _ => hVGrad i j w (hInn w hw)) (hρ i) (hf i) (hmod i) x x' γ hx hx' hd hp ν
    exact hh.trans_eq (by dsimp only [C]; ring)
  have hFamily : holderNorm S.L (S.toDomSeq.sc y.1) V' β g ≤ Z₀ * (C * T) + Zβ * T := by
    refine (holderNorm_le_iff hB).2 fun i x x' γ hne hd hp => ?_
    exact (le_holderNorm (f := fun (_ : Unit) => g i) (U := V') (β := β) () hne hd hp).trans (hCut i)
  have hGaugeOut :
      g = fun i x => Ad (u x) (hmulL ζ (vectorSignedDiff true (a : ℂ) V ν v i) x) := by
    funext i x
    change (ζ x : ℂ) • Dfw (a : ℂ) (V.gauge u) ν (AdF0 u (v i)) x =
      Ad (u x) ((ζ x : ℂ) • vectorSignedDiff true (a : ℂ) V ν v i x)
    rw [Dfw_gauge, AdF0, vectorSignedDiff_apply, Ad_smul]
    rfl
  rw [hGaugeOut, holderNorm_gauge_unitary _ _ V u hUnit β] at hFamily
  refine hFamily.trans ?_
  calc
    _ = (Z₀ * C + Zβ) * T := by ring
    _ ≤ ((C + 1) * (Zβ + Z₀)) * T := mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg hC hZβ, hZ₀]) hT
    _ = _ := by dsimp only [retainedVectorSchauderConstant, C, T, θ, Λ, H, q, W]; ring

set_option maxHeartbeats 3500000 in
-- Obtain the same propagator profile and transport thresholds for both alternatives.
/-- The manuscript vector Schauder corollary on the torus. -/
theorem retained_vector_schauder_theorem (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hL : 3 ≤ L) {c₄ : ℝ} (hc₄ : 0 < c₄) :
    RetainedVectorSchauderTheorem hG L c₄ := by
  obtain ⟨m_sf, mW, R₁, hm_sf, hmW, hmSize, hR₁, aCut, r, B₀, ha, haL, hac, hr, hB₀,
    Bβ, Bmix, hProp⟩ := retained_propagator_theorem G hGc hG hconn L hL hc₄
  obtain ⟨aW, haW, hAvg⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  refine ⟨m_sf, mW, R₁, hm_sf, hmW, hmSize, hR₁, min aCut aW, r,
    lt_min ha haW, (min_le_left _ _).trans haL, (min_le_left _ _).trans hac, hr, ?_⟩
  intro β qQ hβ hβ₁ hqQ
  obtain ⟨_, hB'₀, _, hP⟩ := hProp β β hβ.le hβ₁ hβ hβ₁.le
  have hWpos : 0 < retainedSchauderInputConstant L r B₀ (Bmix β 0) := by
    unfold retainedSchauderInputConstant
    exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_left _ _))
  have hq : 0 ≤ qQ := by linarith
  refine ⟨retainedVectorSchauderConstant L N r β qQ B₀ (Bmix β 0), ?_, ?_⟩
  · unfold retainedVectorSchauderConstant
    have hQ : 0 ≤ retainedVectorSchauderRemainderCoefficient L N r qQ B₀ (Bmix β 0) :=
      retained_vector_schauder_remainder_coefficient_nonneg L hq hB₀ hB'₀
    have hC := mul_nonneg (InteriorSchauder.CI_nonneg hβ hβ₁)
      (show 0 ≤ 1 + retainedVectorSchauderRemainderCoefficient L N r qQ B₀ (Bmix β 0) + 3 * L by positivity)
    exact mul_pos (by linarith only [hC]) (mul_pos (by norm_num) hWpos)
  intro S hSL hR hRMsum hTorus U α₀ hα₀ hU hReg A hA α₁ hα₁ hCov hSmall hAlt
  let ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
  have hWide : WideDom S (S.ef ⁻¹' ΩD) := fun _ _ _ _ => Set.mem_univ _
  obtain ⟨hRM, hSum⟩ := max_le_iff.mp hRMsum
  have hRM3 : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL3, sq_nonneg ((S.L : ℝ) - 3)]
  have hmM : 2 ≤ S.mM := by
    rcases hAlt with ⟨hm, _, _⟩ | ⟨hm, _⟩
    · omega
    · omega
  have hn (l : ℕ) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := by
    unfold MultiscaleAverages.nn
    rw [← L_eq S]
    have hL' := L_eq S
    have hm : 2 ≤ S.mT + (S.k - l) := by have := S.mM_le; omega
    have hP := Nat.pow_le_pow_right S.Lpos hm
    have hB : 2 * S.L ≤ S.L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
    exact (show 4 * hS S + 4 ≤ 2 * (2 * S.L) by omega).trans
      (Nat.mul_le_mul_left 2 (hB.trans hP))
  have hR' : 21 * S.L ≤ S.R := by rw [hSL]; omega
  have h := hP S hSL hR ΩD hWide U α₀ hα₀ hU hReg A hA α₁ hα₁ hCov
    (hSmall.trans (min_le_left _ _)) hAlt
  have hV : ∀ i x, V i x ∈ G.complexified :=
    (hAvg S hSL hR' hn hWide U α₀ hα₀ hU hReg A hA α₁ hα₁ hCov
      (hSmall.trans (min_le_right _ _))).1
  have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    have hαa : α₁ ≤ aCut := (le_add_of_nonneg_left (mul_nonneg (by positivity) hα₀)).trans
      (hSmall.trans (min_le_left _ _))
    have haS : α₁ ≤ 1 / (32 * (S.L : ℝ)) := hαa.trans (by rwa [hSL])
    have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    simpa only [mul_comm α₁ (32 * (S.L : ℝ))] using
      (le_div_iff₀ (mul_pos (by norm_num) hLpos)).1 haS
  rw [← hSL]
  apply retained_vector_schauder_of_physical_bounds hG h.bounds h.invertible hV
    (AverageHolo.carrier_le_complexified G hGc hconn) hr hβ hβ₁ hq hB₀ hB'₀ hRM hSum hTorus
  intro p J hSupp
  refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg (norm_nonneg J))).2 ?_
  intro j x x' γ hx hd hp
  have hSupp' (z : Site (SequenceAverages.N0 S))
      (hz : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf z p.1) : J j z = 0 := by
    exact hSupp j z (fun hb => (not_lt.mpr (by exact_mod_cast hz)) (dinf_lt_of_blk S hb))
  have hCmp := (retained_walk_holder_compare_truncD S G hWide hRM3 U hU A hα₁ hα
    hCov p hβ₁.le (norm_nonneg (J j)) (J j) (norm_le_pi_norm (J j)) hSupp').2
  have hα12 : 12 * (S.L : ℝ) * α₁ ≤ 1 := by
    nlinarith only [hα, mul_nonneg (Nat.cast_nonneg S.L) hα₁]
  calc
    _ ≤ holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => J j) :=
      le_holderNorm (f := fun (_ : Unit) => J j) () hx hd hp
    _ ≤ holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => J j) + ‖J j‖ :=
      hCmp.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg (J j)) hα12))
    _ ≤ _ := add_le_add (retained_vector_schauder_component_holder_le V p β J j) (norm_le_pi_norm J j)

end

end CoreLean.WalkLocal
