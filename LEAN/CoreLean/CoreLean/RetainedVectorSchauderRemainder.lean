module

public import CoreLean.RetainedVectorSchauderChart
public import CoreLean.RetainedVectorSchauderProjection

@[expose] public section

/-! The four quantitative terms of the physical vector Schauder remainder. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SequenceAverages SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => a0 S
local notation "spacing[" y "]" => (a * aB S y)
set_option quotPrecheck false in
local notation "K[" y "]" => (S.L ^ S.toDomSeq.sc (y : Bp S).1)
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

private theorem schauder_inner_stencil (center x z : Fine) {K : ℕ} (hK : 1 ≤ K)
    (hx : 2 * Blocks.dinf x center ≤ 5 * K) (hz : Blocks.dinf z x ≤ 2) :
    z ∈ schauderCubeAt center K := by
  have htri := Blocks.dinf_triangle z x center
  change Blocks.dinf z center ≤ 4 * K
  omega

private theorem schauder_signed_step_near (x : Fine) (i : Fin 4) (s : Fin 3) :
    Blocks.dinf (x + SFBounds.sgnv s (unit _ i)) x ≤ 1 := by
  unfold SFBounds.sgnv
  split_ifs
  · simpa only [sub_eq_add_neg] using dinf_sub_unit x i
  · rw [add_zero, dinf_self'' S]
    decide
  · exact dinf_add_unit x i

private theorem schauder_plaquette_corners (center x z : Fine) {K : ℕ} (hK : 1 ≤ K) (i j k : Fin 4)
    (hx : 2 * Blocks.dinf x center ≤ 5 * K) (hz : Contains i j z k x) :
    z ∈ schauderCubeAt center K ∧ (z + unit _ i) ∈ schauderCubeAt center K ∧
      (z + unit _ j) ∈ schauderCubeAt center K ∧ (z + unit _ i + unit _ j) ∈ schauderCubeAt center K := by
  have hCorner (w : Fine) (hw : ∃ i j s t, w = SFBounds.nbz S x i j s t) :
      w ∈ schauderCubeAt center K := by
    obtain ⟨i, j, s, t, rfl⟩ := hw
    apply schauder_inner_stencil center x _ hK hx
    unfold SFBounds.nbz
    let z' := x + SFBounds.sgnv s (unit _ i)
    exact (Blocks.dinf_triangle (z' + SFBounds.sgnv t (unit _ j)) z' x).trans
      (Nat.add_le_add (schauder_signed_step_near z' j t) (schauder_signed_step_near x i s))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SFBounds.corners_nbz S hz
  exact ⟨hCorner _ h₁, hCorner _ h₂, hCorner _ h₃, hCorner _ h₄⟩

-- The entire plaquette stencil is in the cube at sites where the interior equation is used.
/-- The two curvature terms of the vector equation have the physical
inverse-spacing bound in the small gauge chart. -/
theorem retained_vector_schauder_curvature_at {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (A v : Forms) (center : Fine) {K : ℕ} (hK : 1 ≤ K)
    (hA : ∀ i x, x ∈ schauderCubeAt center K → x + unit _ i ∈ schauderCubeAt center K →
      ((K : ℝ) * a) * ‖A i x‖ ≤ retainedVectorSchauderGaugeCutoff N ∧
      V i x = expU (Complex.I • ((a : ℂ) • A i x)))
    (hdA : ∀ i j x, x ∈ schauderCubeAt center K → x + unit _ i ∈ schauderCubeAt center K →
      x + unit _ j ∈ schauderCubeAt center K → x + unit _ j + unit _ i ∈ schauderCubeAt center K →
      ((K : ℝ) * a) ^ 2 * ‖Dfw (a : ℂ) RelativeAverage.oneC j (A i) x‖ ≤
        retainedVectorSchauderGaugeCutoff N)
    {T : ℝ} (hv : ∀ j z, z ∈ schauderCubeAt center K → ‖v j z‖ ≤ T * ((K : ℝ) * a))
    (i : Fin 4) (x : Fine) (hx : 2 * Blocks.dinf x center ≤ 5 * K) :
    ‖Kop (a : ℂ) V v i x‖ ≤ 60 * (3 * retainedVectorSchauderGaugeCutoff N) * T / ((K : ℝ) * a) ∧
    ‖hessOp' (a : ℂ) hG V v i x‖ ≤
      252 * ((N : ℝ) * Real.sqrt N) * (3 * retainedVectorSchauderGaugeCutoff N) * T /
        ((K : ℝ) * a) := by
  let c := retainedVectorSchauderGaugeCutoff N
  let t := a / ((K : ℝ) * a)
  let ω := 3 * c * t ^ 2
  have ha : 0 < a := a0_pos S
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : 0 < ((K : ℝ) * a) := mul_pos (lt_of_lt_of_le zero_lt_one hKR) ha
  have haK : a ≤ (K : ℝ) * a := le_mul_of_one_le_left ha.le hKR
  have hc₀ : 0 ≤ c := le_min (by norm_num) (by positivity)
  have hc : c ≤ 1 / 32 := min_le_left _ _
  have hRoot : 1 ≤ Real.sqrt N := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hc₆ : 3 * c ≤ 1 / 48 := by
    have h : c ≤ (1 / 3) * (1 / (48 * Real.sqrt N)) := min_le_right _ _
    have hi : 1 / (48 * Real.sqrt N) ≤ (1 : ℝ) / 48 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    linarith only [h, hi]
  have ht : 0 ≤ t := div_nonneg ha.le hb.le
  have ht₁ : t ≤ 1 := (div_le_one hb).2 haK
  have hω : ω ≤ 1 / 48 := by
    calc
      _ ≤ (3 * c) * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht₁ 2) (by positivity)
      _ ≤ _ := by simpa only [one_pow, mul_one] using hc₆
  have hP (μ ν : Fin 4) (z : Fine) (hz : z ∈ schauderCubeAt center K)
      (hμ : z + unit _ μ ∈ schauderCubeAt center K) (hν : z + unit _ ν ∈ schauderCubeAt center K)
      (hμν : z + unit _ μ + unit _ ν ∈ schauderCubeAt center K) :
      ‖((plaq V μ ν z : Matˣ) : Mat) - 1‖ ≤ ω :=
    retained_schauder_chart_plaquette_on_region V A (schauderCubeAt center K) haK hc₀ hc hA hdA μ ν z hz hμ hν hμν
  have hTr (μ : Fin 4) (z : Fine) (hz : z ∈ schauderCubeAt center K)
      (hz' : z + unit _ μ ∈ schauderCubeAt center K) (Z : Mat) :
      ‖Ad (V μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    retained_schauder_chart_transport_on_region V A haK μ z ((hA μ z hz hz').1.trans hc) (hA μ z hz hz').2 Z
  have hIn (z : Fine) (hz : Blocks.dinf z x ≤ 2) : z ∈ schauderCubeAt center K :=
    schauder_inner_stencil center x z hK hx hz
  have hx₀ : x ∈ schauderCubeAt center K := hIn x (by rw [dinf_self'' S]; omega)
  have hxAdd (j : Fin 4) : x + unit _ j ∈ schauderCubeAt center K :=
    hIn _ ((dinf_add_unit x j).trans (by decide))
  have hxSub (j : Fin 4) : x - unit _ j ∈ schauderCubeAt center K :=
    hIn _ ((dinf_sub_unit x j).trans (by decide))
  have hxSubAdd (j : Fin 4) : x - unit _ j + unit _ i ∈ schauderCubeAt center K := by
    apply hIn
    exact (Blocks.dinf_triangle _ (x - unit _ j) x).trans
      (Nat.add_le_add (dinf_add_unit (x - unit _ j) i) (dinf_sub_unit x j))
  have hxAddSub (j : Fin 4) : x + unit _ i - unit _ j ∈ schauderCubeAt center K := by
    simpa only [show x - unit _ j + unit _ i = x + unit _ i - unit _ j by abel] using hxSubAdd j
  have hKop := norm_Kop_le (a : ℂ) V v i x (ω := ω) (m₀ := T * ((K : ℝ) * a))
    (fun j _ => hP j i (x - unit _ j) (hxSub j)
      (by simpa only [sub_add_cancel] using hx₀) (hxSubAdd j)
      (by simpa only [sub_add_cancel] using hxAdd i)) hω
    (fun j _ Z => by
      have h := (hTr j (x - unit _ j) (hxSub j)
        (by simpa only [sub_add_cancel] using hx₀) Z).2
      exact h)
    (fun j _ Z => (hTr i (x - unit _ j) (hxSub j) (hxSubAdd j) Z).1)
    (fun j _ => hv j _ (hxAddSub j))
  have hH := norm_hessOp'_le (a : ℂ) hG (Complex.ofReal_ne_zero.2 ha.ne') (one_lt_NF S)
    V v i x (m₀ := T * ((K : ℝ) * a)) (ω := ω)
    (fun μ ν z _ hz => by
      obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := schauder_plaquette_corners center x z hK μ ν i hx hz
      have hp := hP μ ν z hz₁ hz₂ hz₃ hz₄
      exact ⟨hp.trans (hω.trans (by norm_num)), (hs_le_opNorm (NeZero.pos N) _).trans hp⟩)
    (fun μ ν z _ hz Z => by
      obtain ⟨hz₁, hz₂, hz₃, _⟩ := schauder_plaquette_corners center x z hK μ ν i hx hz
      exact ⟨(hTr μ z hz₁ hz₂ Z).1, (hTr ν z hz₁ hz₃ Z).1⟩)
    (fun μ ν z _ hz => by
      obtain ⟨hz₁, hz₂, hz₃, _⟩ := schauder_plaquette_corners center x z hK μ ν i hx hz
      exact ⟨hv μ z hz₁, hv ν _ hz₂, hv μ _ hz₃, hv ν z hz₁⟩)
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at hKop hH
  constructor
  · exact hKop.trans_eq (by dsimp only [ω, t, c]; field_simp [ha.ne', hb.ne'])
  · exact hH.trans_eq (by dsimp only [ω, t, c]; field_simp [ha.ne', hb.ne'])

/-- The two curvature terms of the vector equation have the physical
inverse-spacing bound in the small gauge chart. -/
theorem retained_vector_schauder_curvature {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (A v : Forms) (y : Bp S)
    (hA : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      spacing[y] * ‖A i x‖ ≤ retainedVectorSchauderGaugeCutoff N ∧
      V i x = expU (Complex.I • ((a : ℂ) • A i x)))
    (hdA : ∀ i j x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      x + unit _ j ∈ schauderCube y 4 → x + unit _ j + unit _ i ∈ schauderCube y 4 →
      spacing[y] ^ 2 * ‖Dfw (a : ℂ) RelativeAverage.oneC j (A i) x‖ ≤
        retainedVectorSchauderGaugeCutoff N)
    {T : ℝ} (hv : ∀ j z, z ∈ schauderCube y (4 + S.L) → ‖v j z‖ ≤ T * spacing[y])
    (i : Fin 4) (x : Fine) (hx : 2 * Blocks.dinf x y.1 ≤ 5 * K[y]) :
    ‖Kop (a : ℂ) V v i x‖ ≤ 60 * (3 * retainedVectorSchauderGaugeCutoff N) * T / spacing[y] ∧
    ‖hessOp' (a : ℂ) hG V v i x‖ ≤
      252 * ((N : ℝ) * Real.sqrt N) * (3 * retainedVectorSchauderGaugeCutoff N) * T /
        spacing[y] := by
  have hK : 1 ≤ K[y] := pow_pos S.Lpos _
  have ha : ((K[y] : ℕ) : ℝ) * a = spacing[y] := by unfold aB; push_cast; ring
  have h := retained_vector_schauder_curvature_at hG V A v y.1 hK (T := T)
    (fun j z hz hz' => by rw [ha]; exact hA j z hz hz')
    (fun j k z hz hzj hzk hzjk => by rw [ha]; exact hdA j k z hz hzj hzk hzjk)
    (fun j z hz => by
      rw [ha]
      exact hv j z (hz.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    i x hx
  rwa [ha] at h

omit [NeZero N] in
/-- The vector averaging constraint term from the enlarged-cube value bound. -/
theorem retained_vector_schauder_constraint_bound (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) {qQ T : ℝ} (hq : 0 ≤ qQ) (hT : 0 ≤ T)
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ RMS) (hQ : RetainedVectorSchauderConstraint V y qQ)
    (v : Forms) (hv : ∀ j z, z ∈ schauderCube y (4 + S.L) → ‖v j z‖ ≤ T * spacing[y])
    (i : Fin 4) (x : Fine) (hx : 2 * Blocks.dinf x y.1 ≤ 5 * K[y]) :
    ‖constraintOp S (fun _ => True) logM V 1 v i x‖ ≤ qQ * (S.L : ℝ)^2 * T / spacing[y] := by
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx₀ : x ∈ schauderCube y 4 :=
    schauder_inner_stencil y.1 x x (pow_pos S.Lpos _) hx (by rw [dinf_self'' S]; omega)
  have hx₁ : x + unit _ i ∈ schauderCube y 4 :=
    schauder_inner_stencil y.1 x _ (pow_pos S.Lpos _) hx ((dinf_add_unit x i).trans (by decide))
  have hx' : x ∈ schauderCube y (4 + S.L) :=
    hx₀.trans (Nat.mul_le_mul_right _ (by omega))
  have hScale := (retained_schauder_cube_geometry hRM y x hx').1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by linarith
  have ha (z : Bp S) : 0 < spacing[z] := mul_pos (a0_pos S) (aB_pos S z)
  have hai : spacing[y] / S.L ≤ spacing[p] := by
    apply (div_le_iff₀ hLp).2
    have hPow : aB S y ≤ (S.L : ℝ) * aB S p := by
      unfold aB
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL hScale
    exact (mul_le_mul_of_nonneg_left hPow (a0_pos S).le).trans_eq (by ring)
  have hM : 0 ≤ T * spacing[y] := mul_nonneg hT (ha y).le
  have h := hQ i x hx₀ hx₁ v (T * spacing[y]) hM (fun j z hz _ => hv j z hz)
  have h' : ‖constraintOp S (fun _ => True) logM V 1 v i x‖ ≤
      qQ * spacing[p]⁻¹ ^ 2 * (T * spacing[y]) := by
    exact h.trans_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring)
  exact (InteriorSchauder.rho_bound hq hai (ha y) hL hT le_rfl h' hM).trans_eq (by
    rw [div_eq_mul_inv]
    ring)

/-- Moving the projection bound from the determining block of the
observation site to the center of the Schauder cube. -/
theorem retained_vector_schauder_projection_cube {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r B₀ M : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RMS)
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ RMS)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (y p : Bp S) (v : Forms) (hv : piF1 hG (S.ef ⁻¹' ΩD) v = v)
    (hGrad : ∀ (q : Bp S) i z, z ∈ Blk S.toDomSeq (S.toDomSeq.sc q.1) q.1 →
      ‖Dbw (a : ℂ) V i (v i) z‖ ≤ M * Real.exp (-(r * dB S q p)))
    (κ : Fin 4) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
    ‖vectorDirichletDP hG S V (S.ef ⁻¹' ΩD) v κ x‖ ≤
      (4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)) *
        ((S.L : ℝ) * Real.exp (r / 4 * (4 * S.L * (4 + 2 * S.L)))) *
        spacing[y]⁻¹ * Real.exp (-(r / 4 * dB S y p)) * M := by
  let q : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  obtain ⟨hScale, _, hDist⟩ := retained_schauder_cube_geometry hRM y x hx
  have ha (z : Bp S) : 0 < spacing[z] := mul_pos (a0_pos S) (aB_pos S z)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by linarith
  have hSpacing : spacing[y] ≤ S.L * spacing[q] := by
    have hPow : aB S y ≤ (S.L : ℝ) * aB S q := by
      unfold aB
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL hScale
    exact (mul_le_mul_of_nonneg_left hPow (a0_pos S).le).trans_eq (by ring)
  have hi : spacing[q]⁻¹ ≤ (S.L : ℝ) * spacing[y]⁻¹ := by
    have hs : spacing[y] / S.L ≤ spacing[q] :=
      (div_le_iff₀ hLp).2 (hSpacing.trans_eq (by ring))
    calc
      _ ≤ (spacing[y] / (S.L : ℝ))⁻¹ := (inv_le_inv₀ (ha q) (div_pos (ha y) hLp)).2 hs
      _ = _ := by rw [inv_div, div_eq_mul_inv]
  have hExp : Real.exp (-(r / 4 * dB S q p)) ≤
      Real.exp (r / 4 * (4 * S.L * (4 + 2 * S.L))) * Real.exp (-(r / 4 * dB S y p)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have ht : dB S y p ≤ dB S y q + dB S q p := S.dF_triangle y.1 q.1 p.1
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r / 4),
      mul_le_mul_of_nonneg_left hDist (by positivity : 0 ≤ r / 4)]
  refine (retained_vector_schauder_projection_bound hG hP hr hB₀ hM hSum hV q p v hv
    hGrad κ x (mem_blk_bc S x)).trans ?_
  have hc : 0 ≤ (4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)) := by
    unfold Summation.ContSeq.c1
    positivity
  calc
    _ ≤ (4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)) * ((S.L : ℝ) * spacing[y]⁻¹) *
        (Real.exp (r / 4 * (4 * S.L * (4 + 2 * S.L))) * Real.exp (-(r / 4 * dB S y p))) * M := by
      gcongr
      exact mul_nonneg hc (mul_nonneg hLp.le (inv_nonneg.mpr (ha y).le))
    _ = _ := by ring

end

end CoreLean.WalkLocal
