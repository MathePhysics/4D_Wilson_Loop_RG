module

public import CoreLean.RetainedTripleSetCubicLocality
public import CoreLean.RetainedTripleSetMoments
public import CoreLean.RetainedTripleCurvature

@[expose] public section

/-! A complexified continuation for the quantitative cubic stencil estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds LatticePaths BlockHolonomies RetainedVariational SmallFieldBlocks MultiscaleAverages
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms

def tripleSet_in_cube_bond (Z : Set Torus) (i : Fin 4) (x : Fine) : Prop :=
  ∃ y ∈ retainedTripleSetEnlargement Z, x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube y) i

/-- Continue the locally given links by the identity on links outside
the union of the prescribed cubes. -/
def retainedTripleSetContinuation (Z : Set Torus) (V : Cfg) : Cfg :=
  fun i x => if tripleSet_in_cube_bond Z i x then V i x else 1

private theorem tripleSetContinuation_eq (Z : Set Torus) (V : Cfg) {y : Torus}
    (hy : y ∈ retainedTripleSetEnlargement Z) {i : Fin 4} {x : Fine}
    (hx : x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube y) i) :
    retainedTripleSetContinuation Z V i x = V i x :=
  ite_eq_left ⟨y,hy,hx⟩

private theorem tripleSetContinuation_enlarged_eq (Z : Set Torus) (V : Cfg) (i : Fin 4) (x : Fine)
    (hx : S.ef x ∈ retainedTripleSetEnlargement Z) :
    retainedTripleSetContinuation Z V i x = V i x :=
  tripleSetContinuation_eq Z V hx (retainedTripleSet_link_in_cube i x)

/-- The continuation is analytic in a family whose links are analytic
on the prescribed local cubes. -/
theorem retainedTripleSetContinuation_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z Y : Set Torus) (V : E → Cfg) (q₀ : E)
    (hY : ∀ y ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube y ⊆ Y)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (i : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun q => (retainedTripleSetContinuation Z (V q) i x : Mat)) q₀ := by
  by_cases h : tripleSet_in_cube_bond Z i x
  · obtain ⟨y,hy,hx⟩ := h
    exact (hV i x ⟨hY y hy hx.1,hY y hy hx.2⟩).congr
      (Filter.Eventually.of_forall fun q => congrArg Units.val (tripleSetContinuation_eq Z (V q) hy hx).symm)
  · have hEq (q : E) : retainedTripleSetContinuation Z (V q) i x = 1 := ite_eq_right h
    simp only [hEq,Units.val_one]
    exact analyticAt_const

/-- The same local gauges witness the background conditions for the continuation. -/
theorem retainedTripleSetContinuation_background (Z : Set Torus) (V : Cfg)
    {εp α₁ : ℝ} {trivial : Prop} (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial) :
    RetainedTripleSetBackground (G := G) Z (retainedTripleSetContinuation Z V) εp α₁ trivial := by
  intro y hy
  obtain ⟨U,X,hMove,hGauge,hP,hX,hDX⟩ := hBg y hy
  refine ⟨U,X,fun i x hx => ?_,hGauge,hP,hX,hDX⟩
  rw [tripleSetContinuation_eq Z V hy hx]
  exact hMove i x hx

/-- The continuation supplies complexified links and both bounded
transports globally without changing the links of any prescribed cube. -/
theorem retainedTripleSetContinuation_transport (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) {εp α₁ : ℝ} {trivial : Prop} (hα : α₁ ≤ 1/32)
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial) :
    (∀ i x, retainedTripleSetContinuation Z V i x ∈ G.complexified) ∧
      ∀ i x (W : Mat), ‖Ad (retainedTripleSetContinuation Z V i x) W‖ ≤ 2*‖W‖ ∧
        ‖Ad (retainedTripleSetContinuation Z V i x)⁻¹ W‖ ≤ 2*‖W‖ := by
  have hAll (i : Fin 4) (x : Fine) :
      retainedTripleSetContinuation Z V i x ∈ G.complexified ∧
        ∀ W : Mat, ‖Ad (retainedTripleSetContinuation Z V i x) W‖ ≤ 2*‖W‖ ∧
          ‖Ad (retainedTripleSetContinuation Z V i x)⁻¹ W‖ ≤ 2*‖W‖ := by
    by_cases hx : tripleSet_in_cube_bond Z i x
    · obtain ⟨y,hy,hLink⟩ := hx
      rw [tripleSetContinuation_eq Z V hy hLink]
      exact retainedTripleSet_cube_bond hCarrier hBg hα y hy i x hLink
    · rw [show retainedTripleSetContinuation Z V i x = 1 from ite_eq_right hx]
      simp only [one_mem,_root_.inv_one,CoreLean.Ad_one,true_and]
      intro W
      have h : ‖W‖ ≤ 2*‖W‖ := by linarith only [norm_nonneg W]
      exact ⟨h,h⟩
  exact ⟨fun i x => (hAll i x).1,fun i x => (hAll i x).2⟩

/-- The continued field has the actual regional plaquette bound on the
one-step collar of the fine support. -/
theorem retainedTripleSetContinuation_plaquettes (Z : Set Torus) (V : Cfg)
    {εp α₁ : ℝ} {trivial : Prop} (hε : 0 ≤ εp) (hα : 0 ≤ α₁)
    (hεs : Real.sqrt N * εp ≤ 1/512) (hαs : α₁ ≤ 1/512)
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial) :
    ∀ j ≤ S.k, PlaqBound (retainedTripleSetContinuation Z V)
      (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' Z))
      ((Real.sqrt N*εp+10*α₁)*(a0 S/sp S.L S.k j)^2) := by
  intro j hj i k x _ hx
  have hx' := retainedTripleSet_near_enlargement hx.1.2
  obtain ⟨U,X,hUX,_,hP,hVal,hD⟩ := hBg (S.ef x) hx'
  let C := S.ef ⁻¹' retainedTripleSetCube (S.ef x)
  have hc : Contains i k x i x := Or.inl ⟨rfl,Or.inl rfl⟩
  have hCube : PlaqIn C i k x :=
    ⟨retainedTripleSet_star_in_cube hc (by simp),retainedTripleSet_star_in_cube hc (by simp),
      retainedTripleSet_star_in_cube hc (by simp),retainedTripleSet_star_in_cube hc (by simp)⟩
  have hΩ : PlaqIn (S.toDomSeq.Ω j) i k x := ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
  have hBase := hP j hj i k x
    ⟨⟨hCube.1,hΩ.1⟩,⟨hCube.2.1,hΩ.2.1⟩,⟨hCube.2.2.1,hΩ.2.2.1⟩,⟨hCube.2.2.2,hΩ.2.2.2⟩⟩
  have hD' (i k : Fin 4) (z : Fine) (hz : PlaqIn C k i z) :
      ((S.L : ℝ)^(S.toDomSeq.sc z))^2 * ‖Ad (U k z) (X i (z+unit _ k)) - X i z‖ ≤ α₁ :=
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (norm_nonneg _))).trans (hD i k z hz)
  have hV := (retainedTripleSet_local_plaquette C V U X hε hα hεs hαs
    (fun b z hz => ⟨(hUX b z hz).1,(hUX b z hz).2.2⟩) hVal hD' hCube hΩ hBase).2
  rw [SmallPlaquettes.plaq_congr (retainedTripleSetContinuation Z V) V i k x
    (tripleSetContinuation_eq Z V hx' ⟨hCube.1,hCube.2.1⟩)
    (tripleSetContinuation_eq Z V hx' ⟨hCube.2.1,hCube.2.2.2⟩)
    (tripleSetContinuation_eq Z V hx' ⟨hCube.2.2.1,by simpa only [add_right_comm x] using hCube.2.2.2⟩)
    (tripleSetContinuation_eq Z V hx' ⟨hCube.1,hCube.2.2.1⟩)]
  exact hV

/-- The forward difference of a supported form reads the continuation only
on links already prescribed by the local cubes. -/
theorem retainedTripleSetContinuation_forward (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (A : retainedTripleFineSpace hG Z) (i j : Fin 4) (x : Fine) :
    Dfw (aC S) (retainedTripleSetContinuation Z V) i (A.val j) x = Dfw (aC S) V i (A.val j) x := by
  let D := S.ef ⁻¹' Z
  have hPA : piF1 hG D A.val = A.val := congrArg Subtype.val (retainedTripleCompress_self hG Z A)
  by_cases hx : S.ef x ∈ retainedTripleSetEnlargement Z
  · simp only [Dfw,tripleSetContinuation_enlarged_eq Z V i x hx]
  · have hNext : x+unit _ i ∉ bondsOf D j := by
      intro h
      exact hx (retainedTripleSet_mem_enlargement h.1 (by rw [dist_comm]; exact support_neighbor_dist S x i))
    have hZero : A.val j (x+unit _ i) = 0 := by
      rw [← hPA]
      change (bondsOf D j).indicator (fun z => piProj hG (A.val j z)) (x+unit _ i) = 0
      exact Set.indicator_of_notMem hNext (fun z => piProj hG (A.val j z))
    simp only [Dfw,hZero,Ad,mul_zero,zero_mul]

/-- First-order fine norms of supported forms are the same for the
original pair and the continuation. -/
theorem retainedTripleSetContinuation_field_norm (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (w : Bp S → ℝ) (A : retainedTripleFineSpace hG Z) :
    landauFieldNorm (retainedTripleSetContinuation Z V) w A.val = landauFieldNorm V w A.val := by
  have he : (fun b : Fin 4 × Fin 4 => Dfw (aC S) (retainedTripleSetContinuation Z V) b.1 (A.val b.2)) =
      fun b : Fin 4 × Fin 4 => Dfw (aC S) V b.1 (A.val b.2) :=
    funext fun b => funext (retainedTripleSetContinuation_forward hG Z V A b.1 b.2)
  simp only [landauFieldNorm,he]

/-- The compressed linear Hessian reads the continued links only on the
collar on which they agree with the physical pair. -/
theorem retainedTripleSetContinuation_hessian (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (A : Forms) :
    retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) (retainedTripleSetContinuation Z V) A) =
      retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V A) :=
  Subtype.ext (SFBounds.hess_local (S := S) hG
    (fun i x hx => tripleSetContinuation_enlarged_eq Z V i x (retainedTripleSet_near_enlargement hx))
    (aC S) (aC_ne S) A)

/-- The physical current uses the same collar after zero extension of the pair. -/
theorem retainedTripleSetContinuation_current (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (s : Source) :
    retainedTripleCompress hG Z (retainedTripleSource (retainedTripleSetContinuation Z V) s) =
      retainedTripleCompress hG Z (retainedTripleSource V s) :=
  retainedTripleSet_current_congr_near hG (retainedTripleSetContinuation Z V) V
    (fun i x hx => tripleSetContinuation_enlarged_eq Z V i x (retainedTripleSet_near_enlargement hx))
    s s (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The regional Hessian decomposition is unchanged by continuing the
pair outside the local cubes. -/
theorem retainedTripleSetContinuation_hessian_sources (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (A : retainedTripleFineSpace hG Z) :
    retainedTripleHessianSources hG Z (retainedTripleSetContinuation Z V) A.val =
      retainedTripleHessianSources hG Z V A.val := by
  let W := retainedTripleSetContinuation Z V
  let P := piF1 hG (S.ef ⁻¹' Z)
  have hD : D1 (aC S) W A.val = D1 (aC S) V A.val := by
    funext i j x
    change Dfw (aC S) W i (A.val j) x - Dfw (aC S) W j (A.val i) x =
      Dfw (aC S) V i (A.val j) x - Dfw (aC S) V j (A.val i) x
    rw [retainedTripleSetContinuation_forward,retainedTripleSetContinuation_forward]
  let K := D1 (aC S) V A.val
  have hCurl : P (Ds2 (aC S) W K) = P (Ds2 (aC S) V K) := by
    have he := congrArg Subtype.val (retainedTripleSetContinuation_current hG Z V
      (K,(0 : Form0 N (SequenceAverages.N0 S)),0))
    have hZero (U : Cfg) : D0 (aC S) U (0 : Form0 N (SequenceAverages.N0 S)) = 0 :=
      map_zero (D0L (aC S) U)
    change P (Ds2 (aC S) W K + D0 (aC S) W 0 + 0) =
      P (Ds2 (aC S) V K + D0 (aC S) V 0 + 0) at he
    simpa only [hZero,add_zero] using he
  have hH := congrArg Subtype.val (retainedTripleSetContinuation_hessian hG Z V A.val)
  change P (Ds2 (aC S) W (D1 (aC S) W A.val) + hessOp' (aC S) hG W A.val) =
    P (Ds2 (aC S) V K + hessOp' (aC S) hG V A.val) at hH
  rw [hD,map_add,map_add,hCurl] at hH
  change (D1 (aC S) W A.val,0,P (hessOp' (aC S) hG W A.val)) =
    (D1 (aC S) V A.val,0,P (hessOp' (aC S) hG V A.val))
  rw [hD,add_left_cancel hH]

/-- Both physical averages are invariant when the background is continued
outside the prescribed averaging boxes. -/
theorem retainedTripleSetContinuation_averages (Z : Set Torus) (V : Cfg)
    (hn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (A : Forms) :
    retainedTripleSetRemainder Z (retainedTripleSetContinuation Z V) A = retainedTripleSetRemainder Z V A ∧
      ∀ B, retainedTripleSetQuadratic Z (retainedTripleSetContinuation Z V) A B =
        retainedTripleSetQuadratic Z V A B :=
  retainedTripleSet_averages_congr_on_cubes hn hRM (retainedTripleSetContinuation Z V) V
    (fun _ hy _ _ hx => tripleSetContinuation_eq Z V hy hx) A

/-- The scalar cubic action is unchanged by continuing the background. -/
theorem retainedTripleSetContinuation_cubic (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (A : retainedTripleFineSpace hG Z) :
    V0 (aC S) hG (retainedTripleSetContinuation Z V) A.val = V0 (aC S) hG V A.val :=
  retainedTripleSet_cubic_congr_on_enlargement hG (retainedTripleSetContinuation Z V) V
    (fun i x hx => tripleSetContinuation_enlarged_eq Z V i x hx.1) A

private theorem tripleSet_star_link_continuation (Z : Set Torus) (V : Cfg)
    {i : Fin 4} {x : Fine} (hx : S.ef x ∈ Z) {b : Fin 4 × Fine}
    (hb : b ∈ supportCurrentLinks S i x) :
    retainedTripleSetContinuation Z V b.1 b.2 = V b.1 b.2 := by
  have hx' := retainedTripleSet_mem_enlargement hx (by rw [dist_self]; exact (a0_pos S).le)
  have hDist := supportCurrentLinks_dist S i x hb
  let j := S.toContSeq.D.scale (S.ef x)+1
  have hScale : a0 S ≤ sp S.L S.k j := by
    simpa only [sp,pow_zero,one_mul,a0] using S.sp_mono (Nat.zero_le j)
  have hAd : 3*a0 S ≤ 8*sp S.L S.k j := by linarith only [hScale,(a0_pos S).le]
  exact tripleSetContinuation_eq Z V hx' ⟨hDist.1.trans hAd,hDist.2.trans hAd⟩

/-- The physical cubic value source at a supported bond is the source
computed using the controlled continuation. -/
theorem retainedTripleSetContinuation_cubic_source (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (A : Forms) :
    retainedTripleCompress hG Z (N0 (aC S) hG (retainedTripleSetContinuation Z V) A) =
      retainedTripleCompress hG Z (N0 (aC S) hG V A) := by
  let D := S.ef ⁻¹' Z
  let W := retainedTripleSetContinuation Z V
  let P := piF1 hG D
  have hH : P (hessLin (aC S) hG (aC_ne S) W A) = P (hessLin (aC S) hG (aC_ne S) V A) :=
    SFBounds.hess_local (S := S) hG
      (fun i x hx => tripleSetContinuation_enlarged_eq Z V i x (retainedTripleSet_near_enlargement hx)) _ (aC_ne S) A
  have hCurrent (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf D i) :
      current (aC S) hG W i x = current (aC S) hG V i x :=
    support_current_local S hG W V i x fun b hb => tripleSet_star_link_continuation Z V hx.1 hb
  have hGrad (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf D i) :
      gradAction (aC S) hG W A i x = gradAction (aC S) hG V A i x := by
    have hMove : current (aC S) hG (expMul (aC S) A W) i x =
        current (aC S) hG (expMul (aC S) A V) i x := by
      apply support_current_local S hG (expMul (aC S) A W) (expMul (aC S) A V) i x
      intro b hb
      have h : W b.1 b.2 = V b.1 b.2 := tripleSet_star_link_continuation Z V hx.1 hb
      simp only [expMul,h]
    simp only [gradAction,hMove]
  have hCompress {F F' : Forms} (h : ∀ i x, x ∈ bondsOf D i → F i x = F' i x) :
      P F = P F' := by
    funext i x
    change (bondsOf D i).indicator (fun z => piProj hG (F i z)) x =
      (bondsOf D i).indicator (fun z => piProj hG (F' i z)) x
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,h i x hx]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]
  apply Subtype.ext
  change P (gradAction (aC S) hG W A - current (aC S) hG W - hessLin (aC S) hG (aC_ne S) W A) =
    P (gradAction (aC S) hG V A - current (aC S) hG V - hessLin (aC S) hG (aC_ne S) V A)
  simp only [map_sub,hCompress hGrad,hCompress hCurrent,hH]

/-- The actual cubic source is quadratic on the supported ball. The
required curvature and transport bounds are supplied by the local pair. -/
theorem retainedTripleSet_cubic_value_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) {εp α₁ : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hε : 0 ≤ εp) (hα : 0 ≤ α₁) (hεs : Real.sqrt N * εp ≤ 1/512) (hαs : α₁ ≤ 1/512)
    (hP : (S.L : ℝ)^2 * (Real.sqrt N*εp+10*α₁) ≤ (48*Real.sqrt N)⁻¹)
    (hRM : S.L ≤ S.R*S.L^S.mM)
    (A : retainedTripleFineSpace hG Z)
    (hA : landauFieldNorm V (fun _ => 1) A.val ≤ (48*Real.sqrt N)⁻¹/(2*S.L)) :
    landauValueNorm (fun _ => 1) (-3)
      (piF1 hG (S.ef ⁻¹' Z) (N0 (aC S) hG V A.val)) ≤
      4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(1024*N)*(S.L : ℝ)^4) *
        landauFieldNorm V (fun _ => 1) A.val^2 := by
  let W := retainedTripleSetContinuation Z V
  let A' : lieForms (n := SequenceAverages.N0 S) hG := ⟨A.val,retainedTripleFineSpace_mem_lie hG Z A⟩
  have hε' : 0 ≤ Real.sqrt N*εp+10*α₁ := by positivity
  have ⟨hW,hTr⟩ := retainedTripleSetContinuation_transport hCarrier Z V (hαs.trans (by norm_num)) hBg
  have hPla := retainedTripleSetContinuation_plaquettes Z V hε hα hεs hαs hBg
  have hN := retainedTripleSetContinuation_field_norm hG Z V (fun _ => 1) A
  have h := retained_cubic_gradient_regional S hG (S.ef ⁻¹' Z) hRM W hW hε' hP hPla hTr A'
    (by change landauFieldNorm W _ A.val ≤ _; rwa [hN])
  have hEq := congrArg Subtype.val (retainedTripleSetContinuation_cubic_source hG Z V A.val)
  change piF1 hG (S.ef ⁻¹' Z) (N0 (aC S) hG W A.val) =
    piF1 hG (S.ef ⁻¹' Z) (N0 (aC S) hG V A.val) at hEq
  change landauValueNorm (fun _ => 1) (-3) (piF1 hG (S.ef ⁻¹' Z) (N0 (aC S) hG W A.val)) ≤
    _ * landauFieldNorm W (fun _ => 1) A.val^2 at h
  rwa [hEq,hN] at h

/-- The derivative bound uses the actual compressed cubic source and
the weighted norm of the supported tangent. -/
theorem retainedTripleSet_cubic_derivative_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) {εp α₁ σ : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hε : 0 ≤ εp) (hα : 0 ≤ α₁) (hεs : Real.sqrt N*εp ≤ 1/512) (hαs : α₁ ≤ 1/512)
    (hP : (S.L : ℝ)^2*(Real.sqrt N*εp+10*α₁) ≤ 1/(48*Real.sqrt N))
    (hRM : 1 ≤ S.R*S.L^S.mM)
    (A B : retainedTripleFineSpace hG Z)
    (hA : 4*landauFieldNorm V (fun _ => 1) A.val ≤ 1/(48*Real.sqrt N)/(2*S.L))
    (w : Bp S → ℝ) (hσ : 0 ≤ σ) (hw : landauWeightOfRate σ w) :
    let F (A : retainedTripleFineSpace hG Z) := piF1 hG (S.ef ⁻¹' Z) (N0 (aC S) hG V A.val)
    let C := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(512*N)*(S.L : ℝ)^4)
    AnalyticAt ℂ F A ∧
    landauValueNorm w (-3) (fderiv ℂ F A B) ≤
      4*Real.sqrt N*C*Real.exp (σ*(4+3*(S.L : ℝ))) *
        landauFieldNorm V (fun _ => 1) A.val * landauFieldNorm V w B.val := by
  intro F C
  let E := retainedTripleFineSpace hG Z
  let W := retainedTripleSetContinuation Z V
  let I : E →L[ℂ] lieForms (n := SequenceAverages.N0 S) hG :=
    LinearMap.toContinuousLinearMap (E.inclusion (fun A hA => retainedTripleFineSpace_mem_lie hG Z ⟨A,hA⟩))
  let P := piF1 hG (S.ef ⁻¹' Z)
  let Q : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap P
  let G (A : lieForms (n := SequenceAverages.N0 S) hG) := N0 (aC S) hG W A.val
  have hε' : 0 ≤ Real.sqrt N*εp+10*α₁ := by positivity
  have ⟨hW,hTr⟩ := retainedTripleSetContinuation_transport hCarrier Z V (hαs.trans (by norm_num)) hBg
  have hPla := retainedTripleSetContinuation_plaquettes Z V hε hα hεs hαs hBg
  have hEq : F = fun A => P (G (I A)) := by
    funext B
    exact (congrArg Subtype.val (retainedTripleSetContinuation_cubic_source hG Z V B.val)).symm
  have hAn : AnalyticAt ℂ G (I A) := analyticAt_N0 (aC S) hG (aC_ne S) hW (I A)
  have hAnF : AnalyticAt ℂ F A := by
    rw [hEq]
    have hComp : AnalyticAt ℂ (G ∘ I) A := hAn.comp (f := I) (I.analyticAt A)
    exact (Q.analyticAt (G (I A))).comp (f := G ∘ I) hComp
  have hDf : HasFDerivAt F
      (Q.comp ((fderiv ℂ G (I A)).comp I)) A := by
    rw [hEq]
    exact Q.hasFDerivAt.comp A
      (hAn.differentiableAt.hasFDerivAt.comp A I.hasFDerivAt)
  refine ⟨hAnF,?_⟩
  rw [hDf.fderiv]
  change landauValueNorm w (-3) (P (fderiv ℂ G (I A) (I B))) ≤ _
  have hAnorm := retainedTripleSetContinuation_field_norm hG Z V (fun _ => 1) A
  have hBnorm := retainedTripleSetContinuation_field_norm hG Z V w B
  have hA' : 4*landauFieldNorm W (fun _ => 1) (I A).val ≤ 1/(48*Real.sqrt N)/(2*S.L) := by
    change 4*landauFieldNorm W (fun _ => 1) A.val ≤ _
    rwa [hAnorm]
  have h := retained_triple_weighted_cubic_derivative hG (S.ef ⁻¹' Z) W hW hRM
    hε' hP hPla hTr (I A) (I B) hA' w hσ hw
  change landauValueNorm w (-3) (P (fderiv ℂ G (I A) (I B))) ≤
    4*Real.sqrt N*C*Real.exp (σ*(4+3*(S.L : ℝ))) *
      landauFieldNorm W (fun _ => 1) A.val * landauFieldNorm W w B.val at h
  rwa [hAnorm,hBnorm] at h

private theorem tripleSet_layerOrderThreeNorm_add (Z : Set Torus) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (μ ν : retainedTripleSetRows Z → Mat) :
    retainedTripleSetLayerOrderThreeNorm Z w (μ+ν) ≤
      retainedTripleSetLayerOrderThreeNorm Z w μ + retainedTripleSetLayerOrderThreeNorm Z w ν := by
  let m := retainedTripleSetLayerOrderThreeNorm Z w μ
  let n := retainedTripleSetLayerOrderThreeNorm Z w ν
  have hm := retainedTripleSetLayerOrderThreeNorm_nonneg Z w hw μ
  have hn := retainedTripleSetLayerOrderThreeNorm_nonneg Z w hw ν
  apply (retainedTripleSetLayerOrderThreeNorm_le Z w _ (add_nonneg hm hn)).2
  intro b
  let a := retainedAverageLayerWeight S w (-3) b.val
  have ha : 0 ≤ a := mul_nonneg (hw _) (Real.rpow_nonneg b.val.ac_pos.le _)
  have hμ : a*‖μ b‖ ≤ m := (retainedTripleSetLayerOrderThreeNorm_le Z w μ hm).1 le_rfl b
  have hν : a*‖ν b‖ ≤ n := (retainedTripleSetLayerOrderThreeNorm_le Z w ν hn).1 le_rfl b
  change a*‖μ b+ν b‖ ≤ m+n
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans ?_
  rw [mul_add]
  exact add_le_add hμ hν

private theorem tripleSet_liftTranspose_compression (hG : G.LieInput) (Z : Set Torus)
    (op : RetainedTripleSetOperators hG Z) (p : Forms) :
    retainedTripleSetLiftTranspose hG Z op (piF1 hG (S.ef ⁻¹' Z) p) =
      retainedTripleSetLiftTranspose hG Z op p :=
  retainedTripleSetLiftTranspose_compress_congr hG Z op (Subtype.ext (piF1_idem hG (S.ef ⁻¹' Z) p))

/-- The actual Hessian-plus-cubic layer moment in the physical gradient. -/
theorem retainedTripleSet_hessian_cubic_transpose_bound (hG : G.LieInput)
    (hCarrier : G.carrier ≤ G.complexified) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) {εp α₁ c₆ β B θ δ₀ Csum : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hε : 0 ≤ εp) (hα : 0 ≤ α₁) (hc₆ : 0 ≤ c₆)
    (hc₆s : c₆ ≤ min (1/512) (48*Real.sqrt N)⁻¹)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hRM' : S.L ≤ S.R*S.L^S.mM)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ₀) (hCsum : 0 ≤ Csum)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ*dB S y c))) ≤ Csum)
    (A : retainedTripleFineSpace hG Z)
    (hA : landauFieldNorm V (fun _ => 1) A.val ≤ (48*Real.sqrt N)⁻¹/(2*S.L)) :
    let n := landauFieldNorm V (fun _ => 1) A.val
    let CΔ := 252*(N : ℝ)*Real.sqrt N*S.L*c₆*retainedAverageWeightLoss S δ₀
    let C₀ := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(1024*N)*(S.L : ℝ)^4)
    retainedTripleSetLayerOrderThreeNorm Z (fun _ => 1) (retainedTripleSetLiftTranspose hG Z op
      (N0 (aC S) hG V A.val + hessLin (aC S) hG (aC_ne S) V A.val)) ≤
        ((N : ℝ)*(B*Real.sqrt N)*Csum*(64+4*CΔ))*n + (4*(N : ℝ)*B*Real.sqrt N*Csum)*(C₀*n^2) := by
  intro n CΔ C₀
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hScale : c₆/(S.L : ℝ)^2 ≤ c₆ := div_le_self hc₆ hL₂
  have hc₆' := hc₆s.trans (min_le_left _ _)
  have hα' : 10*α₁ ≤ 10*(S.L : ℝ)^2*α₁ := by
    have h := mul_le_mul_of_nonneg_right hL₂ hα
    nlinarith only [h]
  have hPla := (add_le_add le_rfl hα').trans hSmall
  have hp₁ : Real.sqrt N*εp ≤ 1/512 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 10*α₁)).trans (hPla.trans (hScale.trans hc₆'))
  have hp₂ : α₁ ≤ 1/512 := by
    have h := (le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hε)).trans
      (hPla.trans (hScale.trans hc₆'))
    linarith only [h,hα]
  have hp₃ := mul_le_mul_of_nonneg_left hPla (sq_nonneg (S.L : ℝ))
  have hp₄ : (S.L : ℝ)^2*(c₆/(S.L : ℝ)^2) = c₆ :=
    by field_simp [(show (S.L : ℝ) ≠ 0 by exact_mod_cast S.Lpos.ne')]
  have hp := (hp₃.trans_eq hp₄).trans (hc₆s.trans (min_le_right _ _))
  have hCubic := retainedTripleSet_cubic_value_bound hG hCarrier Z V hBg hε hα hp₁ hp₂ hp hRM' A hA
  let P := piF1 hG (S.ef ⁻¹' Z)
  let Y := N0 (aC S) hG V A.val
  let Δ := hessLin (aC S) hG (aC_ne S) V A.val
  let Ht := retainedTripleSetLiftTranspose hG Z op
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hw := retainedLinearisingWeight_one (S := S) 0 le_rfl
  have hα₃ : α₁ ≤ 1/32 := hp₂.trans (by norm_num)
  have hSum' (c : Bp S) : (∑ y : Bp S, Real.exp (-((θ-0)*dB S y c))) ≤ Csum := by
    simpa only [sub_zero] using hSum c
  have hY := retainedTripleSet_value_transpose_bound hG hCarrier Z V op hBg hα₃ hRM hB hθ hCsum
    (mul_nonneg hC₀ (sq_nonneg n)) hOp hSum' (fun _ => 1) hw (P Y)
    ((retainedTripleSet_value_le (retainedTripleSetEnlargement Z) (fun _ => 1) (fun _ => one_pos) (-3) (P Y)).trans hCubic)
  rw [tripleSet_liftTranspose_compression] at hY
  have hΔ := retainedTripleSet_hessian_transpose_bound hG hCarrier Z V op hBg hε hα hα₃ hc₆ hc₆'
    hSmall hRM ((Nat.succ_le_of_lt S.Lpos).trans hRM') hB hθ le_rfl (by positivity : (0 : ℝ) ≤ δ₀/8)
    hCsum hOp hSum' (fun _ => 1) hw A
  change retainedTripleSetLayerOrderThreeNorm Z (fun _ => 1) (Ht (Y+Δ)) ≤ _
  rw [map_add]
  exact (tripleSet_layerOrderThreeNorm_add Z (fun _ => 1) (fun _ => zero_le_one) _ _).trans
    ((add_le_add hY hΔ).trans_eq (by rw [add_comm]))

end

end CoreLean.WalkLocal
