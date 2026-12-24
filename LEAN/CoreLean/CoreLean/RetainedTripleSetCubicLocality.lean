module

public import CoreLean.RetainedTripleSetCurvature
public import CoreLean.RetainedTripleSetLocality
public import CoreLean.RetainedContinuationIndependence
public import CoreLean.RetainedTripleSetRemainderJoint
public import CoreLean.RetainedPotentialGradient
public import CoreLean.RetainedPotential

@[expose] public section

/-! The cubic part of the triple potential reads only the prescribed region. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  SFBounds LatticePaths RetainedVariational PairConcrete BlockFormDirichlet MultiscaleAverages ConcretePairing
  Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

private theorem tripleSet_in_own_cube (x : Torus) : x ∈ retainedTripleSetCube x := by
  change dist x x ≤ _
  rw [dist_self]
  exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le

private theorem tripleSet_star_inside {Z : Set Torus} {i u v : Fin 4} {x y z : Fine}
    (hx : S.ef x ∈ Z) (hc : Contains u v y i x)
    (hz : z ∈ ({y,y+unit _ u,y+unit _ v,y+unit _ u+unit _ v} : Finset Fine)) :
    S.ef z ∈ retainedTripleSetEnlargement Z := by
  let j := S.toContSeq.D.scale (S.ef x) + 1
  have h := retainedTripleSet_star_dist hc hz
  have hSp : a0 S ≤ sp S.L S.k j := by
    simpa only [sp,pow_zero,one_mul,a0] using S.sp_mono (Nat.zero_le j)
  exact ⟨S.ef x,hx,h.trans (by linarith only [hSp,(a0_pos S).le])⟩

private theorem tripleSet_contains_of_link (i u v : Fin 4) (x y : Fine)
    (h : (i,x) ∈ supportPlaquetteLinks S u v y) : Contains u v y i x := by
  simp only [supportPlaquetteLinks,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  unfold Contains
  rcases h with ⟨hμ,hx⟩ | ⟨hμ,hx⟩ | ⟨hμ,hx⟩ | ⟨hμ,hx⟩
  · exact Or.inl ⟨hμ.symm,Or.inl hx.symm⟩
  · exact Or.inr ⟨hμ.symm,Or.inl hx.symm⟩
  · exact Or.inl ⟨hμ.symm,Or.inr hx.symm⟩
  · exact Or.inr ⟨hμ.symm,Or.inr hx.symm⟩

private theorem tripleSet_cubic_zero (hG : G.LieInput) (V : Cfg) : V0 (aC S) hG V 0 = 0 := by
  have h : expMul (aC S) (0 : Forms) V = V := by
    funext i x
    simp only [expMul,Pi.zero_apply,smul_zero,expU_zero,one_mul]
  simp only [V0,h,sub_self,pair1_zero_left,mul_zero,sub_zero]

/-- The actual cubic remainder on supported perturbations is independent
of the continuation of the pair outside (Y). -/
theorem retainedTripleSet_cubic_congr_on_enlargement (hG : G.LieInput) {Z : Set Torus}
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetEnlargement Z) i → V i x = V' i x)
    (A : retainedTripleFineSpace hG Z) :
    V0 (aC S) hG V A.val = V0 (aC S) hG V' A.val := by
  let Z' := retainedTripleSetEnlargement Z
  let D := S.ef ⁻¹' Z
  let D' := S.ef ⁻¹' Z'
  have hZ : Z ⊆ Z' := fun x hx => retainedTripleSet_mem_enlargement hx
    (by rw [dist_self]; exact (a0_pos S).le)
  have hPA : piF1 hG D A.val = A.val := congrArg Subtype.val (retainedTripleCompress_self hG Z A)
  have hP' : piF1 hG D' A.val = A.val := by
    have hNest := congrArg (fun P : Module.End ℂ Forms => P A.val)
      (piF1_nested hG (show D ⊆ D' from fun _ hx => hZ hx)).1
    change piF1 hG D' (piF1 hG D A.val) = piF1 hG D A.val at hNest
    rwa [hPA] at hNest
  have hBoundary (i : Fin 4) (x : Fine) (hx : (i,x) ∈ retainedContinuationBoundary Z') :
      A.val i x = (0 : Forms) i x := by
    obtain ⟨_,u,v,_,y,hLink,hOut⟩ := hx
    have hNot : x ∉ bondsOf D i := by
      intro hIn
      have hxZ : S.ef x ∈ Z := hIn.1
      have hc := tripleSet_contains_of_link i u v x y hLink
      exact hOut ⟨tripleSet_star_inside hxZ hc (by simp),tripleSet_star_inside hxZ hc (by simp),
        tripleSet_star_inside hxZ hc (by simp),tripleSet_star_inside hxZ hc (by simp)⟩
    rw [← hPA]
    change (bondsOf D i).indicator (fun z => piProj hG (A.val i z)) x = 0
    exact Set.indicator_of_notMem hNot (fun z => piProj hG (A.val i z))
  have h := retained_continuation_V0_boundary hG Z' V V' hV A.val 0 hP' (map_zero _) hBoundary
  rw [tripleSet_cubic_zero hG V,tripleSet_cubic_zero hG V',sub_self] at h
  exact sub_eq_zero.1 h

/-- The actual cubic remainder on supported perturbations is independent
of the continuation of the pair outside (Y). -/
theorem retainedTripleSet_cubic_congr (hG : G.LieInput) {Z Y : Set Torus}
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → V i x = V' i x)
    (A : retainedTripleFineSpace hG Z) :
    V0 (aC S) hG V A.val = V0 (aC S) hG V' A.val :=
  retainedTripleSet_cubic_congr_on_enlargement hG V V'
    (fun i x hx => hV i x
      ⟨hY (S.ef x) hx.1 (tripleSet_in_own_cube _),
        hY (S.ef (x+unit _ i)) hx.2 (tripleSet_in_own_cube _)⟩) A
private theorem tripleSet_pair_compress (hG : G.LieInput) (Z : Set Torus)
    (A : retainedTripleFineSpace hG Z) (B : Forms) :
    pair1 (aC S) A.val (retainedTripleCompress hG Z B).val = pair1 (aC S) A.val B := by
  let P := piF1 hG (S.ef ⁻¹' Z)
  change pairForm1 (aC S) A.val (P B) = pairForm1 (aC S) A.val B
  rw [← CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z)]
  have h : P A.val = A.val := congrArg Subtype.val (retainedTripleCompress_self hG Z A)
  rw [h]

private theorem tripleSet_pair_congr (hG : G.LieInput) (Z : Set Torus)
    (A : retainedTripleFineSpace hG Z) {B B' : Forms}
    (h : retainedTripleCompress hG Z B = retainedTripleCompress hG Z B') :
    pair1 (aC S) A.val B = pair1 (aC S) A.val B' := by
  rw [← tripleSet_pair_compress hG Z A B,← tripleSet_pair_compress hG Z A B',h]

/-- The entire potential on supported forms reads the pair on (Y) and
the compressed current. The linearising correction is used at the same
supported input. -/
theorem retainedTripleSet_potential_congr_of_parts (hG : G.LieInput) {Z : Set Torus}
    (V V' : Cfg)
    (hQuad : ∀ A B : Forms, retainedTripleSetQuadratic Z V A B = retainedTripleSetQuadratic Z V' A B)
    (hCubic : ∀ A : retainedTripleFineSpace hG Z, V0 (aC S) hG V A.val = V0 (aC S) hG V' A.val)
    (hHess : ∀ A : Forms, retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V A) =
      retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V' A))
    (J J' : Forms) (hJ : retainedTripleCompress hG Z J = retainedTripleCompress hG Z J')
    (op : RetainedTripleSetOperators hG Z)
    (A : retainedTripleFineSpace hG Z)
    (D D' : Forms → retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)
    (hD : D A.val = D' A.val) :
    retainedTripleSetPotential hG Z V J op D A.val = retainedTripleSetPotential hG Z V' J' op D' A.val := by
  let H (ν : retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ) :=
    op.H (piFun hG (retainedTripleSetRows Z) ν)
  let B := H (D A.val)
  let T := A-B
  have hQ := hQuad A.val A.val
  have hPot := hCubic T
  have hΔ := hHess B.val
  have hAΔ := tripleSet_pair_congr hG Z A hΔ
  have hBΔ := tripleSet_pair_congr hG Z B hΔ
  have hCurrent := tripleSet_pair_congr hG Z
    (H (D A.val - retainedTripleSetQuadratic Z V A.val A.val)) hJ
  unfold retainedTripleSetPotential Vpot
  dsimp only
  rw [← hD,← hQ]
  change -pair1 (aC S) (H (D A.val-retainedTripleSetQuadratic Z V A.val A.val)).val J -
      pair1 (aC S) A.val (hessLin (aC S) hG (aC_ne S) V B.val) +
      1/2 * pair1 (aC S) B.val (hessLin (aC S) hG (aC_ne S) V B.val) + V0 (aC S) hG V T.val =
    -pair1 (aC S) (H (D A.val-retainedTripleSetQuadratic Z V A.val A.val)).val J' -
      pair1 (aC S) A.val (hessLin (aC S) hG (aC_ne S) V' B.val) +
      1/2 * pair1 (aC S) B.val (hessLin (aC S) hG (aC_ne S) V' B.val) + V0 (aC S) hG V' T.val
  rw [hCurrent,hAΔ,hBΔ,hPot]

/-- The entire potential on supported forms reads the pair on (Y) and
the compressed current. The linearising correction is used at the same
supported input. -/
theorem retainedTripleSet_potential_congr (hG : G.LieInput) {Z Y : Set Torus}
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → V i x = V' i x)
    (J J' : Forms) (hJ : retainedTripleCompress hG Z J = retainedTripleCompress hG Z J')
    (op : RetainedTripleSetOperators hG Z)
    (A : retainedTripleFineSpace hG Z)
    (D D' : Forms → retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)
    (hD : D A.val = D' A.val) :
    retainedTripleSetPotential hG Z V J op D A.val = retainedTripleSetPotential hG Z V' J' op D' A.val :=
  retainedTripleSet_potential_congr_of_parts hG V V'
    (fun A B => (retainedTripleSet_averages_congr hn hRM hY V V' hV A).2 B)
    (retainedTripleSet_cubic_congr hG hY V V' hV)
    (retainedTripleSet_hessian_congr hG hY V V' hV) J J' hJ op A D D' hD
/-- The supported potential is analytic from the actual correction. -/
theorem retainedTripleSet_potential_analytic (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators hG Z)
    (D : Forms → retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)
    (A : lieForms (n := SequenceAverages.N0 S) hG) (hD : AnalyticAt ℂ D A.val) :
    AnalyticAt ℂ (fun B : lieForms (n := SequenceAverages.N0 S) hG =>
      retainedTripleSetPotential hG Z V J op D B.val) A := by
  let R : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ) :=
    LinearMap.pi fun c => LinearMap.proj c.val
  let Q := ((C2 S (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ =>
    LogM (W : Matrix (Fin N) (Fin N) ℂ)) V).compr₂ R).toContinuousBilinearMap
  have hI : AnalyticAt ℂ (fun B : lieForms (n := SequenceAverages.N0 S) hG => B.val) A :=
    (lieForms hG).subtypeL.analyticAt A
  have hQ : AnalyticAt ℂ (fun B : lieForms (n := SequenceAverages.N0 S) hG =>
      retainedTripleSetQuadratic Z V B.val B.val) A :=
    -- matching the composite with the quadratic coordinatewise; a bare `rfl` on the whole
    -- function times out in `whnf`
    ((Q.analyticAt_bilinear (A.val, A.val)).comp_of_eq (hI.prod hI) rfl).congr
      (Filter.Eventually.of_forall fun _ => funext fun _ => rfl)
  have hD' := hD.comp (f := fun B : lieForms (n := SequenceAverages.N0 S) hG => B.val) hI
  exact retainedPotential_Vpot_analytic_of_corrections hG V J (retainedTripleSetLift hG Z op) D _
    (hessLin (aC S) hG (aC_ne S) V) hD' (hD'.sub hQ)

/-- The trace gradient on supported fine forms is independent of the
continuation once the same physical corrections are used in a
neighbourhood within the supported space. -/
theorem retainedTripleSet_gradient_congr_of_potential (hG : G.LieInput) {Z : Set Torus}
    (V V' : Cfg) (J J' : Forms)
    (op : RetainedTripleSetOperators hG Z)
    (A : retainedTripleFineSpace hG Z)
    (D D' : Forms → retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)
    (hEq : ∀ᶠ B : retainedTripleFineSpace hG Z in 𝓝 A,
      retainedTripleSetPotential hG Z V J op D B.val = retainedTripleSetPotential hG Z V' J' op D' B.val)
    (hAn : AnalyticAt ℂ D A.val) (hAn' : AnalyticAt ℂ D' A.val) :
    retainedTripleSetGradient hG Z V J op D A = retainedTripleSetGradient hG Z V' J' op D' A := by
  let U := retainedTripleFineSpace hG Z
  let P := piF1 hG (S.ef ⁻¹' Z)
  let a := retainedLieProjection hG A.val
  let f (B : lieForms (n := SequenceAverages.N0 S) hG) :=
    retainedTripleSetPotential hG Z V J op D B.val
  let f' (B : lieForms (n := SequenceAverages.N0 S) hG) :=
    retainedTripleSetPotential hG Z V' J' op D' B.val
  let g := retainedPotentialGradient hG f a
  let g' := retainedPotentialGradient hG f' a
  have ha : a.val = A.val :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨A.val,retainedTripleFineSpace_mem_lie hG Z A⟩)
  have hF : AnalyticAt ℂ f a :=
    retainedTripleSet_potential_analytic hG Z V J op D a (by rwa [ha])
  have hF' : AnalyticAt ℂ f' a :=
    retainedTripleSet_potential_analytic hG Z V' J' op D' a (by rwa [ha])
  apply Subtype.ext
  change P g = P g'
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro W
  let B := retainedTripleCompress hG Z W
  let b : lieForms (n := SequenceAverages.N0 S) hG := ⟨B.val,retainedTripleFineSpace_mem_lie hG Z B⟩
  have hMap : Tendsto (fun t : ℂ => A+t•B) (𝓝 0) (𝓝 A) := by
    have hC : Continuous (fun t : ℂ => A + t • B) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using (hC.continuousAt (x := (0 : ℂ))).tendsto
  have hRay : (fun t : ℂ => f (a+t•b)) =ᶠ[𝓝 0] fun t => f' (a+t•b) := by
    filter_upwards [hMap.eventually hEq] with t ht
    change f (a+t•b) = f' (a+t•b)
    dsimp only [f,f']
    change retainedTripleSetPotential hG Z V J op D (a.val+t•b.val) =
      retainedTripleSetPotential hG Z V' J' op D' (a.val+t•b.val)
    rwa [ha]
  have hG₀ := retainedPotentialGradient_direction hG hF b
  have hG₁ := retainedPotentialGradient_direction hG hF' b
  have hPair := hRay.deriv_eq
  rw [hG₀.deriv,hG₁.deriv] at hPair
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z),CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z)]
  rw [pairForm1_symm (aC S) g,pairForm1_symm (aC S) g']
  exact hPair

/-- The trace gradient on supported fine forms is independent of the
continuation once the same physical corrections are used in a
neighbourhood within the supported space. -/
theorem retainedTripleSet_gradient_congr (hG : G.LieInput) {Z Y : Set Torus}
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → V i x = V' i x)
    (J J' : Forms) (hJ : retainedTripleCompress hG Z J = retainedTripleCompress hG Z J')
    (op : RetainedTripleSetOperators hG Z)
    (A : retainedTripleFineSpace hG Z)
    (D D' : Forms → retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)
    (hD : ∀ᶠ B in 𝓝 A, D B.val = D' B.val)
    (hAn : AnalyticAt ℂ D A.val) (hAn' : AnalyticAt ℂ D' A.val) :
    retainedTripleSetGradient hG Z V J op D A = retainedTripleSetGradient hG Z V' J' op D' A :=
  retainedTripleSet_gradient_congr_of_potential hG V V' J J' op A D D'
    (hD.mono fun B hB => retainedTripleSet_potential_congr hG hn hRM hY V V' hV J J' hJ op B D D' hB) hAn hAn'
end

end CoreLean.WalkLocal
