module

public import CoreLean.RetainedTripleSetStatement
public import CoreLean.RetainedTripleHessianSources
public import CoreLean.RetainedSupportGeometry

@[expose] public section

/-! Fine stencils and the exact supported divergence form of the triple Hessian. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  RetainedVariational BlockHolonomies LatticePaths SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

private theorem retainedTripleSet_fine_spacing_le (x : Torus) :
    a0 S ≤ sp S.L S.k (S.toContSeq.D.scale x + 1) := by
  simpa only [sp,pow_zero,one_mul,a0] using S.sp_mono (Nat.zero_le (S.toContSeq.D.scale x+1))

/-- The enlargement contains the support and every one-step fine neighbour of it. -/
theorem retainedTripleSet_mem_enlargement {Z : Set Torus} {x y : Torus}
    (hx : x ∈ Z) (h : dist y x ≤ a0 S) : y ∈ retainedTripleSetEnlargement Z := by
  refine ⟨x,hx,h.trans ?_⟩
  have ha := retainedTripleSet_fine_spacing_le x
  have hpos := Lattices.sp_pos (k := S.k) S.Lpos (S.toContSeq.D.scale x+1)
  linarith only [ha,hpos]

/-- The physical first-difference link at an enlarged site lies in its cube. -/
theorem retainedTripleSet_link_in_cube (i : Fin 4) (x : Fine) :
    x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube (S.ef x)) i := by
  constructor
  · change dist (S.ef x) (S.ef x) ≤ _
    rw [dist_self]
    exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le
  · change dist (S.ef (x + unit _ i)) (S.ef x) ≤ _
    apply (support_neighbor_dist S x i).trans
    have ha := retainedTripleSet_fine_spacing_le (S.ef x)
    have hp := Lattices.sp_pos (k := S.k) S.Lpos (S.toContSeq.D.scale (S.ef x)+1)
    linarith only [ha,hp]

theorem retainedTripleSet_supported_zero (hG : G.LieInput) (Z : Set Torus)
    (A : retainedTripleFineSpace hG Z) (i : Fin 4) (x : Fine) (hx : S.ef x ∉ Z) :
    A.val i x = 0 := by
  obtain ⟨f,hf⟩ := A.property
  rw [← hf]
  change (bondsOf (S.ef ⁻¹' Z) i).indicator (fun y => piProj hG (f i y)) x = 0
  exact Set.indicator_of_notMem (show x ∉ bondsOf (S.ef ⁻¹' Z) i from fun h => hx h.1) _

private theorem retainedTripleSet_curl_zero (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (A : retainedTripleFineSpace hG Z) {x : Fine} (hx : S.ef x ∉ retainedTripleSetEnlargement Z)
    (i j : Fin 4) : D1 (aC S) V A.val i j x = 0 := by
  have hx₀ : S.ef x ∉ Z := fun h => hx (retainedTripleSet_mem_enlargement h
    (by rw [dist_self]; exact (a0_pos S).le))
  have hnext (k : Fin 4) : S.ef (x + unit _ k) ∉ Z := fun h =>
    hx (retainedTripleSet_mem_enlargement h (by rw [dist_comm]; exact support_neighbor_dist S x k))
  simp only [D1,Dfw,retainedTripleSet_supported_zero hG Z A _ _ hx₀,
    retainedTripleSet_supported_zero hG Z A _ _ (hnext _),Ad,mul_zero,zero_mul,sub_zero,smul_zero,sub_self]

omit [NeZero N] in
private theorem retainedTripleSet_moveC_mem (hCarrier : G.carrier ≤ G.complexified)
    {Z : Set Torus} {V : Cfg} {εp α₁ : ℝ} {trivial : Prop}
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    {x : Fine} (hx : S.ef x ∈ retainedTripleSetEnlargement Z) (i : Fin 4) :
    V i x ∈ G.complexified := by
  obtain ⟨U,X,hUX,_,_,_,_⟩ := hV (S.ef x) hx
  obtain ⟨hU,hX,hEq⟩ := hUX i x (retainedTripleSet_link_in_cube i x)
  rw [hEq]
  exact G.complexified.mul_mem (Subgroup.subset_closure ⟨X i x,hX,rfl⟩) (hCarrier hU)

/-- The canonical Hessian sources are supported in the enlarged set
and give the compressed Hessian for the actual pair. -/
theorem retainedTripleSet_hessian_sources_spec (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) {εp α₁ : ℝ} {trivial : Prop}
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (A : retainedTripleFineSpace hG Z) :
    let s := retainedTripleHessianSources hG Z V A.val
    RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) s ∧
      retainedTripleCompress hG Z (retainedTripleSource V s) =
        retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V A.val) := by
  intro s
  let curl := D1 (aC S) V A.val
  let p := hessOp' (aC S) hG V A.val
  let P := retainedTripleCompress hG Z
  have hLie := retainedTripleFineSpace_mem_lie hG Z A
  have hK : ∀ i j x, curl i j x ∈ G.lieC := by
    intro i j x
    by_cases hx : S.ef x ∈ retainedTripleSetEnlargement Z
    · have hD (μ ν : Fin 4) :
          Dfw (aC S) V μ (A.val ν) x ∈ G.lieC :=
        (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
          (G.Ad_mem_lieC hG (retainedTripleSet_moveC_mem hCarrier hV hx μ)
            (hLie ν (x + unit _ μ))) (hLie ν x))
      exact (G.lieCSubmodule hG).sub_mem (hD i j) (hD j i)
    · change D1 (aC S) V A.val i j x ∈ G.lieC
      rw [retainedTripleSet_curl_zero hG Z V A hx i j]
      exact (G.lieCSubmodule hG).zero_mem
  refine ⟨⟨⟨hK,fun i j x => congrFun (D1_antisymm (aC S) V A.val j i) x,
    fun _ => (G.lieCSubmodule hG).zero_mem,QLieC.piF1_mem hG (S.ef ⁻¹' Z) p⟩,?_⟩,?_⟩
  · intro x hx
    refine ⟨fun i j => retainedTripleSet_curl_zero hG Z V A hx i j,rfl,fun i => ?_⟩
    refine retainedTripleSet_supported_zero hG Z (P p) i x fun h => hx ?_
    exact retainedTripleSet_mem_enlargement h (by rw [dist_self]; exact (a0_pos S).le)
  · change P (Ds2 (aC S) V curl + D0 (aC S) V 0 + (P p).val) =
      P (Ds2 (aC S) V curl + p)
    rw [show D0 (aC S) V 0 = 0 from map_zero (D0L (aC S) V),add_zero,map_add,map_add,
      retainedTripleCompress_self]

end

end CoreLean.WalkLocal
