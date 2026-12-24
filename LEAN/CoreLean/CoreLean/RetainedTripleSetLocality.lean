module

public import CoreLean.RetainedTripleSetHessian
public import CoreLean.SFLocalityOps
public import CoreLean.BlockFormBumpCube
public import CoreLean.LayerBonds
public import CoreLean.SmallPlaquettes

@[expose] public section

/-! The Hessian and divergence current read only the pair on its prescribed set. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  RetainedVariational BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds SmallFieldBlocks
  BlockHolonomies LatticePaths
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

private theorem tripleSet_near_dist {x y : Fine} (h : Blocks.dinf x y ≤ 1) :
    dist (S.ef x) (S.ef y) ≤ a0 S := by
  rw [dist_eq_norm,norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (Blocks.dinf x y : ℝ) ≤ 1)
    (a0_pos S).le).trans_eq (one_mul _)

theorem retainedTripleSet_near_enlargement {Z : Set Torus} {x : Fine}
    (hx : x ∈ nearD S (S.ef ⁻¹' Z)) : S.ef x ∈ retainedTripleSetEnlargement Z := by
  obtain ⟨y,hy,hxy⟩ := hx
  exact retainedTripleSet_mem_enlargement hy (tripleSet_near_dist hxy)

/-- Every fine link read on the one-site collar of the support lies in
a cube specified by the pair-on-a-set hypothesis. -/
theorem retainedTripleSet_near_bond {Z Y : Set Torus}
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    {x : Fine} (hx : x ∈ nearD S (S.ef ⁻¹' Z)) (i : Fin 4) :
    x ∈ bondsOf (S.ef ⁻¹' Y) i := by
  obtain ⟨y,hy,hxy⟩ := hx
  have h := tripleSet_near_dist hxy
  have hy' := retainedTripleSet_mem_enlargement hy (show dist (S.ef y) (S.ef y) ≤ a0 S by
    rw [dist_self]; exact (a0_pos S).le)
  have hScale : a0 S ≤ sp S.L S.k (S.toContSeq.D.scale (S.ef y)+1) := by
    simpa only [sp,pow_zero,one_mul,a0] using S.sp_mono (Nat.zero_le (S.toContSeq.D.scale (S.ef y)+1))
  have hDist : dist (S.ef (x+unit _ i)) (S.ef y) ≤ a0 S + a0 S :=
    (dist_triangle _ (S.ef x) _).trans (add_le_add (support_neighbor_dist S x i) h)
  exact ⟨hY _ hy' (by
    change dist (S.ef x) (S.ef y) ≤ _
    linarith only [h,hScale,(a0_pos S).le]),
    hY _ hy' (by
      change dist (S.ef (x+unit _ i)) (S.ef y) ≤ _
      linarith only [hDist,hScale,(a0_pos S).le])⟩

/-- The physical compressed Hessian depends only on the pair on (Y). -/
theorem retainedTripleSet_hessian_congr (hG : G.LieInput) {Z Y : Set Torus}
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → V i x = V' i x)
    (A : Forms) :
    retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V A) =
      retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V' A) :=
  Subtype.ext (SFBounds.hess_local (S := S) hG
    (fun i x hx => hV i x (retainedTripleSet_near_bond hY hx i)) (aC S) (aC_ne S) A)

omit [NeZero N] in
/-- The compressed second entry reads only the configuration in (Y)
and the divergence data in the enlarged set. -/
theorem retainedTripleSet_current_congr_near (hG : G.LieInput) {Z : Set Torus}
    (V V' : Cfg) (hV : ∀ i x, x ∈ nearD S (S.ef ⁻¹' Z) → V i x = V' i x)
    (s s' : Source)
    (hK : ∀ i j x, S.ef x ∈ retainedTripleSetEnlargement Z → s.1 i j x = s'.1 i j x)
    (hψ : ∀ x, S.ef x ∈ retainedTripleSetEnlargement Z → s.2.1 x = s'.2.1 x)
    (hp : ∀ i x, S.ef x ∈ retainedTripleSetEnlargement Z → s.2.2 i x = s'.2.2 i x) :
    retainedTripleCompress hG Z (retainedTripleSource V s) =
      retainedTripleCompress hG Z (retainedTripleSource V' s') := by
  let D := S.ef ⁻¹' Z
  let J := retainedTripleSource V s
  let J' := retainedTripleSource V' s'
  apply Subtype.ext
  change piF1 hG D J = piF1 hG D J'
  funext i x
  change (bondsOf D i).indicator (fun y => piProj hG (J i y)) x =
    (bondsOf D i).indicator (fun y => piProj hG (J' i y)) x
  by_cases hx : x ∈ bondsOf D i
  · have hx' : x ∈ nearD S D := mem_nearD_of_mem hx.1
    have hPlus : x + unit _ i ∈ nearD S D := mem_nearD_of_mem hx.2
    have hMinus (j : Fin 4) : x-unit _ j ∈ nearD S D := ⟨x,hx.1,dinf_sub_unit x j⟩
    have hReg := retainedTripleSet_near_enlargement hx'
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    apply congrArg (piProj hG)
    change Ds2 (aC S) V s.1 i x + D0 (aC S) V s.2.1 i x + s.2.2 i x =
      Ds2 (aC S) V' s'.1 i x + D0 (aC S) V' s'.2.1 i x + s'.2.2 i x
    have hDs : Ds2 (aC S) V s.1 i x = Ds2 (aC S) V' s'.1 i x := by
      unfold Ds2
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≠ i
      · simp only [ite_eq_left hj,Dbw,Config.val,Bool.false_eq_true,ite_false,
          hV j _ (hMinus j),
          hK j i _ (retainedTripleSet_near_enlargement (hMinus j)),hK j i _ hReg]
      · rw [ite_eq_right hj,ite_eq_right hj]
    have hD : D0 (aC S) V s.2.1 i x = D0 (aC S) V' s'.2.1 i x := by
      simp only [D0,Dfw,hV i x hx',
        hψ _ (retainedTripleSet_near_enlargement hPlus),hψ _ hReg]
    rw [hDs,hD,hp i x hReg]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]

omit [NeZero N] in
/-- The compressed second entry reads only the configuration in (Y)
and the divergence data in the enlarged set. -/
theorem retainedTripleSet_current_congr (hG : G.LieInput) {Z Y : Set Torus}
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → V i x = V' i x)
    (s s' : Source)
    (hK : ∀ i j x, S.ef x ∈ retainedTripleSetEnlargement Z → s.1 i j x = s'.1 i j x)
    (hψ : ∀ x, S.ef x ∈ retainedTripleSetEnlargement Z → s.2.1 x = s'.2.1 x)
    (hp : ∀ i x, S.ef x ∈ retainedTripleSetEnlargement Z → s.2.2 i x = s'.2.2 i x) :
    retainedTripleCompress hG Z (retainedTripleSource V s) =
      retainedTripleCompress hG Z (retainedTripleSource V' s') :=
  retainedTripleSet_current_congr_near hG V V'
    (fun i x hx => hV i x (retainedTripleSet_near_bond hY hx i)) s s' hK hψ hp
/-- The entire averaging row read from a first endpoint in (Z) lies
in the enlargement and in the local cube of that endpoint. -/
theorem retainedTripleSet_row_box {Z : Set Torus} (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (c : retainedTripleSetRows Z) {z : Fine} (hz : z ∈ rowBox S c.val) :
    S.ef z ∈ retainedTripleSetEnlargement Z ∧
      S.ef z ∈ retainedTripleSetCube c.val.val.2.1 := by
  let x := c.val.val.2.1
  let j := S.toContSeq.D.scale x
  have hx : x ∈ Z := c.property
  have hFirst : dist x (center S c.val) ≤ c.val.ac := by
    unfold center
    split_ifs
    · change dist x x ≤ c.val.ac
      rw [dist_self]
      exact c.val.ac_pos.le
    · exact S.dist_bend c.val.scale x c.val.val.2.2
  have hxPrev : x ∈ S.Ω (c.val.scale-1) :=
    S.layer_bonds_i_two hRM c.val.property.1 (center_mem_layer S c.val)
      (hFirst.trans (show c.val.ac ≤ 3/2 * c.val.ac by linarith only [c.val.ac_pos]))
  have hxOut : x ∉ S.Ω (j+1) := by
    have h := (S.toContSeq.D.mem_scale x).2
    change x ∉ S.toContSeq.Ω (j+1) at h
    rwa [S.toContSeq_Ω] at h
  have hsc : c.val.scale ≤ j+1 := by
    by_contra! h
    exact hxOut (S.Ω_anti (show j+1 ≤ c.val.scale-1 by omega) hxPrev)
  have hSpacing : c.val.ac ≤ sp S.L S.k (j+1) := S.sp_mono hsc
  have hOther : dist (center S c.val) x ≤ c.val.ac := by rwa [dist_comm]
  have hDist := (dist_triangle (S.ef z) (center S c.val) x).trans
    (add_le_add (rowBox_dist S c.val hz) hOther)
  refine ⟨⟨x,hx,?_⟩,?_⟩
  · change dist (S.ef z) x ≤ 4*sp S.L S.k (j+1)
    linarith only [hDist,hSpacing,c.val.ac_pos]
  · change dist (S.ef z) x ≤ 8*sp S.L S.k (j+1)
    linarith only [hDist,hSpacing,c.val.ac_pos]

/-- The real cube condition supplies the actual fine points of the
relative averaging recursion, including where its local plaquettes are read. -/
theorem retainedTripleSet_row_region {Z Y : Set Torus}
    (hRM : 4 * S.L ≤ S.R * S.L^S.mM)
    (hY : ∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y)
    (c : retainedTripleSetRows Z) (z : Fin 4 → ℤ)
    (hz : RelativeAverage.Rg (hS S) c.val.scale c.val.val.2.2 0 z) :
    let x := initialFine S c.val + fun i => (z i : ZMod (SequenceAverages.N0 S))
    x ∈ S.toDomSeq.Ω (c.val.scale-1) ∧ S.ef x ∈ Y := by
  intro x
  have hIndex := rowIndex_mem S c.val
  have hx : x ∈ rowBox S c.val := Xc_subset_rowBox S c.val (region_Xc S hIndex z hz)
  have hRM' : 2 * S.L ≤ S.R*S.L^S.mM :=
    (Nat.mul_le_mul_right S.L (show 2 ≤ 4 by decide)).trans hRM
  have hBox := retainedTripleSet_row_box hRM' c hx
  let y := c.val.val.2.1
  have hy : y ∈ retainedTripleSetEnlargement Z :=
    retainedTripleSet_mem_enlargement c.property (by rw [dist_self]; exact (a0_pos S).le)
  exact ⟨S.mem_toDomSeq_Ω.mpr (rowBox_mem_prev S hRM c.val hx),hY y hy hBox.2⟩

/-- Each actual row has a compatible reference and Lie-valued variation
with scaled plaquette and bond bounds throughout its averaging box. -/
theorem retainedTripleSet_row_reference {Z : Set Torus}
    (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) {εp α₁ : ℝ} {trivial : Prop}
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (c : retainedTripleSetRows Z) :
    let D := rowBox S c.val
    ∃ (U : Cfg) (X : Forms),
      (∀ i z, U i z ∈ G.carrier) ∧ (∀ i z, X i z ∈ G.lieC) ∧
      (∀ i z, z ∈ bondsOf D i → V i z = AverageHolo.moveC U X i z) ∧
      (∀ j ≤ S.k, PlaqBoundHS U (D ∩ S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) ∧
      ∀ j i z, z ∈ bondsOf D i → z ∈ S.toDomSeq.Ω j →
        (S.L : ℝ)^j * ‖X i z‖ ≤ α₁ := by
  intro D
  let x := c.val.val.2.1
  have hx : x ∈ retainedTripleSetEnlargement Z :=
    retainedTripleSet_mem_enlargement c.property (by rw [dist_self]; exact (a0_pos S).le)
  obtain ⟨U,X,hUX,_,hP,hVal,_⟩ := hV x hx
  let C := S.ef ⁻¹' retainedTripleSetCube x
  have hSub : D ⊆ C := fun _ hz => (retainedTripleSet_row_box hRM c hz).2
  let U' : Cfg := fun i z => if z ∈ bondsOf D i then U i z else 1
  let X' : Forms := fun i z => if z ∈ bondsOf D i then X i z else 0
  have hBond (i : Fin 4) (z : Fine) (hz : z ∈ bondsOf D i) : z ∈ bondsOf C i :=
    ⟨hSub hz.1,hSub hz.2⟩
  refine ⟨U',X',?_,?_,?_,?_,?_⟩
  · intro i z
    by_cases hz : z ∈ bondsOf D i
    · simpa only [U',ite_eq_left hz] using (hUX i z (hBond i z hz)).1
    · simp only [U',ite_eq_right hz,Subgroup.one_mem]
  · intro i z
    by_cases hz : z ∈ bondsOf D i
    · simpa only [X',ite_eq_left hz] using (hUX i z (hBond i z hz)).2.1
    · simpa only [X',ite_eq_right hz] using GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · intro i z hz
    have hU : U' i z = U i z := ite_eq_left hz
    have hX : X' i z = X i z := ite_eq_left hz
    change V i z = expU (Complex.I • X' i z) * U' i z
    rw [hU,hX]
    exact (hUX i z (hBond i z hz)).2.2
  · intro j hj i k z hz
    obtain ⟨⟨h₀,hj₀⟩,⟨h₁,hj₁⟩,⟨h₂,hj₂⟩,⟨h₃,hj₃⟩⟩ := hz
    have hu₀ : U' i z = U i z := ite_eq_left (show z ∈ bondsOf D i from ⟨h₀,h₁⟩)
    have hu₁ : U' k (z+unit _ i) = U k (z+unit _ i) :=
      ite_eq_left (show z+unit _ i ∈ bondsOf D k from ⟨h₁,h₃⟩)
    have hu₂ : U' i (z+unit _ k) = U i (z+unit _ k) :=
      ite_eq_left (show z+unit _ k ∈ bondsOf D i from
        ⟨h₂,by simpa only [add_right_comm z] using h₃⟩)
    have hu₃ : U' k z = U k z := ite_eq_left (show z ∈ bondsOf D k from ⟨h₀,h₂⟩)
    rw [SmallPlaquettes.plaq_congr U' U i k z hu₀ hu₁ hu₂ hu₃]
    exact hP j hj i k z ⟨⟨hSub h₀,hj₀⟩,⟨hSub h₁,hj₁⟩,⟨hSub h₂,hj₂⟩,⟨hSub h₃,hj₃⟩⟩
  · intro j i z hz hj
    rw [show X' i z = X i z from ite_eq_left hz]
    apply (mul_le_mul_of_nonneg_right _ (norm_nonneg _)).trans (hVal i z (hBond i z hz))
    exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) ((S.toDomSeq.mem_iff z j).1 hj)

end

end CoreLean.WalkLocal
