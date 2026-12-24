module

public import CoreLean.RetainedSupportedTripleApplication
public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.RetainedLandauOperatorsLayerWide
public import CoreLean.RetainedBasePairSetting

@[expose] public section

/-! Local plaquette and value data for the supported reference triple. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet BlockHolonomies
  LatticePaths SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The reference current at a tested bond uses the previous scale and
the six plaquettes in its physical stencil. -/
theorem retained_supported_reference_current_sample (hG : G.LieInput) (U : Cfg) (W : Set Fine)
    {α : ℝ} (hα : 0 ≤ α) (hRM : 4*S.L ≤ S.R*S.L^S.mM) (hField : RetainedBaseFieldBounds hG W U α)
    (i : Fin 4) (x : Fine) (hW : ∀ z : Fine, dist (S.ef z) (S.ef x) ≤ 2*a0 S → z ∈ W) :
    vectorBlockSpacing S x^3 * ‖current (aC S) hG U i x‖ ≤ (S.L : ℝ)^3*α := by
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j-1)
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hj' : j-1 ≤ S.k := (Nat.sub_le _ _).trans hj
  have hxj : S.ef x ∈ S.Ω j := S.ef_mem_sc x
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hP (ν : Fin 4) (y : Fine) (hy : y ∈ ({x,x-unit _ ν} : Finset Fine)) : PlaqIn W ν i y := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := current_stencil_in_ball x i ν hy
    exact ⟨hW _ h₀,hW _ h₁,hW _ h₂,hW _ h₃⟩
  have hsix : SupportCont.Six (PlaqIn W) i x := fun ν _ =>
    ⟨hP ν x (Finset.mem_insert_self _ _),hP ν (x-unit _ ν) (by simp)⟩
  have hLoc := current_stencil_in_previous_domain hRM hj hxj i i (y := x) (Finset.mem_insert_self _ _)
  have hzx := hP i x (Finset.mem_insert_self _ _)
  have hJ : ‖current (aC S) hG U i x‖ ≤ α/s^3 :=
    (hField (j-1) hj').2 i x ⟨hzx.1,S.mem_toDomSeq_Ω.mpr hLoc.1⟩
      ⟨hzx.2.2.1,S.mem_toDomSeq_Ω.mpr hLoc.2.2.1⟩ hsix
  have ha : vectorBlockSpacing S x ≤ (S.L : ℝ)*s := by
    have h := S.sp_mono (show j ≤ (j-1)+1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [vectorBlockSpacing,j,s,sp,mul_comm,a0] using h
  calc
    _ ≤ ((S.L : ℝ)*s)^3*(α/s^3) := mul_le_mul
      (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le ha 3) hJ (norm_nonneg _) (by positivity)
    _ = (S.L : ℝ)^3*α := by field_simp

/-- Pure-current data on the scale-dependent enlargement of the inner
support, with the physical magnitude on the tested bonds. -/
theorem retained_supported_reference_triple_data (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (W : Set Fine)
    {α β : ℝ} (hα : 0 ≤ α) (hRM : 4*S.L ≤ S.R*S.L^S.mM) (hField : RetainedBaseFieldBounds hG W U α)
    (hW : ∀ x : Fine, S.ef x ∈ retainedTripleSetEnlargement ΩD →
      ∀ z : Fine, dist (S.ef z) (S.ef x) ≤ 2*a0 S → z ∈ W) :
    RetainedTripleSetData (G := G) (retainedTripleSetEnlargement ΩD) U
      (0,0,current (aC S) hG U) β ((S.L : ℝ)^3*α) := by
  let Y := retainedTripleSetEnlargement ΩD
  let J := current (aC S) hG U
  let γ := (S.L : ℝ)^3*α
  have hγ : 0 ≤ γ := mul_nonneg (by positivity) hα
  have hJ (i : Fin 4) (x : Fine) : J i x ∈ G.lieC := by
    have h := supportCurrent_mem_lie hG Set.univ U hU i x
    rw [supportCurrent_univ S hG U] at h
    exact G.lie_subset_lieC h
  have hHolder {ι : Type} [Finite ι] : retainedTripleSetHolder Y U (fun _ => 1) β (-2) (0 : ι → Fine → Mat) ≤ γ :=
    ((retainedTripleSet_holder_le Y U (fun _ => 1) (fun _ => zero_lt_one) β (-2) _).trans_eq
      (retained_divergence_local_norm_zero U (fun _ => 1) (fun _ => zero_lt_one) β (-2))).trans hγ
  refine ⟨fun i j x _ => ⟨(G.lieCSubmodule hG).zero_mem,by simp⟩,fun _ _ => (G.lieCSubmodule hG).zero_mem,
    fun i x _ => hJ i x,?_,?_,?_⟩
  · exact hHolder
  · exact hHolder
  · apply Real.sSup_le _ hγ
    rintro t ⟨i,x,hx,rfl⟩
    simpa only [landauSiteWeight,one_mul,neg_neg,Real.rpow_ofNat] using
      retained_supported_reference_current_sample hG U W hα hRM hField i x (hW x hx)

/-- On the wide branch the real reference field itself is the
zero-perturbation representation on each of the determining cubes. -/
theorem retained_supported_reference_triple_background (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (W : Set Fine)
    (P : RetainedPropagatorCorollaryParameters S.L) (hM : P.size.m₁ ≤ S.mM)
    {α : ℝ} (hField : RetainedBaseFieldBounds hG W U α)
    (hW : ∀ x ∈ retainedTripleSetEnlargement ΩD, S.ef ⁻¹' retainedTripleSetCube x ⊆ W) :
    RetainedTripleSetBackground (G := G) ΩD U α 0 (¬ P.size.m₁ ≤ S.mM) := by
  intro x hx C
  refine ⟨U,0,fun i z _ => ⟨hU i z,(G.lieCSubmodule hG).zero_mem,?_⟩,
    fun hn => (hn hM).elim,?_,?_,?_⟩
  · rw [RelativeAverage.moveC_zero]
  · intro j hj i k y hy
    have h (a : Fine) (ha : a ∈ C ∩ S.toDomSeq.Ω j) : a ∈ W ∩ S.toDomSeq.Ω j := ⟨hW x hx ha.1,ha.2⟩
    exact (hField j hj).1 i k y ⟨h _ hy.1,h _ hy.2.1,h _ hy.2.2.1,h _ hy.2.2.2⟩
  · intro i z _
    simp only [Pi.zero_apply,norm_zero,mul_zero,le_refl]
  · intro i j z _
    simp [Ad]

/-- The bounded collar current in the divergence theorem gives the
triple bounds at the actual field current. -/
theorem retained_supported_triple_operator_bounds_of_collar_current (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (p : Forms)
    (hp : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U i x = p i x)
    {δ Bg θ Bd κ γb CT β γ CQ : ℝ} (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p δ Bg θ Bd κ γb CT 0 β γ CQ) :
    RetainedTripleSetOperatorBounds hG ΩD U (retainedSupportedTripleOperators hG ΩD U (current (aC S) hG U))
      β Bd (θ/2) := by
  let J := current (aC S) hG U
  obtain ⟨hW,_⟩ := retained_landau_wide_domain_conditions ΩD hΩ
  have hEq := retained_pair_operator_locality hG ΩD U U J p hW hm (by exact_mod_cast hRM) (fun _ _ _ => rfl) hp
  obtain ⟨_,_,_,_,_,hH,_,_,_,_,_,_,hG'⟩ := hEq
  have hTriple : retainedSupportedTripleOperators hG ΩD U J = retainedSupportedTripleOperators hG ΩD U p := by
    unfold retainedSupportedTripleOperators retainedBackgroundTripleOperators retainedLinearisingHpi
    rw [hH,hG']
  rw [show current (aC S) hG U = J from rfl,hTriple]
  exact retained_supported_triple_operator_bounds hG ΩD hΩ hRM U p hθ hBd hOps

/-- The base-setting neighbourhood contains all fine sites read by the
scale-dependent triple cubes and the corresponding current stencils. -/
theorem retained_supported_triple_neighbourhood (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (W : Set Fine) {m R₁ : ℕ} (hW : RetainedBaseNeighbourhood S m R₁ ΩD W)
    (hBudget : 12*(S.L : ℝ) ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m) :
    (∀ x ∈ retainedTripleSetEnlargement ΩD, S.ef ⁻¹' retainedTripleSetCube x ⊆ W) ∧
    ∀ x : Fine, S.ef x ∈ retainedTripleSetEnlargement ΩD →
      ∀ z : Fine, dist (S.ef z) (S.ef x) ≤ 2*a0 S → z ∈ W := by
  have hScale (y : Torus) :
      let j := S.toContSeq.D.scale y
      j ≤ S.k ∧ y ∈ S.Ω j ∧ y ∉ S.Ω (j+1) := by
    intro j
    obtain ⟨hj,hn⟩ := S.toContSeq.D.mem_scale y
    refine ⟨S.toContSeq.D.scale_le y,?_,?_⟩
    · simpa only [D_Ω] using hj
    · simpa only [D_Ω] using hn
  have hInside (x : Torus) (hx : x ∈ retainedTripleSetEnlargement ΩD) :
      S.ef ⁻¹' retainedTripleSetCube x ⊆ W := by
    intro z hz
    change dist (S.ef z) x ≤ 8*sp S.L S.k (S.toContSeq.D.scale x+1) at hz
    by_cases hxΩ : x ∈ ΩD
    · let j := S.toContSeq.D.scale x
      obtain ⟨hj,hxj,hxj'⟩ := hScale x
      have hz' : dist (S.ef z) x ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m*sp S.L S.k j := by
        change dist (S.ef z) x ≤ _ at hz
        rw [sp_succ] at hz
        have h := mul_le_mul_of_nonneg_right hBudget (Lattices.sp_pos (k := S.k) S.Lpos j).le
        have hPos : 0 ≤ (S.L : ℝ)*sp S.L S.k j :=
          mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos S.Lpos j).le
        linarith only [h,hz,hPos]
      exact hW j hj x hxj hxj' ⟨x,hxΩ,by
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 0).le⟩ z hz'
    have hZero : S.toContSeq.D.scale x = 0 := by
      by_contra hx0
      have hx1 := S.Ω_anti (Nat.one_le_iff_ne_zero.mpr hx0) (hScale x).2.1
      exact hxΩ (retained_nested_wide_margin ΩD hΩ x hx1 x (by
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 1).le))
    obtain ⟨y,hy,hxy⟩ := hx
    let j := S.toContSeq.D.scale y
    obtain ⟨hj,hyj,hyj'⟩ := hScale y
    change dist x y ≤ 4*sp S.L S.k (j+1) at hxy
    rw [hZero] at hz
    have hStep₀ : sp S.L S.k (0+1) ≤ sp S.L S.k (j+1) := S.sp_mono (by omega)
    have hdist := (dist_triangle (S.ef z) x y).trans
      (add_le_add (hz.trans (mul_le_mul_of_nonneg_left hStep₀ (by norm_num))) hxy)
    have hz' : dist (S.ef z) y ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m*sp S.L S.k j := by
      rw [sp_succ] at hdist
      have h := mul_le_mul_of_nonneg_right hBudget (Lattices.sp_pos (k := S.k) S.Lpos j).le
      linarith only [h,hdist]
    exact hW j hj y hyj hyj' ⟨y,hy,by
      rw [dist_self]
      exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 0).le⟩ z hz'
  refine ⟨hInside,?_⟩
  intro x hx z hz
  apply hInside _ hx
  change dist (S.ef z) (S.ef x) ≤ 8*sp S.L S.k (S.toContSeq.D.scale (S.ef x)+1)
  have hScale := S.sp_mono (Nat.zero_le (S.toContSeq.D.scale (S.ef x)+1))
  have h0 : a0 S = sp S.L S.k 0 := by simp [a0,sp]
  rw [← h0] at hScale
  have h := mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 2)
  exact (hz.trans h).trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8)
    (Lattices.sp_pos S.Lpos (S.toContSeq.D.scale (S.ef x)+1)).le)

/-- Select the regional triple constants before the normalized reference
and attach the actual collar current and neighbourhood at that reference. -/
theorem retained_supported_reference_triple_uniform (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {β θ B δ₀ : ℝ} (hθ : 0 < θ) (hB : 1 ≤ B) (hθδ : θ/2 ≤ δ₀/8) :
    ∃ a B' c₄ κ κ' a₅ C₇ : ℝ,
      0 < a ∧ B ≤ B' ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
      4*a₅ ≤ retainedLinearisingRadius L c₄ κ κ' B' ∧
    ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S)))
      (P : RetainedPropagatorCorollaryParameters S.L) (U : Config N (SequenceAverages.N0 S))
      (p : Form1 N (SequenceAverages.N0 S)) (m R₁ : ℕ) (θb ϱ α : ℝ),
      RetainedTripleSetGeometry ΩD P θb ϱ (θ/2) → P.size.m₁ ≤ S.mM →
      12*(S.L : ℝ) ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m →
      RetainedBaseNeighbourhood S m R₁ ΩD W →
      LatticeKappa.IsGField G U → 0 ≤ α → α ≤ a → RetainedBaseFieldBounds hG W U α →
      (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U i x = p i x) →
    ∀ {Bg κRef γb CT CQ : ℝ},
      let γ := (S.L : ℝ)^3*α
      RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p δ₀ Bg θ B κRef γb CT 0 β γ CQ →
      RetainedTripleSetOperatorBounds hG ΩD U
        (retainedSupportedTripleOperators hG ΩD U (current (aC S) hG U)) β B' (θ/2) ∧
      RetainedSupportedTripleAt hG ΩD U β B' (θ/2) γ c₄ κ κ' a₅ C₇ := by
  obtain ⟨cPair,cAvg,c₆,B',c₄,κ,κ',a₅,C₇,hcPair,hcAvg,hc₆,hBB',hc₄,hκ,hκ',ha₅,hC₇,hRad,hTriple⟩ :=
    retained_supported_triple_fixed_points hG hGc hconn L hL β (θ/2) B δ₀ (half_pos hθ) hB hθδ
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  let aAvg := cAvg/(L : ℝ)^2
  let a₆ := (c₆/(L : ℝ)^2)/Real.sqrt N
  let aγ := min 1 (1/C₇)/(L : ℝ)^3
  let a := min cPair (min aAvg (min a₆ aγ))
  have haγ : 0 < aγ := div_pos (lt_min zero_lt_one (div_pos zero_lt_one (zero_lt_one.trans_le hC₇)))
    (pow_pos hLp 3)
  have ha : 0 < a := lt_min hcPair (lt_min (by dsimp [aAvg]; positivity)
    (lt_min (by dsimp [a₆]; positivity) haγ))
  refine ⟨a,B',c₄,κ,κ',a₅,C₇,ha,hBB',hc₄,hκ,hκ',ha₅,hC₇,hRad,?_⟩
  intro T hTL hRM ΩD W P U p m R₁ θb ϱ α hGeo hM hBudget hW hU hα hαa hBase hp Bg κRef γb CT CQ γ hOps
  let J := current (aC T) hG U
  let Y := ΩD ∪ ⋃ x ∈ retainedTripleSetEnlargement ΩD, retainedTripleSetCube x
  have hCubeY (x) (hx : x ∈ retainedTripleSetEnlargement ΩD) : retainedTripleSetCube x ⊆ Y := by
    intro z hz
    exact Or.inr (Set.mem_iUnion.2 ⟨x,Set.mem_iUnion.2 ⟨hx,hz⟩⟩)
  obtain ⟨hCubeW,hStencil⟩ := retained_supported_triple_neighbourhood ΩD hGeo.1 W hW hBudget
  have hBg := retained_supported_reference_triple_background hG ΩD U hU W P hM hBase hCubeW
  have hData := retained_supported_reference_triple_data hG ΩD U hU W (β := β) hα hRM hBase hStencil
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM := (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 4)).trans hRM
  have hTrue := retained_supported_triple_operator_bounds_of_collar_current hG ΩD hGeo.1
    (retainedTripleSet_geometry_size ΩD P hGeo).1 hRM₂ U p hp hθ.le (zero_le_one.trans hB) hOps
  have hαAvg : (T.L : ℝ)^2*α ≤ cAvg := by
    rw [hTL,mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 (hαa.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα₆ : Real.sqrt N*α ≤ c₆/(T.L : ℝ)^2 := by
    rw [hTL,mul_comm]
    exact (le_div_iff₀ hNs).1 (hαa.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγC : γ ≤ min 1 (1/C₇) := by
    dsimp only [γ]
    rw [hTL,mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 3)).1 (hαa.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  exact hTriple T hTL ΩD Y P U θb ϱ α γ hGeo Set.subset_union_left hCubeY hα
    (hαa.trans (min_le_left _ _)) hαAvg hα₆ hγ hγC hBg hData hTrue

end

end CoreLean.RetainedVariational
