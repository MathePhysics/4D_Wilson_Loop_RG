import CoreLean.RetainedPlaquetteFields
import CoreLean.RetainedSupportContinuation

/-! Reblocking and inherited prefix bounds for the plaquette-field setting. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators Blocks SFBounds WalkLocal
  RetainedGauge LatticePaths BlockFormDirichlet PairConcrete BlockHolonomies
  RetainedStraddlingRegularity RetainedRegionalRegularAverages
open MultiscaleAverages (up)
open RelativeAverage (Rg)
open RetainedAxialSmallness (twoBlocks)
open RetainedInteriorStraddling (LocalGaugeField)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "RM[" T "]" => ((SeqDom.R T * SeqDom.L T ^ SeqDom.mM T : ℕ) : ℝ)
local notation "Level[" T "," j "]" =>
  Site (MultiscaleAverages.nn (hS T) (SeqDom.mT T) (SeqDom.k T) j)

omit [NeZero N] in
/-- A wide Dirichlet domain remains wide on every truncated sequence. -/
theorem plaquette_wide_truncate (S : SeqDom) (ΩD : Set Torus[S]) (H : S.IsWide ΩD) (m : ℕ) :
    (S.truncate m).IsWide ΩD := by
  rcases H with h | h
  · exact Or.inl h
  · right
    rintro z ⟨y,hy,hDist⟩
    exact h z ⟨y,RetainedInteriorAveragesTruncation.trunc_subset S m 1 hy,hDist⟩

/-- Reblocking preserves the physical separation product. -/
theorem retained_plaquette_reblock_product (S : SeqDom) {m : ℕ}
    (hm : m ≤ S.mM) (hCells : RetainedBaseCells S m) :
    let T := retainedBaseReblock S m hm hCells
    T.R * T.L^T.mM = S.R*S.L^S.mM := by
  intro T
  change (S.R*S.L^(S.mM-m))*S.L^m = S.R*S.L^S.mM
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hm]

omit [NeZero N] in
/-- The given layer bounds the radius of the neighbourhood around a
site, even when that site also lies in successively finer domains. -/
theorem retained_plaquette_neighbourhood_at_scale (S : SeqDom) (m₁ R₁ : ℕ)
    (ΩD : Set Torus[S]) (Z : Set Fine[S])
    (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z) {j : ℕ} (hj : j ≤ S.k)
    {y : Torus[S]} (hy : y ∈ S.Ω j) (hΩ : ∃ v ∈ ΩD, dist y v ≤ 4 * sp S.L S.k 0)
    {x : Fine[S]} (hx : dist (S.ef x) y ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m₁ * sp S.L S.k j) :
    x ∈ Z := by
  classical
  let j' := Nat.findGreatest (fun k => y ∈ S.Ω k) S.k
  have hj' : j ≤ j' := Nat.le_findGreatest (P := fun k => y ∈ S.Ω k) hj hy
  have hjk : j' ≤ S.k := Nat.findGreatest_le _
  have hyj' : y ∈ S.Ω j' := Nat.findGreatest_spec (P := fun k => y ∈ S.Ω k) hj hy
  have hyNot : y ∉ S.Ω (j'+1) := by
    intro hyS
    by_cases hs : j'+1 ≤ S.k
    · have h := Nat.le_findGreatest (P := fun k => y ∈ S.Ω k) hs hyS
      change j'+1 ≤ j' at h
      omega
    · rw [S.Ω_top _ (Nat.lt_of_not_ge hs)] at hyS
      exact hyS
  have hmono := S.sp_mono hj'
  have hcoef : 0 ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m₁ := by positivity
  exact hZ j' hjk y hyj' hyNot hΩ x (hx.trans (mul_le_mul_of_nonneg_left hmono hcoef))

omit [NeZero N] in
/-- The prefix terminal layer can only read larger original spacings,
so the original base neighbourhood covers its prescribed balls. -/
theorem retained_plaquette_neighbourhood_truncate (S : SeqDom) (m₁ R₁ m : ℕ)
    (ΩD : Set Torus[S]) (Z : Set Fine[S])
    (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z) :
    RetainedBaseNeighbourhood (S.truncate m) m₁ R₁ ΩD Z := by
  intro j hj y hy _ hΩ x hx
  have hjm : j ≤ m := by
    by_contra! h
    rw [S.truncate_Ω_of_lt h] at hy
    exact hy
  have hyΩ : y ∈ S.Ω j := by rwa [S.truncate_Ω_of_le hjm] at hy
  exact retained_plaquette_neighbourhood_at_scale S m₁ R₁ ΩD Z hZ hj hyΩ hΩ hx

omit [NeZero N] in
/-- A ball of radius twenty layer spacings centred on the support lies
within the neighbourhood used for the continued coefficients. -/
theorem retained_plaquette_neighbourhood_ball (S : SeqDom) (m₁ R₁ : ℕ)
    (ΩD : Set Torus[S]) (Z : Set Fine[S])
    (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z) {j : ℕ} (hj : j ≤ S.k)
    {y : Torus[S]} (hy : y ∈ S.Ω j) (hyD : y ∈ ΩD) {x : Fine[S]}
    (hx : dist (S.ef x) y ≤ 20 * sp S.L S.k j) : x ∈ Z := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCoef : (20 : ℝ) ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m₁ :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have hNear : dist y y ≤ 4 * sp S.L S.k 0 := by
    rw [dist_self]
    exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 0).le
  exact retained_plaquette_neighbourhood_at_scale S m₁ R₁ ΩD Z hZ hj hy ⟨y,hyD,hNear⟩
    (hx.trans (mul_le_mul_of_nonneg_right hCoef (Lattices.sp_pos S.Lpos j).le))

omit [NeZero N] in
/-- The base neighbourhood contains the fine sites of the Dirichlet domain. -/
theorem retained_plaquette_neighbourhood_contains_support (S : SeqDom) (m₁ R₁ : ℕ)
    (ΩD : Set Torus[S]) (Z : Set Fine[S]) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z) :
    S.ef ⁻¹' ΩD ⊆ Z := by
  intro x hx
  have hΩ : S.ef x ∈ S.Ω 0 := by rw [S.Ω_zero]; exact Set.mem_univ _
  exact retained_plaquette_neighbourhood_ball S m₁ R₁ ΩD Z hZ (Nat.zero_le _) hΩ hx
    (by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 0).le)

omit [NeZero N] in
/-- The same plaquette and bond bounds apply on each prefix. -/
theorem retained_plaquette_base_bounds_truncate (S : SeqDom) (hG : G.LieInput)
    (Z : Set Fine[S]) (U : Cfg[S]) (α : ℝ) (m : ℕ)
    (h : RetainedBaseFieldBounds (S := S) hG Z U α) :
    RetainedBaseFieldBounds (S := S.truncate m) hG Z U α := by
  intro j hj
  obtain ⟨hP,hJ⟩ := h j hj
  have hsub : Z ∩ (S.truncate m).toDomSeq.Ω j ⊆ Z ∩ S.toDomSeq.Ω j := by
    intro x hx
    exact ⟨hx.1, RetainedInteriorAveragesTruncation.trunc_subset S m j hx.2⟩
  refine ⟨?_,?_⟩
  · intro i l x hx
    exact hP i l x ⟨hsub hx.1,hsub hx.2.1,hsub hx.2.2.1,hsub hx.2.2.2⟩
  · intro i x hx hx' hxP
    exact hJ i x (hsub hx) (hsub hx') hxP

omit [NeZero N] in
/-- The identity extension of a neighbourhood gauge field is group valued. -/
theorem retained_plaquette_extension_gauge (S : SeqDom) (Z : Set Fine[S]) (U : Cfg[S])
    (hU : ∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) :
    LatticeKappa.IsGField G (retainedBaseGaugeExtension (S := S) Z U) := by
  intro μ x
  classical
  change (if x ∈ Z ∧ x + unit _ μ ∈ Z then U μ x else 1) ∈ G.carrier
  split_ifs with h
  · exact hU μ x h
  · exact G.carrier.one_mem

omit [NeZero N] in
/-- The extended field reads the original four factors of every
plaquette in the supplied neighbourhood. -/
theorem retained_plaquette_extension_agree (S : SeqDom) (Z : Set Fine[S]) (U : Cfg[S])
    {ν κ : Fin 4} {x : Fine[S]} (h : PlaqIn Z ν κ x) :
    plaq (retainedBaseGaugeExtension (S := S) Z U) ν κ x = plaq U ν κ x := by
  classical
  have hBond (μ : Fin 4) (z : Fine[S]) (hz : SupportCont.BondOf Z μ z) :
      retainedBaseGaugeExtension (S := S) Z U μ z = U μ z := ite_eq_left hz
  exact SmallPlaquettes.plaq_congr _ _ ν κ x
    (hBond ν x ⟨h.1,h.2.1⟩)
    (hBond κ (x + unit _ ν) ⟨h.2.1,h.2.2.2⟩)
    (hBond ν (x + unit _ κ) ⟨h.2.2.1,by rw [add_right_comm]; exact h.2.2.2⟩)
    (hBond κ x ⟨h.1,h.2.2.1⟩)

/-- The two averaged endpoint blocks and the parent bond are regular
using only the physical continuation on the base neighbourhood. The
anchor may be on a coarser active layer of the interior parent chain. -/
theorem retained_plaquette_parent_region_continued (S : SeqDom) (hG : G.LieInput)
    {m₁ R₁ : ℕ} (ΩD : Set Torus[S]) (Z : Set Fine[S]) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : ∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier)
    (hBase : RetainedBaseFieldBounds (S := S) hG Z U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ)^2*α₀ ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {j e : ℕ} (hje : j + 1 ≤ e) (he : e ≤ S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (v : Torus[S]) (hv : v ∈ S.Ω e) (hvD : v ∈ ΩD)
    (hvDist : dist (levelPoint S (j + 1) y) v ≤ 3 / 2 * sp S.L S.k e) :
    let V := retainedBaseGaugeExtension (S := S) Z U
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    averaged S V (j + 1) μ y ∈ G.carrier ∧
      LocalGaugeField G B (averaged S V j) ∧
      PlaqBoundHS (averaged S V j) B (2 * α₀ * (((S.L : ℝ)^2)⁻¹)^(e - 1 - j)) := by
  intro V z B
  have hj : j < S.k := lt_of_lt_of_le (Nat.lt_of_succ_le hje) he
  have hDist (x : Fin 4 → ℤ) (hx : Rg (hS S) (j + 1) μ 0 x) :
      dist (S.ef (parentRegionSite S j y x)) v ≤ 3 * sp S.L S.k e := by
    have hNear := (parentRegionSite_distance S hj μ y x hx).trans
      (mul_le_mul_of_nonneg_left (S.sp_mono hje) (by norm_num))
    have hTriangle := (dist_triangle (S.ef (parentRegionSite S j y x)) (levelPoint S (j + 1) y) v).trans
      (add_le_add hNear hvDist)
    linarith only [hTriangle]
  have hRoom (x : Fin 4 → ℤ) (hx : Rg (hS S) (j + 1) μ 0 x) :
      parentRegionSite S j y x ∈ Z ∩ (S.ef ⁻¹' S.Ω (e - 1)) :=
    ⟨retained_plaquette_neighbourhood_ball S m₁ R₁ ΩD Z hZ he hv hvD
      ((hDist x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos e).le)),
      S.layer_bonds_i_four hRM he hv (hDist x hx)⟩
  refine retained_parent_region_regular_at_scale_of_local_plaquettes S hG V hRegional
    (retained_plaquette_extension_gauge S Z U hU) hα₀ hαε hj y μ (by omega : j ≤ e - 1)
    (Z ∩ (S.ef ⁻¹' S.Ω (e - 1))) hRoom ?_
  intro ν κ x _ hx
  have hxZ : PlaqIn Z ν κ x := ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
  change hs ((plaq (retainedBaseGaugeExtension (S := S) Z U) ν κ x : Mat) - 1) ≤ _
  rw [retained_plaquette_extension_agree S Z U hxZ]
  exact (hBase (e - 1) ((Nat.sub_le _ _).trans he)).1 ν κ x hx

/-- The continuation supplies every parent observation of the
interior-averages argument, uniformly over its parent chain. -/
theorem retained_plaquette_parent_chart (S : SeqDom) (hG : G.LieInput)
    {m₁ R₁ : ℕ} (ΩD : Set Torus[S]) (Z : Set Fine[S]) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hDomain : S.Ω 1 ⊆ ΩD) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : ∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier)
    (hBase : RetainedBaseFieldBounds (S := S) hG Z U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ)^2*α₀ ≤ ε) (hRM : 4*S.L ≤ S.R*S.L^S.mM) :
    ParentAveragingChart S G (retainedBaseGaugeExtension (S := S) Z U) α₀ := by
  refine ⟨retained_plaquette_extension_gauge S Z U hU,?_⟩
  intro j e hje he y μ v hv hvDist
  have hvD : v ∈ ΩD := hDomain (S.Ω_anti (by omega : 1 ≤ e) hv)
  exact retained_plaquette_parent_region_continued S hG ΩD Z hZ U hRegional hU hBase
    hα₀ hαε hRM hje he y μ v hv hvD hvDist

omit [NeZero N] in
private theorem retained_plaquette_prefix_contains_layer_one (S : SeqDom) (ΩD : Set Torus[S])
    (hWide : S.IsWide ΩD) (m : ℕ) : (S.truncate m).Ω 1 ⊆ ΩD := by
  have h : S.Ω 1 ⊆ ΩD := by
    rcases hWide with rfl | hWide
    · exact Set.subset_univ _
    · intro x hx
      exact hWide x ⟨x,hx,by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1]⟩
  exact (RetainedInteriorAveragesTruncation.trunc_subset S m 1).trans h

private theorem retained_plaquette_reblock_same_domSeq (S : SeqDom) (hCells : RetainedBaseCells S S.mM) :
    (show Blocks.DomSeq (SequenceAverages.N0 S) from
      (retainedBaseReblock S S.mM le_rfl hCells).toDomSeq) = S.toDomSeq := by
  cases S
  simp [retainedBaseReblock, SeqDom.toDomSeq, SeqDom.ef]
  rfl

/-- The physical second-order regularity on every prefix of the
rebased sequence, including when the fields are given on a support
neighbourhood and the support is a union of finer grid cells. -/
theorem retained_plaquette_fields_prefix_regional {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ cBox BBox : ℝ)
    (hcAvg : 0 < cAvg) (hBBox : 0 ≤ BBox)
    (hGauge : RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf cBox BBox)
    (hm : P.size.m₁ ≤ S.mM)
    (hRM : 6 * (S.L : ℝ)*P.size.R_sf*(S.L : ℝ)^P.size.m₁ ≤ RM[S])
    (ΩD : Set Torus[S]) (hWide : S.IsWide ΩD)
    (Z : Set Fine[S]) (hZ : RetainedBaseNeighbourhood S P.size.m₁ P.size.R_sf ΩD Z)
    (U : Cfg[S]) {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier)
    (hB : RetainedBaseFieldBounds (S := S) hG Z U α)
    (hSmall : (20*(S.L : ℝ)+3*P.size.R_sf)*(S.L : ℝ)^P.size.m₁*(S.L : ℝ)^3*α ≤ cBox) :
    let T := retainedBaseReblock S P.size.m₁ hm (retained_base_cells hm)
    (∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM T 0) ∧ ΩD = ⋃ c ∈ C, cell (sM T 0) c) →
    P.size.R_sf ≤ T.R ∧
      ∀ m : ℕ, (T.truncate m).toDomSeq.RegWide G P.size.m₁
        (retainedBaseGaugeExtension (S := S) Z U)
        (retainedPlaquetteCoefficient S.L P.size.R_sf BBox*α)
        (dirichletRegularSites (T.truncate m) ΩD) true := by
  intro T hGrid
  have hRMT : RM[T] = RM[S] := by
    exact_mod_cast retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hRM' : 6 * (S.L : ℝ)*P.size.R_sf*(S.L : ℝ)^P.size.m₁ ≤ RM[T] :=
    hRM.trans_eq hRMT.symm
  have hZt : RetainedBaseNeighbourhood T P.size.m₁ P.size.R_sf ΩD Z := hZ
  have hBt : RetainedBaseFieldBounds (S := T) hG Z U α := hB
  have hAll (m : ℕ) : P.size.R_sf ≤ T.R ∧
      (T.truncate m).toDomSeq.RegWide G P.size.m₁ (retainedBaseGaugeExtension (S := S) Z U)
        (retainedPlaquetteCoefficient S.L P.size.R_sf BBox*α) (dirichletRegularSites (T.truncate m) ΩD) true := by
    let Tm := T.truncate m
    have hBase : RetainedBaseSettingTheorem (S := Tm) hG P cPair cAvg c₆ cS θ ϱ cBox BBox :=
      retained_base_pair_setting_of_box_bounds (S := Tm) hG hGc hconn P cPair cAvg c₆ cS θ ϱ
        hcAvg hBBox hGauge
    have hZp := retained_plaquette_neighbourhood_truncate T P.size.m₁ P.size.R_sf m ΩD Z hZt
    have hBp := retained_plaquette_base_bounds_truncate T hG Z U α m hBt
    have hΩ := retained_plaquette_prefix_contains_layer_one T ΩD hWide m
    obtain ⟨hCells,hR,hReg,_,_⟩ := hBase le_rfl hRM' ΩD hΩ hGrid Z hZp U α hα
      (fun i x hx hy => hU i x ⟨hx,hy⟩) hBp hSmall
    let V := retainedBaseReblock Tm P.size.m₁ le_rfl hCells
    let U₀ := retainedBaseGaugeExtension (S := S) Z U
    let a₀ := (1+(P.size.R_sf : ℝ)/5)*BBox*(S.L : ℝ)^3*α
    have hSame : V = Tm := retainedBaseReblock_same Tm rfl le_rfl hCells
    change P.size.R_sf ≤ V.R at hR
    let Vd : Blocks.DomSeq (SequenceAverages.N0 Tm) := V.toDomSeq
    have hDom : Vd = Tm.toDomSeq := retained_plaquette_reblock_same_domSeq Tm hCells
    change Vd.RegWide G P.size.m₁ U₀ a₀ (dirichletRegularSites Tm ΩD) true at hReg
    rw [hSame] at hR
    rw [hDom] at hReg
    exact ⟨hR,retained_plaquette_fields_regWide_mono Tm P.size.m₁ U₀ (dirichletRegularSites Tm ΩD)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hα) hReg⟩
  exact ⟨(hAll S.k).1,fun m => (hAll m).2⟩

/-- The continuation across the support boundary supplies the single
physical field bound used on every rebased prefix. -/
theorem retained_plaquette_fields_continued_prefix {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ cBox BBox : ℝ)
    (hcAvg : 0 < cAvg) (hBBox : 0 ≤ BBox)
    (hGauge : RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf cBox BBox)
    (hm : P.size.m₁ ≤ S.mM) (hM : 10 ≤ S.L^P.size.m₁)
    (hRM : 6*(S.L : ℝ)*P.size.R_sf*(S.L : ℝ)^P.size.m₁ ≤ RM[S])
    (ΩD : Set Torus[S]) (hWide : S.IsWide ΩD)
    (Z : Set Fine[S]) (hZ : RetainedBaseNeighbourhood S P.size.m₁ P.size.R_sf ΩD Z)
    (U V : Cfg[S]) {α α' : ℝ} (hα : 0 < α) (hα' : 0 ≤ α') :
    let W := S.ef ⁻¹' ΩD
    let γ := 6*(N : ℝ)*(α+4*α')
    W ⊆ Z →
    (∀ x ∉ W, ∀ y ∈ S.toDomSeq.Ω 1, S.L^P.size.m₁ < Blocks.dinf x y) →
    (∀ μ x, SupportCont.BondOf Z μ x → x ∉ S.toDomSeq.Ω 1 → x+unit _ μ ∉ S.toDomSeq.Ω 1 →
      V μ x ∈ G.carrier) →
    (∀ ν μ x, ν ≠ μ → SupportCont.PlaqOf Z ν μ x → SupportCont.NoCorner (S.toDomSeq.Ω 1) ν μ x →
      hs ((plaq V ν μ x : Mat)-1) ≤ α) →
    (∀ μ x, SupportCont.BondOf W μ x → U μ x ∈ G.carrier) →
    RetainedBaseFieldBounds (S := S) hG W U α →
    (∀ μ x, SupportCont.BondOf W μ x → x ∉ S.toDomSeq.Ω 1 → x+unit _ μ ∉ S.toDomSeq.Ω 1 →
      hs ((U μ x : Mat)-(V μ x : Mat)) ≤ α') →
    (20*(S.L : ℝ)+3*P.size.R_sf)*(S.L : ℝ)^P.size.m₁*(S.L : ℝ)^3*γ ≤ cBox →
    let T := retainedBaseReblock S P.size.m₁ hm (retained_base_cells hm)
    (∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM T 0) ∧ ΩD = ⋃ c ∈ C, cell (sM T 0) c) →
    P.size.R_sf ≤ T.R ∧
    ∀ m : ℕ, (T.truncate m).toDomSeq.RegWide G P.size.m₁
      (retainedBaseGaugeExtension (S := S) Z (SupportCont.cont W U V))
      (retainedPlaquetteCoefficient S.L P.size.R_sf BBox*γ)
      (dirichletRegularSites (T.truncate m) ΩD) true := by
  intro W γ hWZ hW hV hVP hU hUB hClose hSmall T hGrid
  obtain ⟨hCont,hContBounds⟩ := retained_support_continuation S hG W Z hWZ hM hW U V hα hα'
    hV hVP hU hUB hClose
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  exact retained_plaquette_fields_prefix_regional hG hGc hconn S P cPair cAvg c₆ cS θ ϱ cBox BBox
    hcAvg hBBox hGauge hm hRM ΩD hWide Z hZ (SupportCont.cont W U V) hγ hCont hContBounds hSmall hGrid

end

end CoreLean.RetainedVariational
