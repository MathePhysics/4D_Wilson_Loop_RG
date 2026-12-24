module

public import CoreLean.RetainedPlaquetteFields
public import CoreLean.RetainedPlaquetteFieldsReblock
public import CoreLean.RetainedSupportContinuation
public import CoreLean.RetainedSupportRestrictionProof
public import CoreLean.RetainedInteriorAveragesComplete
public import CoreLean.RetainedLandauGaugeFirstOrder
public import CoreLean.RetainedLandauGaugeSecondOrder
public import CoreLean.RetainedLandauGaugeConstraintFactory
public import CoreLean.RetainedLandauConstraintDataBound

@[expose] public section

/-! The plaquette-field applications on a rebased sequence or a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators Blocks SFBounds WalkLocal
  RetainedGauge LatticePaths BlockFormDirichlet PairConcrete LayerBump RetainedInteriorAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "D[" ΩD "]" => (S.ef ⁻¹' ΩD)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

omit [NeZero N] in
/-- The scale-zero determining points fix the admissible transformation
outside the first positive domain. -/
theorem retained_admissible_eq_one_exterior (U₀ : Cfg) (u : Fine → Matˣ)
    (hu : RetainedGauge.Admissible S .mean U₀ u) (x : Fine) (hx : S.ef x ∉ S.Ω 1) : u x = 1 := by
  have hΩ₀ : S.ef x ∈ S.Ω 0 := by rw [S.Ω_zero]; exact Set.mem_univ _
  let y : BPt S := ⟨(0,S.ef x),Nat.zero_le _,⟨hΩ₀,S.ef_mem_TL0 x⟩,hx⟩
  have h := hu y
  change u (crd S 0 (S.ef x)) = 1 at h
  rwa [crd_zero_emb] at h

/-- A small moved representative of a field with identical exterior
data has the original support. This applies at every prefix correction. -/
theorem retained_plaquette_representative_support {W : Set Fine} (hW : SupportCollar S W)
    (U₀ U : Cfg) (u : Fine → Matˣ) (A : Forms)
    (hu : RetainedGauge.Admissible S .mean U₀ u)
    (hEq : ∀ μ x, ¬SupportCont.BondOf W μ x → U μ x = U₀ μ x)
    (hMove : U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A))
    (hSmall : ∀ μ x, ‖aC S • A μ x‖ < Real.log 2) :
    (∀ x ∉ W, u x = 1) ∧ (∀ μ x, ¬SupportCont.BondOf W μ x → A μ x = 0) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact retained_admissible_eq_one_exterior U₀ u hu x
      (fun h => hx (hW x (S.ef x) h (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])))
  · intro μ x hx
    have hx₁ : (μ,x) ∉ supportInteriorBonds S :=
      fun h => hx (support_active_subset S hW h)
    have hux : u x = 1 := retained_admissible_eq_one_exterior U₀ u hu x
      (fun h => hx₁ (Or.inl (S.mem_toDomSeq_Ω.2 h)))
    have huy : u (x + unit _ μ) = 1 := retained_admissible_eq_one_exterior U₀ u hu _
      (fun h => hx₁ (Or.inr (S.mem_toDomSeq_Ω.2 h)))
    have he := congrFun (congrFun hMove μ) x
    change (u x)⁻¹ * U μ x * ((u (x + unit _ μ))⁻¹)⁻¹ =
      expU (Complex.I • (aC S • A μ x)) * U₀ μ x at he
    rw [hux,huy,inv_one,inv_one,one_mul,mul_one,hEq μ x hx] at he
    have hExp : expU (Complex.I • (aC S • A μ x)) = 1 :=
      mul_right_cancel (he.symm.trans (one_mul _).symm)
    have hMat : NormedSpace.exp (Complex.I • (aC S • A μ x)) = 1 := congrArg Units.val hExp
    have hSmall' : ‖Complex.I • (aC S • A μ x)‖ < Real.log 2 := by
      simpa only [norm_smul,Complex.norm_I,one_mul] using hSmall μ x
    have hLog := LogM_exp hSmall'
    rw [hMat,CoreLean.LogM_one] at hLog
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hLog.symm).resolve_left Complex.I_ne_zero)).resolve_left (aC_ne S)

omit [NeZero N] in
/-- The two neighbourhood extensions agree off the support when their
prescribed exterior bonds agree. -/
theorem retained_plaquette_extensions_eq_off (Z W : Set Fine) (U₀ U : Cfg)
    (hEq : ∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf W μ x → U μ x = U₀ μ x)
    (μ : Fin 4) (x : Fine) (hx : ¬SupportCont.BondOf W μ x) :
    retainedBaseGaugeExtension (S := S) Z U μ x = retainedBaseGaugeExtension (S := S) Z U₀ μ x := by
  classical
  change (if x ∈ Z ∧ x + unit _ μ ∈ Z then U μ x else 1) =
    if x ∈ Z ∧ x + unit _ μ ∈ Z then U₀ μ x else 1
  split_ifs with h
  · exact hEq μ x h hx
  · rfl

/-- Every omitted layer row is a scale-zero bond on which the two
continuations agree. Thus the same data bound holds on the full layer. -/
theorem retained_plaquette_layer_data_continued (ΩD : Set Torus) (Z : Set Fine)
    (hWide : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U₀ U : Cfg) (δ : ℝ) (hδ : 0 ≤ δ)
    (hEq : ∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf D[ΩD] μ x → U μ x = U₀ μ x) :
    let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
    let U' := retainedBaseGaugeExtension (S := S) Z U
    (∀ c : retainedLayerBonds S ΩD, ‖((layerData S U' c.val*(layerData S U₀' c.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) →
    ∀ c : LBond S, ‖((layerData S U' c*(layerData S U₀' c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ := by
  intro U₀' U' hData c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · exact hData ⟨c,hc⟩
  have hD (x : Torus) (hx : x ∈ S.Ω 1) (z : Torus) (hz : dist z x ≤ 2*sp S.L S.k 1) : z ∈ ΩD := by
    rcases hWide with hAll | hWide
    · rw [hAll]
      exact Set.mem_univ _
    · exact hWide z ⟨x,hx,hz.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos 1).le)⟩
  have hzero : c.scale = 0 := Nat.eq_zero_of_not_pos (fun h => hc (retained_of_scale_pos S ΩD hRM hD c h))
  have hOutside : ¬SupportCont.BondOf D[ΩD] c.val.2.2 (initialFine S c) := by
    intro h
    apply hc
    have h₀ : S.ef (initialFine S c) = c.val.2.1 := ef_initialFine S c
    have h₁ : S.ef (initialFine S c + unit _ c.val.2.2) = S.bend c.scale c.val.2.1 c.val.2.2 := by
      rw [ef_add_unit,h₀,hzero]
    exact ⟨h₀ ▸ h.1,h₁ ▸ h.2⟩
  have hSame : layerData S U' c = layerData S U₀' c := by
    rw [support_layerData_zero S U' c hzero,support_layerData_zero S U₀' c hzero]
    exact retained_plaquette_extensions_eq_off (S := S) Z D[ΩD] U₀ U hEq _ _ hOutside
  rw [hSame,mul_inv_cancel,Units.val_one,sub_self,norm_zero]
  exact hδ

/-- The actual relative layer data stay small on every prefix of a
supported sequence with both fields given on the base neighbourhood.
The constants are the uniform interior-averages constants on the torus. -/
theorem retained_plaquette_interior_data_continued (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₂ cax ρG : ℝ, 0 < c₂ ∧ 0 < cax ∧ 0 < ρG ∧
      ∀ (S : SeqDom), hS S = h → ∀ (m₁ R₁ : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
        (Z : Set (Site (SequenceAverages.N0 S))),
        S.IsWide ΩD → RetainedBaseNeighbourhood S m₁ R₁ ΩD Z → 5*S.L ≤ S.R*S.L^S.mM →
      ∀ (U₀ U : Config N (SequenceAverages.N0 S)) (α₀ α₁ : ℝ),
        (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
        (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
        (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → RetainedBaseFieldBounds (S := S) hG Z U α₀ →
        let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
        let U' := retainedBaseGaugeExtension (S := S) Z U
        InAxialGauge S .mean U₀' U' →
        (∀ c : retainedLayerBonds S ΩD, ‖((layerData S U' c.val*(layerData S U₀' c.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ α₁) →
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c₂ →
        2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ)^2) →
        α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
        2 * (S.L : ℝ)^2 * α₀ + interiorRadius S N α₀ α₁ ≤ cax →
        InteriorAveragesData S U₀' U' α₀ α₁ := by
  obtain ⟨ε,c₂,cax,ρG,hc₂,hcax,hρG,hRegional,hε,hInterior⟩ := retained_interior_averages_data G hGc h hh
  refine ⟨c₂,cax,ρG,hc₂,hcax,hρG,?_⟩
  intro T hT m₁ R₁ ΩD Z hWide hZ hRM U₀ U α₀ α₁ h₀ hU hEq hB₀ hB U₀' U' hAx hData hα₀ hα₁ hαc hPlaq hαbound hSmall
  have hL : T.L = 2*h+1 := by rw [L_eq T,hT]
  have hBound : (T.L : ℝ)^2 * α₀ ≤ ε := by
    rw [mul_comm,hL]
    exact (mul_le_mul_of_nonneg_right hαc (sq_nonneg _)).trans hε
  have hRM₄ : 4*T.L ≤ T.R*T.L^T.mM := by omega
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM := by omega
  have hDomain : T.Ω 1 ⊆ ΩD := by
    rcases hWide with rfl | hWide
    · exact Set.subset_univ _
    · intro x hx
      exact hWide x ⟨x,hx,by rw [dist_self]; positivity [Lattices.sp_pos (k := T.k) T.Lpos 1]⟩
  have hParent₀ := retained_plaquette_parent_chart T hG ΩD Z hZ hDomain U₀ (hT.symm ▸ hRegional)
    h₀ hB₀ hα₀ hBound hRM₄
  have hParent := retained_plaquette_parent_chart T hG ΩD Z hZ hDomain U (hT.symm ▸ hRegional)
    hU hB hα₀ hBound hRM₄
  have hFull := retained_plaquette_layer_data_continued (S := T) ΩD Z hWide hRM₂ U₀ U α₁ hα₁ hEq hData
  exact hInterior T hT U₀' U' α₀ α₁ hRM hParent₀ hParent hAx hFull hα₀ hα₁ hαc hPlaq hαbound hSmall

omit [NeZero N] in
private theorem plaquette_current_agree (hG : G.LieInput) (Z : Set Fine) (U V : Cfg)
    (μ : Fin 4) (x : Fine) (hSix : SupportCont.Six (PlaqIn Z) μ x)
    (hEq : ∀ ν y, SupportCont.BondOf Z ν y → U ν y = V ν y) :
    current (aC S) hG U μ x = current (aC S) hG V μ x := by
  apply SupportCont.current_local
  intro ν hν
  have hEdge (y : Fine) (hy : PlaqIn Z ν μ y) : SupportCont.BondsAgree U V ν μ y :=
    ⟨hEq ν y ⟨hy.1,hy.2.1⟩,hEq μ _ ⟨hy.2.1,hy.2.2.2⟩,
      hEq ν _ ⟨hy.2.2.1,by rw [add_right_comm]; exact hy.2.2.2⟩,hEq μ y ⟨hy.1,hy.2.2.1⟩⟩
  exact ⟨hEdge x (hSix ν hν).1,hEdge (x - unit _ ν) (hSix ν hν).2⟩

/-- The local current and curvature bounds at a bond near the
Dirichlet domain, using the two physical fields on the base neighbourhood. -/
theorem retained_plaquette_landau_stencil_continued (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (ΩD : Set Torus) (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM) (U₀ U : Cfg) (A : Forms)
    {α₀ α₂ d : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hd : 0 ≤ d)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N)) (hSmall₂ : α₂ ≤ 1 / (48 * Real.sqrt N))
    (hU₀ : ∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier)
    (hBase₀ : RetainedBaseFieldBounds (S := S) hG Z U₀ α₀)
    (hBase : RetainedBaseFieldBounds (S := S) hG Z U α₀)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (x : Fine) (hx : S.ef x ∈ S.Ω j)
    (hNear : ∃ v ∈ ΩD, dist (S.ef x) v ≤ 4 * sp S.L S.k 0) :
    let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
    let V := AverageHolo.moveC U₀' (aC S • A)
    let s := sp S.L S.k (j - 1)
    (∀ ν y, SupportCont.BondOf Z ν y → V ν y = U ν y) →
    (∀ κ y, S.ef y ∈ S.Ω (j - 1) → ‖A κ y‖ ≤ α₂ / s) →
    (∀ κ ρ y, S.ef y ∈ S.Ω (j - 1) → ‖Dfw (aC S) U₀' κ (A ρ) y‖ ≤ d / s^2) →
    ‖Ds2 (aC S) U₀' (D1 (aC S) U₀' A) μ x‖ ≤
        (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂^3)) / s^3 ∧
      ‖hessOp' (aC S) hG U₀' A μ x‖ ≤ 252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ / s^3 ∧
      ‖Kop (aC S) U₀' A μ x‖ ≤ 60 * Real.sqrt N * α₀ * α₂ / s^3 := by
  intro U₀' V s hMove hVal hDiff
  let Y := Z ∩ (S.ef ⁻¹' S.Ω (j - 1))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRadius : (2 : ℝ) ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m₁ := by
    have H : (2 : ℝ) ≤ 20+5*(R₁ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R₁]
    exact H.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have hSpacing (l : ℕ) : a0 S ≤ sp S.L S.k l := by
    simpa only [sp,pow_zero,one_mul] using S.sp_mono (Nat.zero_le l)
  have hCover (z : Fine) (hz : dist (S.ef z) (S.ef x) ≤ 2*a0 S) : z ∈ Z :=
    retained_plaquette_neighbourhood_at_scale S m₁ R₁ ΩD Z hZ hj hx hNear
      (hz.trans ((mul_le_mul_of_nonneg_left (hSpacing j) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hRadius (Lattices.sp_pos S.Lpos j).le)))
  have hStencil (ν : Fin 4) (y : Fine) (hy : y ∈ ({x,x - unit _ ν} : Finset Fine)) :
      PlaqIn Y ν μ y := by
    obtain ⟨hz₀,hz₁,hz₂,hz₃⟩ := current_stencil_in_ball (S := S) x μ ν hy
    obtain ⟨hp₀,hp₁,hp₂,hp₃⟩ := current_stencil_in_previous_domain hRM hj hx μ ν hy
    exact ⟨⟨hCover _ hz₀,hp₀⟩,⟨hCover _ hz₁,hp₁⟩,⟨hCover _ hz₂,hp₂⟩,⟨hCover _ hz₃,hp₃⟩⟩
  have hPZ (ν κ : Fin 4) (y : Fine) (hy : PlaqIn Y ν κ y) : PlaqIn Z ν κ y :=
    ⟨hy.1.1,hy.2.1.1,hy.2.2.1.1,hy.2.2.2.1⟩
  have hSix : SupportCont.Six (PlaqIn Z) μ x := fun ν _ =>
    ⟨hPZ ν μ x (hStencil ν x (Finset.mem_insert_self _ _)),
      hPZ ν μ _ (hStencil ν _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have hxY := hStencil μ x (Finset.mem_insert_self _ _)
  have hPrev := (Nat.sub_le j 1).trans hj
  have hSame (ν : Fin 4) (y : Fine) (hy : SupportCont.BondOf Z ν y) : U₀' ν y = U₀ ν y :=
    ite_eq_left hy
  have hJ₀ : ‖current (aC S) hG U₀' μ x‖ ≤ α₀ / s^3 := by
    rw [plaquette_current_agree hG Z U₀' U₀ μ x hSix hSame]
    exact (hBase₀ _ hPrev).2 μ x hxY.1 hxY.2.1 hSix
  have hJ : ‖current (aC S) hG V μ x‖ ≤ α₀ / s^3 := by
    rw [plaquette_current_agree hG Z V U μ x hSix hMove]
    exact (hBase _ hPrev).2 μ x hxY.1 hxY.2.1 hSix
  have hP₀ (ν κ : Fin 4) (y : Fine) (_ : ν ≠ κ) (hy : PlaqIn Y ν κ y) :
      hs ((plaq U₀' ν κ y : Mat)-1) ≤ α₀ * (a0 S / s)^2 := by
    change hs ((plaq (retainedBaseGaugeExtension (S := S) Z U₀) ν κ y : Mat)-1) ≤ _
    rw [retained_plaquette_extension_agree S Z U₀ (hPZ ν κ y hy)]
    exact (hBase₀ _ hPrev).1 ν κ y hy
  have hGauge := retained_plaquette_extension_gauge S Z U₀ hU₀
  exact ⟨current_second_difference_on_stencil hG hGc hconn U₀' A Y x μ hA (hSpacing (j-1))
      hα₀ hα₂ hd hSmall₀ hSmall₂ hGauge hJ₀ hJ hStencil hP₀
      (fun κ y hy => hVal κ y hy.2) (fun κ ρ y hy => hDiff κ ρ y hy.2),
    gauge_curvature_terms_on_stencil hG U₀' A Y x μ (hSpacing (j-1)) hα₀ hSmall₀ hGauge hStencil hP₀
      (fun κ y hy => hVal κ y hy.2)⟩

/-- The current and remainder bounds at a physical local stencil on the continuation. -/
theorem plaquette_stencil_at_site_scale (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (ΩD : Set Torus) (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM) (U₀ U : Cfg) (A : Forms)
    {α₀ α₂ d : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hd : 0 ≤ d)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N)) (hSmall₂ : α₂ ≤ 1 / (48 * Real.sqrt N))
    (hU₀ : ∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier)
    (hBase₀ : RetainedBaseFieldBounds (S := S) hG Z U₀ α₀)
    (hBase : RetainedBaseFieldBounds (S := S) hG Z U α₀)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Fine) (hxD : x ∈ D[ΩD]) :
    let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
    let V := AverageHolo.moveC U₀' (aC S • A)
    let s := sp S.L S.k (S.toDomSeq.sc x - 1)
    (∀ ν y, SupportCont.BondOf Z ν y → V ν y = U ν y) →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    landauFieldNorm U₀' (fun _ => 1) A ≤ d →
    ‖Ds2 (aC S) U₀' (D1 (aC S) U₀' A) μ x‖ ≤
        (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂^3)) / s^3 ∧
      ‖hessOp' (aC S) hG U₀' A μ x‖ ≤ 252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ / s^3 ∧
      ‖Kop (aC S) U₀' A μ x‖ ≤ 60 * Real.sqrt N * α₀ * α₂ / s^3 := by
  intro U₀' V s hMove hVal hFirst
  let j := S.toDomSeq.sc x
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hPrev : j - 1 ≤ S.k := (Nat.sub_le j 1).trans hj
  have hx : S.ef x ∈ S.Ω j := S.ef_mem_sc x
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hNear : ∃ v ∈ ΩD, dist (S.ef x) v ≤ 4*sp S.L S.k 0 :=
    ⟨S.ef x,hxD,by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 0]⟩
  have hVal' (κ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1)) : ‖A κ y‖ ≤ α₂ / s :=
    (le_div_iff₀ hs).2 (by rw [mul_comm]; exact hVal _ hPrev κ y hy)
  have hDiff' (κ ρ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1)) :
      ‖Dfw (aC S) U₀' κ (A ρ) y‖ ≤ d / s^2 := by
    apply (le_div_iff₀ (pow_pos hs 2)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs.le (regional_spacing_le hPrev hy) 2) (norm_nonneg _)).trans
      ((gauge_field_norm_pointwise U₀' A hFirst ρ y).2 κ)
  exact retained_plaquette_landau_stencil_continued hG hGc hconn ΩD Z hZ hRM U₀ U A hα₀ hα₂ hd
    hSmall₀ hSmall₂ hU₀ hBase₀ hBase hA hj μ x hx hNear hMove hVal' hDiff'

/-- The first-order a priori bound for a supported Landau form.
Only the neighbourhood values of the reference and moved fields enter
the source for the actual Dirichlet Green operator. -/
theorem retained_plaquette_landau_first_order_continued (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (ΩD : Set Torus) (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM) (U₀ U : Cfg) (A : Forms)
    {α₀ α₁ α₂ C_Q C_R δ B : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ min 1 (1 / (48 * Real.sqrt N)))
    (hC_R : 0 ≤ C_R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hAbsorb : B * ((S.L : ℝ)^3 * (512 * N) * (3 * α₂)) ≤ 1 / 4)
    (hQuadratic : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hU₀ : ∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier)
    (hBase₀ : RetainedBaseFieldBounds (S := S) hG Z U₀ α₀)
    (hBase : RetainedBaseFieldBounds (S := S) hG Z U α₀)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hSupport : piF1 hG D[ΩD] A = A) :
    let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
    let V := AverageHolo.moveC V₀ (aC S • A)
    (∀ ν y, SupportCont.BondOf Z ν y → V ν y = U ν y) →
    InLandauGauge S hG ΩD V₀ A →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    RetainedAverageLocalBounds S V₀ C_Q →
    (∀ c : LBond S, c.ac * ‖relativeAverage S V₀ A c‖ ≤ 480*S.L*α₁) →
    (∀ c : LBond S, ‖RemainderLink.Cseq S (fun _ => True) LogU V₀ c A‖ ≤ C_R*α₂^2) →
    RetainedPropagatorInvertible hG ΩD V₀ →
    RetainedGlobalGreenClaims hG ΩD V₀ δ B →
    landauFieldNorm V₀ (fun _ => 1) A ≤
      2*B*((S.L : ℝ)^3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁)) := by
  intro V₀ V hMove hGauge hVal hLocal hAverage hRemainder hInv hGreen
  let d := landauFieldNorm V₀ (fun _ => 1) A
  let M := (S.L : ℝ)^3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁)
  let t := (S.L : ℝ)^3 * (512 * N) * (3 * α₂)
  have hM : 0 ≤ M := by
    dsimp only [M,aprioriSourceCoefficients,Prod.fst]
    positivity [hLocal.nonneg]
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hd : 0 ≤ d := landauFieldNorm_nonneg V₀ (fun _ => 1) (fun _ => zero_le_one) A
  refine gauge_field_norm_of_source_on_support hG hGreen hInv hδ hB hM ht hAbsorb A hSupport ?_
  intro μ x hRetain
  have hStencil := plaquette_stencil_at_site_scale hG hGc hconn ΩD Z hZ hRM U₀ U A
    hα₀ hα₂ hd hSmall₀ (hSmall₂.trans (min_le_right _ _)) hU₀ hBase₀ hBase hA
    μ x hRetain.1 hMove hVal (le_refl d)
  refine (gauge_apriori_source_from_stencil hG hRM ΩD V₀ A hα₀ hα₂ hd
    (by positivity : 0 ≤ (480 : ℝ)*S.L*α₁) (by positivity : 0 ≤ C_R*α₂^2)
    hGauge hLocal hAverage hRemainder μ x hStencil.1 hStencil.2.1).trans ?_
  exact apriori_source_balance hα₀ hα₁ hα₂ (hSmall₂.trans (min_le_left _ _))
    hLocal.nonneg hC_R hQuadratic

/-- All four supported regional Landau a priori bounds with the same
current and remainder thresholds as the first-order estimate. -/
theorem retained_plaquette_landau_apriori_continued (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (ΩD : Set Torus) (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hWide : S.IsWide ΩD) (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hRM' : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ)) (U₀ U : Cfg) (A : Forms)
    {α₀ α₁ α₂ C_Q C_R δ B : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ min 1 (1 / (48 * Real.sqrt N)))
    (hC_R : 0 ≤ C_R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hAbsorb : B*((S.L : ℝ)^3 * (512*N) * (3*α₂)) ≤ 1 / 4)
    (hQuad : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hU₀ : ∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier)
    (hBase₀ : RetainedBaseFieldBounds (S := S) hG Z U₀ α₀)
    (hBase : RetainedBaseFieldBounds (S := S) hG Z U α₀)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hSupport : piF1 hG D[ΩD] A = A) :
    let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
    let V := AverageHolo.moveC V₀ (aC S • A)
    let K := 2*B*((S.L : ℝ)^3 * (aprioriSourceCoefficients S N C_Q C_R).1)
    (∀ ν y, SupportCont.BondOf Z ν y → V ν y = U ν y) →
    InLandauGauge S hG ΩD V₀ A →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    RetainedAverageLocalBounds S V₀ C_Q →
    (∀ c : LBond S, c.ac * ‖relativeAverage S V₀ A c‖ ≤ 480*S.L*α₁) →
    (∀ c : LBond S, ‖RemainderLink.Cseq S (fun _ => True) LogU V₀ c A‖ ≤ C_R*α₂^2) →
    RetainedPropagatorInvertible hG ΩD V₀ →
    RetainedGlobalGreenClaims hG ΩD V₀ δ B →
    RegionalGaugeBoundsOn D[ΩD] V₀ A (aprioriRegionalCoefficient S.L N B K * (α₀ + α₁)) := by
  intro V₀ V K hMove hGauge hVal hLocal hAverage hRemainder hInv hGreen
  have hGauge₀ : LatticeKappa.IsGField G V₀ := retained_plaquette_extension_gauge S Z U₀ hU₀
  have hK : 0 ≤ K := by
    dsimp only [K,aprioriSourceCoefficients,Prod.fst]
    positivity [hLocal.nonneg]
  have hd : 0 ≤ K * (α₀ + α₁) := mul_nonneg hK (add_nonneg hα₀ hα₁)
  have hQuad' : (4 * (512 * N : ℝ)) * (α₀ + α₂) * α₂ ≤ α₀ + α₁ := by
    refine ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg hα₀ hα₂)) hα₂)).trans hQuad
    dsimp only [aprioriSourceCoefficients,Prod.snd]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (by positivity [hLocal.nonneg]))
  have hFirst := retained_plaquette_landau_first_order_continued hG hGc hconn ΩD Z hZ hRM U₀ U A
    hα₀ hα₁ hα₂ hSmall₀ hSmall₂ hC_R hδ hB hAbsorb hQuad hU₀ hBase₀ hBase hA hSupport
    hMove hGauge hVal hLocal hAverage hRemainder hInv hGreen
  have hSize : landauFieldNorm V₀ (fun _ => 1) A ≤ K * (α₀ + α₁) := hFirst.trans_eq (by dsimp [K]; ring)
  refine gauge_apriori_regional_from_stencil hG hGc hconn hRM' hWide V₀ A D[ΩD] hA
    hα₀ hα₁ hα₂ (hSmall₂.trans (min_le_left _ _)) hQuad' hδ hK hGauge₀ hGauge hGreen hSize ?_
  intro μ x hx
  have H := plaquette_stencil_at_site_scale hG hGc hconn ΩD Z hZ hRM U₀ U A
    hα₀ hα₂ hd hSmall₀ (hSmall₂.trans (min_le_right _ _)) hU₀ hBase₀ hBase hA
    μ x hx hMove hVal hSize
  exact ⟨H.1,H.2.2⟩

omit [NeZero N] in
/-- The supplied physical continuation provides precisely the
plaquettes of the supported admissibility charts. -/
theorem retained_plaquette_admissibility_region (hG : G.LieInput) {m₁ R₁ : ℕ}
    (ΩD : Set Torus) (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hWide : WideDom S D[ΩD]) (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (U₀ : Cfg) (α : ℝ) (hBase : RetainedBaseFieldBounds (S := S) hG Z U₀ α) :
    AdmissibilityPlaquettesOn S (retainedBaseGaugeExtension (S := S) Z U₀) D[ΩD] α := by
  refine ⟨fun hn _ hy z hz => positive_average_region_retained hWide hRM hn hy z hz,?_⟩
  have hSub := retained_plaquette_neighbourhood_contains_support S m₁ R₁ ΩD Z hZ
  intro j hj μ ν x _ hx
  have hxZ : PlaqIn Z μ ν x := ⟨hSub hx.1.1,hSub hx.2.1.1,hSub hx.2.2.1.1,hSub hx.2.2.2.1⟩
  rw [retained_plaquette_extension_agree S Z U₀ hxZ]
  have hMem (y : Fine) (hy : y ∈ D[ΩD] ∩ (S.ef ⁻¹' S.Ω j)) : y ∈ Z ∩ S.toDomSeq.Ω j :=
    ⟨hSub hy.1,S.mem_toDomSeq_Ω.2 hy.2⟩
  exact (hBase j hj).1 μ ν x ⟨hMem _ hx.1,hMem _ hx.2.1,hMem _ hx.2.2.1,hMem _ hx.2.2.2⟩

omit [NeZero N] in
/-- Positive layer rows read only plaquettes of the continued field
on the supplied neighbourhood. -/
theorem retained_plaquette_constraint_rows (hG : G.LieInput) {m₁ R₁ : ℕ}
    (ΩD : Set Torus) (Z : Set Fine) (hZ : RetainedBaseNeighbourhood S m₁ R₁ ΩD Z)
    (hWide : WideDom S D[ΩD]) (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (U₀ : Cfg) (α : ℝ) (hBase : RetainedBaseFieldBounds (S := S) hG Z U₀ α) :
    LayerConstraintRowPlaquettes S (retainedBaseGaugeExtension (S := S) Z U₀) α := by
  intro c hc μ ν x _ hx
  have hSub := retained_plaquette_neighbourhood_contains_support S m₁ R₁ ΩD Z hZ
  have hMem (y : Fine) (hy : y ∈ (S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) :
      y ∈ Z ∩ S.toDomSeq.Ω (c.scale - 1) :=
    ⟨hSub (rowBox_subset_wide hWide hRM c hc (Xc_subset_rowBox S c hy.2)),S.mem_toDomSeq_Ω.2 hy.1⟩
  have hxZ : PlaqIn Z μ ν x := ⟨(hMem _ hx.1).1,(hMem _ hx.2.1).1,(hMem _ hx.2.2.1).1,(hMem _ hx.2.2.2).1⟩
  rw [retained_plaquette_extension_agree S Z U₀ hxZ]
  exact (hBase (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1)).1 μ ν x
    ⟨hMem _ hx.1,hMem _ hx.2.1,hMem _ hx.2.2.1,hMem _ hx.2.2.2⟩

/-- The reference block transports use only the plaquettes of the
supported admissibility region. -/
theorem retained_plaquette_reference_transports (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      (∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (V₀ : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2*α ≤ δ →
      LatticeKappa.IsGField G V₀ →
      ∀ W : Set (Site (SequenceAverages.N0 S)), AdmissibilityPlaquettesOn S V₀ W α →
      ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, ∀ x, Wf S V₀ y x ∈ G.carrier := by
  obtain ⟨δ,hδ,hWf⟩ := Wf_mem_G_of_scaled_plaquettes_on h hh G hGc
  refine ⟨δ,hδ,?_⟩
  intro T hT hRM hSize V₀ α hα hαδ hV₀ W hLocal
  have hP (j : ℕ) (hj : j ≤ T.k) :
      BlockHolonomies.PlaqBoundHS V₀ (T.toDomSeq.Ω j ∩ W) (α*(a0 T / sp T.L T.k j)^2) := by
    intro μ ν x hx
    by_cases hμν : μ = ν
    · subst ν
      rw [plaq_self,Units.val_one,sub_self,CoreLean.SupportCont.hs_zero]
      positivity
    · have hMem (y : Site (SequenceAverages.N0 T)) (hy : y ∈ T.toDomSeq.Ω j ∩ W) :
          y ∈ (W ∩ (T.ef ⁻¹' T.Ω j)) := ⟨hy.2,T.mem_toDomSeq_Ω.1 hy.1⟩
      exact hLocal.bound j hj μ ν x hμν ⟨hMem _ hx.1,hMem _ hx.2.1,hMem _ hx.2.2.1,hMem _ hx.2.2.2⟩
  exact hWf T hT hRM hSize V₀ hV₀ α hα (by rwa [mul_comm]) W
    (fun y _ hy z hz => hLocal.region hy y (T.toDomSeq.mem_sc y) z hz) hP

/-- A supported representative in the small chart satisfies the exact
retained constraint and its 480L estimate using only the supplied continuation. -/
theorem retained_plaquette_landau_constraint_continued (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ c_rep : ℝ, 0 < ρ ∧ 0 < c_rep ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      4*S.L ≤ S.R*S.L^S.mM →
      ∀ (m₁ R₁ : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      S.IsWide ΩD → WideDom S (S.ef ⁻¹' ΩD) → RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ U : Config N (SequenceAverages.N0 S)) (α₀ α₁ t : ℝ),
      0 ≤ α₀ → (S.L : ℝ)^2*α₀ ≤ ρ → α₀ ≤ c_rep →
      0 ≤ α₁ → α₁ ≤ c_rep → 0 ≤ t → (S.L : ℝ)*t ≤ ρ →
      (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
      (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
      (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
      RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → RetainedBaseFieldBounds (S := S) hG Z U α₀ →
      let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
      let V := retainedBaseGaugeExtension (S := S) Z U
      ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      (∀ μ x, A μ x ∈ G.lie) →
      ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      RetainedGauge.Admissible S .mean V₀ u →
      V.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC V₀ (aC S • A) →
      InAxialGauge S .mean V₀ V →
      (∀ c : retainedLayerBonds S ΩD, ‖((layerData S V c.val*(layerData S V₀ c.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ α₁) →
      (∀ c, ‖(c.ac : ℂ) • relativeAverage S V₀ A c‖ < Real.log 2) →
      relativeAverage S V₀ A = constraintField S .mean (layerData S V) (layerData S V₀) ∧
        ∀ c, ‖(c.ac : ℂ) • relativeAverage S V₀ A c‖ ≤ 480*(S.L : ℝ)*α₁ := by
  obtain ⟨ρ,c_rep,hρ,hc_rep,hConstraint⟩ := retained_layerRepresentative_constraint_of_row_plaquettes G hGc h hh
  refine ⟨ρ,c_rep,hρ,hc_rep,?_⟩
  intro T hT hSize hRM m₁ R₁ ΩD Z hWide hWideF hZ U₀ U α₀ α₁ t hα₀ hα₀ρ hα₀c hα₁ hα₁c ht htρ
    hU₀ hU hEq hB₀ hB V₀ V A hA hLie u hu hAdm hMove hAx hData hSmall
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM := by omega
  have hRM₂' : 2*(T.L : ℝ) ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hU₀' : LatticeKappa.IsGField G V₀ := retained_plaquette_extension_gauge T Z U₀ hU₀
  have hU' : LatticeKappa.IsGField G V := retained_plaquette_extension_gauge T Z U hU
  have hLocal := retained_plaquette_admissibility_region (S := T) hG ΩD Z hZ hWideF hRM₂' U₀ α₀ hB₀
  have hP₀ := retained_plaquette_constraint_rows (S := T) hG ΩD Z hZ hWideF hRM U₀ α₀ hB₀
  have hP := retained_plaquette_constraint_rows (S := T) hG ΩD Z hZ hWideF hRM U α₀ hB
  have hFull := retained_plaquette_layer_data_continued (S := T) ΩD Z hWide hRM₂ U₀ U α₁ hα₁ hEq hData
  have hW : (AverageHolo.moveC V₀ (aC T • A)).gauge u = V := calc
    _ = (V.gauge (fun x => (u x)⁻¹)).gauge u := congrArg (fun F => F.gauge u) hMove.symm
    _ = V := by
      simpa only [inv_inv] using RelativeAverage.gauge_gauge_inv V (fun x => (u x)⁻¹)
  have H := hConstraint T hT hSize hRM₂ V₀ α₀ α₁ t hα₀ hα₀ρ hα₀c hα₁ hα₁c ht htρ hU₀' hP₀
    (T.ef ⁻¹' ΩD) hLocal A hA hLie u hu hAdm
  dsimp only at H
  rw [hW] at H
  obtain ⟨hId,hBound,_,_⟩ := H hU' hP hAx hFull hSmall
  exact ⟨hId,hBound⟩

/-- The physical positive-depth Landau correction on a support at the
continued reference field, with the actual compressed correction operators. -/
theorem retained_plaquette_landau_correction_with_residual_continued (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h)
    {B_R C_H C_ap : ℝ} (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2*((2*h+1 : ℕ) : ℝ)+16*((2*h+1 : ℕ) : ℝ)^4*B_R ≤ C_ap) :
    ∃ δ c_ap : ℝ, 0 < δ ∧ 0 < c_ap ∧
      ∀ (S : SeqDom), hS S = h → ∀ m : ℕ, 0 < m → m ≤ S.k →
      (∀ n, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k n) →
      8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      ∀ (m₁ R₁ : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α : ℝ),
      let T := S.truncate m
      let D := T.ef ⁻¹' ΩD
      let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
      WideDom T D → 0 ≤ α → (S.L : ℝ)^2*α ≤ δ →
      (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U₀ α →
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True,LogU,V₀,0,1,D⟩ : Data T N) →
      UnitMD T hG (⟨fun _ => True,LogU,V₀,0,1,D⟩ : Data T N) →
      GaugeStepOperatorProperties T hG ΩD V₀ B_R C_H →
      RetainedLandauCorrectionWithResidualAt S hG ΩD V₀ m c_ap C_ap
        (admissibilityRemainder T V₀) (RetainedGauge.Admissible T .mean V₀) := by
  obtain ⟨δC,c_ap,hδC,hc_ap,hCorr⟩ :=
    retainedLandauCorrectionAt_with_residual_uniform_of_local_plaquettes G hGc hG h hh hBR hCH hCap
  obtain ⟨δW,hδW,hWf⟩ := retained_plaquette_reference_transports G hGc h hh
  refine ⟨min δC δW,c_ap,lt_min hδC hδW,hc_ap,?_⟩
  intro S hS m hm hmk hSize hRM m₁ R₁ ΩD Z hZ U₀ α T D V₀ hWide hα hαδ hU hBase hK0 hKD hOps
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM₂ : 2*(T.L : ℝ) ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) := by
    change 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ)
    exact (show 2*(S.L : ℝ) ≤ 8*(S.L : ℝ)^2 by nlinarith).trans hRM
  have hZt := retained_plaquette_neighbourhood_truncate S m₁ R₁ m ΩD Z hZ
  have hBt := retained_plaquette_base_bounds_truncate S hG Z U₀ α m hBase
  have hLocal := retained_plaquette_admissibility_region (S := T) hG ΩD Z hZt hWide hRM₂ U₀ α hBt
  have hV₀ : LatticeKappa.IsGField G V₀ := retained_plaquette_extension_gauge S Z U₀ hU
  have hWG := hWf T hS hRM₂ hSize V₀ α hα (hαδ.trans (min_le_right _ _)) hV₀ D hLocal
  have hD (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ D :=
    hWide x x hx (by rw [dinf_self'']; omega)
  exact hCorr S hS m hm hmk hSize hRM ΩD V₀ α hα (hαδ.trans (min_le_left _ _)) hV₀ D hLocal hD
    (fun y hy x _ => AverageHolo.carrier_le_complexified G hGc hconn (hWG y hy x))
    (fun y hy x _ => G.unitary _ (hWG y hy x)) hK0 hKD hOps

/-- The original correction statement follows from its controlled residual. -/
theorem retained_plaquette_landau_correction_continued (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h)
    {B_R C_H C_ap : ℝ} (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2*((2*h+1 : ℕ) : ℝ)+16*((2*h+1 : ℕ) : ℝ)^4*B_R ≤ C_ap) :
    ∃ δ c_ap : ℝ, 0 < δ ∧ 0 < c_ap ∧
      ∀ (S : SeqDom), hS S = h → ∀ m : ℕ, 0 < m → m ≤ S.k →
      (∀ n, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k n) →
      8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      ∀ (m₁ R₁ : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α : ℝ),
      let T := S.truncate m
      let D := T.ef ⁻¹' ΩD
      let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
      WideDom T D → 0 ≤ α → (S.L : ℝ)^2*α ≤ δ →
      (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U₀ α →
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True,LogU,V₀,0,1,D⟩ : Data T N) →
      UnitMD T hG (⟨fun _ => True,LogU,V₀,0,1,D⟩ : Data T N) →
      GaugeStepOperatorProperties T hG ΩD V₀ B_R C_H →
      RetainedLandauCorrectionAt S hG ΩD V₀ m c_ap C_ap := by
  obtain ⟨δ,c_ap,hδ,hc_ap,hResidual⟩ :=
    retained_plaquette_landau_correction_with_residual_continued G hG hGc hconn h hh hBR hCH hCap
  refine ⟨δ,c_ap,hδ,hc_ap,?_⟩
  intro S hS m hm hmk hSize hRM m₁ R₁ ΩD Z hZ U₀ α T D V₀ hWide hα hαδ hU hBase hK0 hKD hOps
  refine RetainedLandauCorrectionWithResidualAt.toCorrection S hG ΩD V₀ m c_ap C_ap
    (admissibilityRemainder T V₀) (RetainedGauge.Admissible T .mean V₀) ?_ ?_
  · intro u hu
    have H := admissible_truncate_succ S (n := m - 1) (by omega) .mean V₀ u hu
    rwa [show m - 1 + 1 = m by omega] at H
  · exact hResidual S hS m hm hmk hSize hRM m₁ R₁ ΩD Z hZ U₀ α
      hWide hα hαδ hU hBase hK0 hKD hOps

/-- The Landau conclusion on the physical bonds of the support,
with the operators formed at the continued field. -/
def RetainedPlaquetteLandauSupportedAt (hG : G.LieInput) (ΩD : Set Torus) (U₀ U : Cfg)
    (ε B₂ : ℝ) : Prop :=
  ∃ (u : Fine → Matˣ) (A : Forms),
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ D[ΩD], u x = 1) ∧ RetainedGauge.Admissible S .mean U₀ u ∧
    (∀ μ x, A μ x ∈ G.lie) ∧ (∀ μ x, ¬SupportCont.BondOf D[ΩD] μ x → A μ x = 0) ∧
    (∀ μ x, SupportCont.BondOf D[ΩD] μ x →
      (U.gauge (fun x => (u x)⁻¹)) μ x = (AverageHolo.moveC U₀ (aC S • A)) μ x) ∧
    InLandauGauge S hG ΩD U₀ A ∧
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → SupportCont.BondOf D[ΩD] μ x →
      let a := sp S.L S.k j
      a * ‖A μ x‖ ≤ B₂*ε ∧
      (∀ ν : Fin 4, a^2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ B₂*ε) ∧
      a^3 * ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤ B₂*ε ∧
      a^3 * ‖Lap (aC S) U₀ (A μ) x‖ ≤ B₂*ε) ∧
    ∀ c : retainedLayerBonds S ΩD,
      relativeAverage S U₀ A c.val = constraintField S .mean (layerData S U) (layerData S U₀) c.val

/-- The three physical supported critical clauses for the same two fixed maps. -/
def RetainedPlaquetteCriticalSupportedConclusion (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms) (α a₅ B₅ : ℝ) : Prop :=
  let J := current (aC S) hG U
  let n := landauFieldNorm U (fun _ => 1)
  let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
  let n₃ := landauValueNorm (fun _ => 1) (-3)
  let P := piF1 hG D[ΩD]
  let Q := retainedLinearisingConstraint ΩD U
  let RD := RsD S hG (fun _ => True) LogU U 1 D[ΩD] ∘ₗ retainedFluctuationDs hG ΩD U
  let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
  let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
  let A₀ := retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀
  let A₁ := retainedDivergenceFixedSolution hG ΩD U J D F₁ H₁
  (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lie) → nb b ≤ a₅ →
    let A := A₀ b
    let V := AverageHolo.moveC U (aC S • A)
    A = A₁ b ∧ P A = A ∧ (∀ μ x, A μ x ∈ G.lie) ∧ RD A = 0 ∧ Q A = b ∧
      SupportedCriticalField S hG D[ΩD] (restrictSupport S D[ΩD] V) ∧
      n A + n₃ (P (Ds2 (aC S) U (D1 (aC S) U A))) + n₃ (P (fun i => Lap (aC S) U (A i))) ≤
        B₅*(α+nb b)) ∧
  (∀ A : Forms, P A = A → (∀ μ x, A μ x ∈ G.lie) → RD A = 0 → n A ≤ a₅ →
    SupportedCriticalField S hG D[ΩD] (restrictSupport S D[ΩD] (AverageHolo.moveC U (aC S • A))) →
    A = A₀ (Q A)) ∧
  (SupportedCriticalField S hG D[ΩD] (restrictSupport S D[ΩD] U) →
    retainedFluctuationCovariance hG ΩD U J J = 0 ∧ retainedSecondProjectedGreen hG ΩD U J J = 0 ∧ A₀ 0 = 0)

/-- Critical reconstruction on the support at the physical current of
the continued background. Both maps are the actual retained fixed maps. -/
def RetainedPlaquetteCriticalSupportedAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (α a₄ B_H C₆ a₅ B₅ : ℝ) : Prop :=
  let J := current (aC S) hG U
  let n := landauFieldNorm U (fun _ => 1)
  let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
  let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
  let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
  α ≤ a₄ / C₆ ∧
  (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) → n (H₀ b) ≤ B_H*nb b ∧ n (H₁ b) ≤ B_H*nb b) ∧
  ∃ (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms),
    (∀ A : Lie[hG], n A.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) ∧
    RetainedPlaquetteCriticalSupportedConclusion hG ΩD U D F₀ F₁ α a₅ B₅

/-- Point 36 at the common box and nonlinear constants. The support
branch takes the continuation as given on its base neighbourhood. -/
def RetainedPlaquetteFieldsTheorem (hG : G.LieInput) (L m₁ R₁ : ℕ) (ϱs cBox BBox : ℝ) : Prop :=
  ∃ c₅ B₂ a₄ B_H C₆ a₅ B₅ : ℝ,
    0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    ∀ (S : SeqDom), S.L = L → ∀ hm : m₁ ≤ S.mM,
    max ϱs (6*(L : ℝ)*R₁*(L : ℝ)^m₁) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
    10*S.L^m₁ < S.L^S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Cpf := retainedPlaquetteCoefficient L R₁ BBox
    let b := (20*(L : ℝ)+3*R₁)*(L : ℝ)^m₁*(L : ℝ)^3
    R₁ ≤ T.R ∧
    (∀ (U₀ : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → RegularField S hG U₀ α → b*α ≤ cBox →
      let a := Cpf*α
      (∀ m ≤ T.k, (T.truncate m).toDomSeq.RegWide G m₁ U₀ a Set.univ true) ∧
      (∀ (U : Config N (SequenceAverages.N0 S)) (δ : ℝ), 0 ≤ δ → RegularField S hG U a → InAxialGauge T .mean U₀ U →
        (∀ c, ‖((layerData T U c*(layerData T U₀ c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) →
        ((L : ℝ)^m₁+1)*a+δ ≤ c₅ → RetainedLandauGaugeAt T hG Set.univ U₀ U (a+δ) B₂) ∧
      (((L : ℝ)^m₁+1)*a ≤ a₅ → RetainedCriticalConfigurationsAt (S := T) hG U₀ a a₄ B_H C₆ a₅ B₅)) ∧
    (∀ (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      T.IsWide ΩD → SupportCollar T (T.ef ⁻¹' ΩD) →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM T 0) ∧
        ΩD = ⋃ c ∈ C, cell (sM T 0) c) →
      RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → b*α ≤ cBox →
        (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α →
        let a := Cpf*α
        let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
        (∀ m ≤ T.k, (T.truncate m).toDomSeq.RegWide G m₁ U₀' a
          (dirichletRegularSites (T.truncate m) ΩD) true) ∧
        (∀ (U : Config N (SequenceAverages.N0 S)) (δ : ℝ), 0 ≤ δ →
          (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
          RetainedBaseFieldBounds (S := S) hG Z U a →
          (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf (T.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
          let U' := retainedBaseGaugeExtension (S := S) Z U
          InAxialGauge T .mean U₀' U' →
          (∀ c : retainedLayerBonds T ΩD, ‖((layerData T U' c.val*(layerData T U₀' c.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) →
          ((L : ℝ)^m₁+1)*a+δ ≤ c₅ → RetainedPlaquetteLandauSupportedAt (S := T) hG ΩD U₀' U' (a+δ) B₂) ∧
        (((L : ℝ)^m₁+1)*a ≤ a₅ → RetainedPlaquetteCriticalSupportedAt (S := T) hG ΩD U₀' a a₄ B_H C₆ a₅ B₅))

/-- The whole-torus Landau and critical applications for any larger
grid, at the common constants of the two nonlinear theorems. -/
theorem retained_plaquette_fields_torus_reblocked {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ cBox BBox ρb : ℝ)
    (hcAvg : 0 < cAvg) (hBBox : 0 ≤ BBox)
    (hGauge : RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf cBox BBox)
    (hLandau : RetainedLandauGaugeTheorem hG S.L (S.L^P.size.m₁) P.size.R_sf ρb)
    (hCritical : RetainedCriticalConfigurationsTheorem hG S.L (S.L^P.size.m₁) P.size.R_sf ρb) :
    ∃ c₅ B₂ a₄ B_H C₆ a₅ B₅ : ℝ,
      0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    ∀ hm : P.size.m₁ ≤ S.mM,
      max ρb (6*(S.L : ℝ)*P.size.R_sf*(S.L : ℝ)^P.size.m₁) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      10*S.L^P.size.m₁ < S.L^S.mT →
    let T := retainedBaseReblock S P.size.m₁ hm (retained_base_cells hm)
    let Cpf := retainedPlaquetteCoefficient S.L P.size.R_sf BBox
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → RegularField S hG U₀ α →
      (20*(S.L : ℝ)+3*P.size.R_sf)*(S.L : ℝ)^P.size.m₁*(S.L : ℝ)^3*α ≤ cBox →
      let a := Cpf*α
      P.size.R_sf ≤ T.R ∧
      (∀ m : ℕ, (T.truncate m).toDomSeq.RegWide G P.size.m₁ U₀ a Set.univ true) ∧
      (∀ (U : Config N (SequenceAverages.N0 S)) (δ : ℝ), 0 ≤ δ → RegularField S hG U α →
        InAxialGauge T .mean U₀ U →
        (∀ c, ‖((layerData T U c*(layerData T U₀ c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) →
        ((S.L : ℝ)^P.size.m₁+1)*a+δ ≤ c₅ →
        RetainedLandauGaugeAt T hG Set.univ U₀ U (a+δ) B₂) ∧
      (((S.L : ℝ)^P.size.m₁+1)*a ≤ a₅ →
        RetainedCriticalConfigurationsAt (S := T) hG U₀ a a₄ B_H C₆ a₅ B₅) := by
  obtain ⟨c₅,B₂,hc₅,hB₂,hLandauAt⟩ := hLandau
  obtain ⟨a₄,B_H,C₆,a₅,B₅,ha₄,hBH,hC₆,ha₅,hB₅,hCritAt⟩ := hCritical
  refine ⟨c₅,B₂,a₄,B_H,C₆,a₅,B₅,hc₅,hB₂,ha₄,hBH,hC₆,ha₅,hB₅,?_⟩
  intro hm hRM hTor T Cpf U₀ α hα hU₀ hBox a
  have hProd : ((T.R*T.L^T.mM : ℕ) : ℝ) = ((S.R*S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hM : T.mM = P.size.m₁ := rfl
  have hRM' : 6*(T.L : ℝ)*P.size.R_sf*(T.L : ℝ)^T.mM ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) :=
    (le_max_right _ _).trans (hRM.trans_eq hProd.symm)
  have hρ : ρb ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) := (le_max_left _ _).trans (hRM.trans_eq hProd.symm)
  have hRegT : RegularField T hG U₀ α := hU₀
  obtain ⟨hR,hWide⟩ := retained_plaquette_fields_torus_truncations hG hGc hconn
    T P cPair cAvg c₆ cS θ ϱ cBox BBox hcAvg hBBox hGauge hM hRM' U₀ hα.le hRegT hBox
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have ha : 0 < a := mul_pos (zero_lt_one.trans_le hCpf) hα
  have hαa : α ≤ a := le_mul_of_one_le_left hα.le hCpf
  have hReg' := retained_regularField_mono hG T U₀ hαa hRegT
  have hRegWide (m : ℕ) : (T.truncate m).toDomSeq.RegWide G T.mM U₀ a Set.univ := by
    intro j hj x n hx hT
    obtain ⟨v,A,hv,hA,hD,_⟩ := hWide m j hj x n hx hT
    exact ⟨v,A,hv,hA,hD,fun h => by cases h⟩
  have hBase : RetainedBaseSettingTheorem (S := T) hG P cPair cAvg c₆ cS θ ϱ cBox BBox :=
    retained_base_pair_setting_of_box_bounds (S := T) hG hGc hconn P cPair cAvg c₆ cS θ ϱ
      hcAvg hBBox hGauge
  have hWideFull := (retained_plaquette_fields_torus_of_base hG T P cPair cAvg c₆ cS θ ϱ cBox BBox
    hM hBase hRM' U₀ hα.le hRegT hBox).2
  refine ⟨hR,hWide,?_,?_⟩
  · intro U δ hδ hU hAx hData hSmall
    exact hLandauAt T rfl le_rfl hR hρ hTor Set.univ (Or.inl rfl) (fun _ _ => Or.inl rfl)
      U₀ U a δ ha hδ hReg' (retained_regularField_mono hG T U hαa hU)
      (fun m _ => hRegWide m) hAx hData hSmall
  · intro hSmall
    exact hCritAt T rfl le_rfl hR hρ hTor U₀ a ha.le hReg' hWideFull
      (by
        change (((S.L^P.size.m₁ : ℕ) : ℝ) + 1)*a ≤ a₅
        simpa only [Nat.cast_pow] using hSmall)

/-- At the initial prefix the supported Landau construction uses the
physical logarithm only on the changed bonds of the support. -/
theorem retained_plaquette_landau_supported_initial {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S)))
      (U₀ U : Config N (SequenceAverages.N0 S)) (δ : ℝ),
      let T := S.truncate 0
      let W := S.ef ⁻¹' ΩD
      let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
      let U' := retainedBaseGaugeExtension (S := S) Z U
      W ⊆ Z → WideDom T W → RetainedPropagatorInvertible hG (S := T) ΩD U₀' →
      (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
      (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
      (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf W μ x → U μ x = U₀ μ x) →
      0 ≤ δ → δ ≤ r →
      (∀ μ x, SupportCont.BondOf W μ x →
        ‖((U μ x * (U₀ μ x)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) →
      RetainedPlaquetteLandauSupportedAt (S := T) hG ΩD U₀' U' δ (18*Real.pi) := by
  obtain ⟨r,hr,hInitial⟩ := retained_landau_initial_chart G hGc
  refine ⟨r,hr,?_⟩
  intro S ΩD Z U₀ U δ T W U₀' U' hWZ hWide hInv hU₀ hU hEq hδ hδr hData
  classical
  have hExt (V : Config N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
      (h : SupportCont.BondOf Z μ x) : retainedBaseGaugeExtension (S := S) Z V μ x = V μ x :=
    ite_eq_left h
  have hU₀' : LatticeKappa.IsGField G U₀' := retained_plaquette_extension_gauge S Z U₀ hU₀
  have hU' : LatticeKappa.IsGField G U' := retained_plaquette_extension_gauge S Z U hU
  have hOff (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : ¬SupportCont.BondOf W μ x) :
      U' μ x = U₀' μ x := retained_plaquette_extensions_eq_off (S := S) Z W U₀ U hEq μ x hx
  have hRatio (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      ‖((U' μ x * (U₀' μ x)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ := by
    by_cases h : SupportCont.BondOf W μ x
    · have hZ : SupportCont.BondOf Z μ x := ⟨hWZ h.1,hWZ h.2⟩
      change ‖((retainedBaseGaugeExtension (S := S) Z U μ x *
        (retainedBaseGaugeExtension (S := S) Z U₀ μ x)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ
      rw [hExt U μ x hZ,hExt U₀ μ x hZ]
      exact hData μ x h
    · simpa only [hOff μ x h,mul_inv_cancel,Units.val_one,sub_self,norm_zero] using hδ
  have hLData (c : LBond T) : ‖((layerData T U' c * (layerData T U₀' c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ := by
    have hc := truncate_zero_bond_scale S c
    rw [layerData_scale_zero (S := T) U' c hc,layerData_scale_zero (S := T) U₀' c hc]
    exact hRatio _ _
  obtain ⟨A,hA,hMove,hVal,hAvg⟩ := hInitial S U₀' U' δ hU₀' hU' hδr hLData
  have hAsupp (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : ¬SupportCont.BondOf W μ x) :
      A μ x = 0 := by
    let c := initialBond S μ x
    have h := congrFun hAvg c
    rw [relativeAverage_scale_zero (S := T) U₀' A c rfl,
      constraintField_scale_zero _ _ _ c rfl,
      layerData_scale_zero (S := T) U' c rfl,layerData_scale_zero (S := T) U₀' c rfl] at h
    change A μ (crd S 0 (S.ef x)) =
      (Complex.I*aC S)⁻¹ • LogM ((U' μ (crd S 0 (S.ef x)) * (U₀' μ (crd S 0 (S.ef x)))⁻¹ : Matˣ) : Mat) at h
    simpa only [crd_zero_emb,hOff μ x hx,mul_inv_cancel,Units.val_one,CoreLean.LogM_one,smul_zero] using h
  have hReg : RegionalGaugeBounds T U₀' A (18*Real.pi*δ) := by
    have h := zero_depth_regional_bound S U₀' hU₀' A (by positivity : 0 ≤ Real.pi/2*δ) hVal
    convert h using 1
    ring
  refine ⟨fun _ => 1,A,fun _ => G.carrier.one_mem,fun _ _ => rfl,admissible_one T .mean U₀',
    hA,hAsupp,?_,?_,?_,?_⟩
  · intro μ x _
    have hFine : aC T = aC S := rfl
    simp only [inv_one, Config.gauge, one_mul, mul_one,hFine]
    exact congrFun (congrFun hMove μ) x
  · exact landau_projection_truncate_zero S hG ΩD U₀' hWide hInv (Ds1 (aC T) U₀' A)
  · exact fun j hj μ x hx _ => hReg j hj μ x hx
  · exact fun c => congrFun hAvg c.val

end

end CoreLean.RetainedVariational
