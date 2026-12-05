import CoreLean.RetainedMinimalOrbitCover
import CoreLean.RetainedInteriorAveragesTruncation
import CoreLean.RetainedNearbyCritical

/-! Second-order regularity of the real variational class at the common
grid of the box and propagator estimates. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge LatticePaths WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The retained regularity region for a whole-torus Dirichlet domain
contains every fine site. -/
theorem retained_plaquette_fields_torus_region (S : SeqDom) :
    dirichletRegularSites S Set.univ = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨j, y⟩, ⟨⟨hj, hy⟩, hCell⟩, _⟩ := S.blocks_partition_fine (S.ef_mem_TL0 x)
  have ha := Lattices.sp_pos (k := S.k) S.Lpos j
  have hM : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  have hDist : dist (S.ef x) y ≤ sp S.L S.k j / 2 :=
    Metric.mem_closedBall.mp (S.mem_Δy.mp hCell).1
  refine ⟨j, hj, y, hy, ⟨y, Set.mem_univ _, ?_⟩, ?_⟩
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le
  · have hScaled := mul_le_mul_of_nonneg_right hM ha.le
    unfold sM
    linarith only [hDist, hScaled, ha]

omit [NeZero N] in
/-- The coefficient of the second-order wide-class bounds is monotone. -/
theorem retained_plaquette_fields_regWide_mono {G : GaugeGroup N} (S : SeqDom)
    (m : ℕ) (U : Cfg[S]) (Z : Set (Site (SequenceAverages.N0 S))) {a b : ℝ}
    (hab : a ≤ b) (hReg : S.toDomSeq.RegWide G m U a Z true) :
    S.toDomSeq.RegWide G m U b Z true := by
  intro j hj c s hc hZ
  obtain ⟨u, A, hu, hLink, hGrad, hSecond⟩ := hReg j hj c s hc hZ
  have hL : (0 : ℝ) < S.toDomSeq.L := by exact_mod_cast S.Lpos
  have hMul : ((s : ℝ) / (S.toDomSeq.L : ℝ)^j) * a ≤
      ((s : ℝ) / (S.toDomSeq.L : ℝ)^j) * b :=
    mul_le_mul_of_nonneg_left hab (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hL.le _))
  have hBound (n : ℕ) : ((s : ℝ) / (S.toDomSeq.L : ℝ)^j) * a / (S.toDomSeq.L : ℝ)^n ≤
      ((s : ℝ) / (S.toDomSeq.L : ℝ)^j) * b / (S.toDomSeq.L : ℝ)^n :=
    div_le_div_of_nonneg_right hMul (pow_nonneg hL.le _)
  refine ⟨u, A, hu, ?_, ?_, ?_⟩
  · intro μ z hz hz'
    obtain ⟨hLie, hEq, hVal⟩ := hLink μ z hz hz'
    exact ⟨hLie, hEq, hVal.trans (hBound j)⟩
  · intro μ ν z hz hμ hν hμν
    exact (hGrad μ ν z hz hμ hν hμν).trans (hBound (2 * j))
  · intro ht μ z hz
    exact (hSecond ht μ z hz).trans (hBound (3 * j))

theorem retainedBaseReblock_same (S : SeqDom) {m : ℕ} (h : m = S.mM) (hm : m ≤ S.mM)
    (hCells : RetainedBaseCells S m) : retainedBaseReblock S m hm hCells = S := by
  subst m
  cases S
  simp [retainedBaseReblock]

omit [NeZero N] in
/-- Second-order bounds transfer through the identity reblocking. -/
private theorem retainedBaseRegWideReblock_same {G : GaugeGroup N} (S : SeqDom) {m : ℕ}
    (h : m = S.mM) (hm : m ≤ S.mM) (hCells : RetainedBaseCells S m)
    (U : Cfg[S]) (a : ℝ)
    (hReg : let T := retainedBaseReblock S m hm hCells
      T.toDomSeq.RegWide G m U a (dirichletRegularSites T Set.univ) true) :
    S.toDomSeq.RegWide G S.mM U a Set.univ true := by
  subst m
  let T := retainedBaseReblock S S.mM hm hCells
  let T' : Blocks.DomSeq (SequenceAverages.N0 S) := T.toDomSeq
  have hd : T' = S.toDomSeq := by
    dsimp only [T', T]
    cases S
    simp [retainedBaseReblock, SeqDom.toDomSeq, SeqDom.ef]
    rfl
  have hReg' : T'.RegWide G S.mM U a (dirichletRegularSites T Set.univ) true := hReg
  rw [retained_plaquette_fields_torus_region, hd] at hReg'
  exact hReg'

omit [NeZero N] in
theorem retainedBase_univ_extension (S : SeqDom) (U : Cfg[S]) :
    retainedBaseGaugeExtension (S := S) Set.univ U = U := by
  funext i x
  simp [retainedBaseGaugeExtension]

/-- The second-order coefficient enlarged to include the original
plaquette and current bounds. -/
def retainedPlaquetteCoefficient (L R₁ : ℕ) (BBox : ℝ) : ℝ :=
  max 1 ((1 + (R₁ : ℝ) / 5) * BBox * (L : ℝ)^3)

omit [NeZero N] in
/-- The whole-torus part of the base setting gives second-order
regularity with the physical box coefficient before either nonlinear
theorem is applied. -/
theorem retained_plaquette_fields_torus_of_base {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ cBox BBox : ℝ)
    (hM : S.mM = P.size.m₁)
    (hBase : RetainedBaseSettingTheorem (S := S) hG P cPair cAvg c₆ cS θ ϱ cBox BBox)
    (hRM : 6 * (S.L : ℝ) * P.size.R_sf * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Cfg[S]) {α : ℝ} (hα : 0 ≤ α) (hReg : RegularField S hG U α)
    (hαBox : (20 * (S.L : ℝ) + 3 * P.size.R_sf) * (S.L : ℝ)^S.mM * (S.L : ℝ)^3 * α ≤ cBox) :
    P.size.R_sf ≤ S.R ∧
    S.toDomSeq.RegWide G S.mM U (retainedPlaquetteCoefficient S.L P.size.R_sf BBox * α)
      Set.univ true := by
  have hGrid : ∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
      Set.univ = ⋃ c ∈ C, cell (sM S 0) c := by
    refine ⟨_, Set.Subset.rfl, Set.univ_subset_iff.mp ?_ |>.symm⟩
    intro x _
    obtain ⟨c, hc, hx⟩ := cells_cover (sM_pos (S := S) 0) x
    exact Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩
  have hSep : 6 * (S.L : ℝ) * P.size.R_sf * (S.L : ℝ)^P.size.m₁ ≤
      ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by simpa only [← hM] using hRM
  have hSmall : (20 * (S.L : ℝ) + 3 * P.size.R_sf) * (S.L : ℝ)^P.size.m₁ *
      (S.L : ℝ)^3 * α ≤ cBox := by simpa only [← hM] using hαBox
  obtain ⟨hCells, hR, hWide, _, _⟩ := hBase hM.ge hSep Set.univ (Set.subset_univ _) hGrid
    Set.univ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _) U α hα
    (fun i x _ _ => hReg.1 i x) (retained_base_bounds_of_regular hG S U hα hReg) hSmall
  have hSame := retainedBaseReblock_same S hM.symm hM.ge hCells
  have hR' : P.size.R_sf ≤ S.R := by simpa only [hSame] using hR
  have hWide' : S.toDomSeq.RegWide G S.mM U (((1 + (P.size.R_sf : ℝ) / 5) * BBox *
      (S.L : ℝ)^3) * α) Set.univ true := by
    let T := retainedBaseReblock S P.size.m₁ hM.ge hCells
    let U' : Cfg[T] := retainedBaseGaugeExtension (S := S) Set.univ U
    let U₀ : Cfg[T] := U
    let a := ((1 + (P.size.R_sf : ℝ) / 5) * BBox * (S.L : ℝ)^3) * α
    have hu : U' = U₀ := retainedBase_univ_extension S U
    have hWideT : T.toDomSeq.RegWide G P.size.m₁ U' a (dirichletRegularSites T Set.univ) true := hWide
    rw [hu] at hWideT
    exact retainedBaseRegWideReblock_same S hM.symm hM.ge hCells U a hWideT
  exact ⟨hR', retained_plaquette_fields_regWide_mono S S.mM U Set.univ
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hα) hWide'⟩

omit [NeZero N] in
/-- Increasing the regularity constant preserves the regional field bounds. -/
theorem retained_regularField_mono {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (U : Cfg[S]) {α β : ℝ} (hαβ : α ≤ β) (hReg : RegularField S hG U α) :
    RegularField S hG U β := by
  refine ⟨hReg.1, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x hik hx
    exact ((hReg.2 j hj).1 i k x hik hx).trans (mul_le_mul_of_nonneg_right hαβ (sq_nonneg _))
  · intro i x hx hx'
    exact ((hReg.2 j hj).2 i x hx hx').trans
      (div_le_div_of_nonneg_right hαβ (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))

/-- Truncating the domains preserves the constants in the application
of the physical box estimate to the base setting. -/
theorem retained_plaquette_fields_torus_truncations {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ cBox BBox : ℝ)
    (hcAvg : 0 < cAvg) (hBBox : 0 ≤ BBox)
    (hGauge : RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf cBox BBox)
    (hM : S.mM = P.size.m₁)
    (hRM : 6 * (S.L : ℝ) * P.size.R_sf * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Cfg[S]) {α : ℝ} (hα : 0 ≤ α) (hReg : RegularField S hG U α)
    (hαBox : (20 * (S.L : ℝ) + 3 * P.size.R_sf) * (S.L : ℝ)^S.mM * (S.L : ℝ)^3 * α ≤ cBox) :
    P.size.R_sf ≤ S.R ∧
    (∀ m : ℕ, (S.truncate m).toDomSeq.RegWide G S.mM U
      (retainedPlaquetteCoefficient S.L P.size.R_sf BBox * α) Set.univ true) := by
  have hAll (m : ℕ) :
      P.size.R_sf ≤ S.R ∧ (S.truncate m).toDomSeq.RegWide G S.mM U
        (retainedPlaquetteCoefficient S.L P.size.R_sf BBox * α) Set.univ true := by
    let T := S.truncate m
    have hBase : RetainedBaseSettingTheorem (S := T) hG P cPair cAvg c₆ cS θ ϱ cBox BBox :=
      retained_base_pair_setting_of_box_bounds (S := T) hG hGc hconn P cPair cAvg c₆ cS θ ϱ
        hcAvg hBBox hGauge
    exact retained_plaquette_fields_torus_of_base hG T P cPair cAvg c₆ cS θ ϱ cBox BBox
      hM hBase hRM U hα (RetainedInteriorAveragesTruncation.regularField_truncate S hG U hReg m) hαBox
  exact ⟨(hAll S.k).1, fun m => (hAll m).2⟩

/-- The torus part of the plaquette-fields lemma, with the Landau and
critical conclusions at their actual coefficient and source. -/
theorem retained_plaquette_fields_torus {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ cBox BBox ρb : ℝ)
    (hcAvg : 0 < cAvg) (hBBox : 0 ≤ BBox)
    (hGauge : RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf cBox BBox)
    (hLandau : RetainedLandauGaugeTheorem hG S.L (S.L ^ P.size.m₁) P.size.R_sf ρb)
    (hCritical : RetainedCriticalConfigurationsTheorem hG S.L (S.L ^ P.size.m₁) P.size.R_sf ρb) :
    ∃ c₅ B₂ a₄ B_H C₆ a₅ B₅ : ℝ,
      0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    let Cpf := retainedPlaquetteCoefficient S.L P.size.R_sf BBox
    S.mM = P.size.m₁ →
    max (6 * (S.L : ℝ) * P.size.R_sf * (S.L : ℝ)^S.mM) ρb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U₀ : Cfg[S]) (α : ℝ), 0 < α → RegularField S hG U₀ α →
      (20 * (S.L : ℝ) + 3 * P.size.R_sf) * (S.L : ℝ)^S.mM * (S.L : ℝ)^3 * α ≤ cBox →
      let a := Cpf * α
      (∀ m : ℕ, (S.truncate m).toDomSeq.RegWide G S.mM U₀ a Set.univ true) ∧
      (∀ (U : Cfg[S]) (δ : ℝ), 0 ≤ δ → RegularField S hG U α →
        InAxialGauge S .mean U₀ U →
        (∀ c, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
        ((S.L : ℝ)^S.mM + 1) * a + δ ≤ c₅ →
        RetainedLandauGaugeAt S hG Set.univ U₀ U (a + δ) B₂) ∧
      (((S.L : ℝ)^S.mM + 1) * a ≤ a₅ →
        RetainedCriticalConfigurationsAt hG U₀ a a₄ B_H C₆ a₅ B₅) := by
  obtain ⟨c₅, B₂, hc₅, hB₂, hLandauAt⟩ := hLandau
  obtain ⟨a₄, B_H, C₆, a₅, B₅, ha₄, hBH, hC₆, ha₅, hB₅, hCriticalAt⟩ := hCritical
  refine ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, ?_⟩
  intro Cpf hM hRM hTor U₀ α hα hReg hBox
  let a := Cpf * α
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have ha : 0 < a := mul_pos (zero_lt_one.trans_le hCpf) hα
  have hαa : α ≤ a := le_mul_of_one_le_left hα.le hCpf
  have hReg' := retained_regularField_mono hG S U₀ hαa hReg
  obtain ⟨hR, hWide⟩ := retained_plaquette_fields_torus_truncations hG hGc hconn
    S P cPair cAvg c₆ cS θ ϱ cBox BBox hcAvg hBBox hGauge hM
    ((le_max_left _ _).trans hRM) U₀ hα.le hReg hBox
  have hM' : S.L ^ P.size.m₁ ≤ S.L ^ S.mM := by rw [hM]
  have hρ : ρb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_right _ _).trans hRM
  have hRegWide (m : ℕ) :
      (S.truncate m).toDomSeq.RegWide G S.mM U₀ a Set.univ := by
    intro j hj x n hx hT
    obtain ⟨v, A, hv, hA, hD, _⟩ := hWide m j hj x n hx hT
    exact ⟨v, A, hv, hA, hD, fun h => by cases h⟩
  refine ⟨hWide, ?_, ?_⟩
  · intro U δ hδ hU hAx hData hSmall
    exact hLandauAt S rfl hM' hR hρ hTor Set.univ (Or.inl rfl) (fun _ _ => Or.inl rfl)
      U₀ U a δ ha hδ hReg' (retained_regularField_mono hG S U hαa hU)
      (fun m _ => hRegWide m) hAx hData hSmall
  · intro hSmall
    have hBase := retained_base_pair_setting_of_box_bounds (S := S) hG hGc hconn
      P cPair cAvg c₆ cS θ ϱ hcAvg hBBox hGauge
    have hWideFull := (retained_plaquette_fields_torus_of_base hG S P cPair cAvg c₆ cS θ ϱ cBox BBox
      hM hBase ((le_max_left _ _).trans hRM) U₀ hα.le hReg hBox).2
    exact hCriticalAt S rfl hM' hR hρ hTor U₀ a ha.le hReg' hWideFull
      (by simpa only [Nat.cast_pow] using hSmall)

end

end CoreLean.RetainedVariational
