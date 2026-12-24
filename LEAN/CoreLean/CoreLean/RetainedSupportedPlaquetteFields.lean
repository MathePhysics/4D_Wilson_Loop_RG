module

public import CoreLean.RetainedSupportedCriticalTorus
public import CoreLean.RetainedPlaquetteFieldsLandau
public import CoreLean.RetainedMinimalOrbitCover

@[expose] public section

/-! The Landau and critical plaquette conclusions on one physical grid. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge RetainedGauge
  BlockFormDirichlet SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

/-- The physical nonlinear reconstruction at a fixed box grid, including
its full-torus specialization with the same two maps. -/
def RetainedPlaquetteCriticalOnGrid (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρ c BBox a₄ B_H C₆ a₅ B₅ : ℝ) : Prop :=
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
      ρ ≤ RM[S] → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ (Ω : Set (Torus[S])), S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ (Z : Set (Fine[S])), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    let V := retainedBaseGaugeExtension (S := S) Z U
    let a := retainedPlaquetteCoefficient L R₁ BBox * α
    ((L : ℝ)^m₁ + 1) * a ≤ a₅ →
    RetainedPlaquetteCriticalSupportedAt hG Ω V a a₄ B_H C₆ a₅ B₅ ∧
      (Ω = Set.univ → RetainedCriticalConfigurationsAt hG V a a₄ B_H C₆ a₅ B₅)

/-- Uniform nonlinear critical reconstruction on a grid above a given scale. -/
def RetainedPlaquetteCriticalProvider (hG : G.LieInput) (L mMin : ℕ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (m₁ R₁ : ℕ)
    (ρ c cBox BBox a₄ B_H C₆ a₅ B₅ : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ P.size.m₁ ≤ m₁ ∧ P.size.R_sf = R₁ ∧
    0 < c ∧ 0 < cBox ∧ 0 ≤ BBox ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    RetainedBaseBoxGaugeAt hG L m₁ R₁ cBox BBox ∧
    RetainedPlaquetteCriticalOnGrid hG L m₁ R₁ ρ c BBox a₄ B_H C₆ a₅ B₅

/-- Keep a second theorem, such as the strict zero-data action comparison,
on the same selected grid as the nearby reconstruction. -/
def RetainedPlaquetteCriticalProviderWith (hG : G.LieInput) (L mMin : ℕ)
    (onGrid : ℕ → ℕ → Prop) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (m₁ R₁ : ℕ)
    (ρ c cBox BBox a₄ B_H C₆ a₅ B₅ : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ P.size.m₁ ≤ m₁ ∧ P.size.R_sf = R₁ ∧
    0 < c ∧ 0 < cBox ∧ 0 ≤ BBox ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    RetainedBaseBoxGaugeAt hG L m₁ R₁ cBox BBox ∧
    onGrid m₁ R₁ ∧ RetainedPlaquetteCriticalOnGrid hG L m₁ R₁ ρ c BBox a₄ B_H C₆ a₅ B₅

private theorem plaquette_grid_cast {L L' : ℕ} (e : L = L')
    (P : RetainedPropagatorCorollaryParameters L) (hL : 1 < (L : ℝ)) (m : ℕ)
    (hm : P.size.m₁ ≤ m) :
    let Q : RetainedPropagatorCorollaryParameters L' := e ▸ retainedBaseCommonParameters hL P m
    Q.size.m₁ = m ∧ Q.size.R_sf = P.size.R_sf := by
  subst L'
  exact ⟨max_eq_right hm,rfl⟩

/-- The same choices give the plaquette-fields theorem on the torus and
on a continued support. Its critical input uses the actual fixed maps. -/
theorem retained_plaquette_fields_of_critical_provider_with (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    (onGrid : ℕ → ℕ → Prop)
    (hCritical : ∀ m ≥ mMin, RetainedPlaquetteCriticalProviderWith hG R.L m onGrid) :
    ∃ (m₁ R₁ : ℕ) (ρ cBox BBox : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < ρ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      onGrid m₁ R₁ ∧ RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ρ cBox BBox := by
  obtain ⟨mW,ρL,c₅,B₂,_,hρL,hc₅,hB₂,hLandau⟩ := retained_plaquette_fields_supported_landau R G hG hGc hconn
  obtain ⟨P,m₁,R₁,ρC,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hBox,hOnGrid,hCrit⟩ :=
    hCritical (max mMin mW) (le_max_left _ _)
  let ρ := max ρC ρL
  let b := (20 * (R.L : ℝ) + 3 * R₁) * (R.L : ℝ)^m₁ * (R.L : ℝ)^3
  let cBox' := min cBox (b * c)
  have hLp : 0 < (R.L : ℝ) := by exact_mod_cast R.Lpos
  have hb : 0 < b := by dsimp only [b]; positivity
  have hcBox' : 0 < cBox' := lt_min hcBox (mul_pos hb hc)
  have hBox' : RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox' BBox := by
    intro k j hj B M hM hEq width sites enlarged a₀ a U α hα hSmall hU hP hJ
    exact hBox k j hj B M hM hEq U α hα (hSmall.trans (min_le_left _ _)) hU hP hJ
  refine ⟨m₁,R₁,ρ,cBox',BBox,(le_max_left _ _).trans hmMin,hm₁,hR₁,
    hρL.trans_le (le_max_right _ _),hcBox',hBBox,hBox',hOnGrid,c₅,B₂,a₄,B_H,C₆,a₅,B₅,
    hc₅,hB₂,ha₄,hBH,hC₆,ha₅,hB₅,?_⟩
  intro S hSL hm hSep hTor T Cpf b'
  have hL : 1 < (R.L : ℝ) := by
    have := R.three_le_L
    exact_mod_cast (show 1 < R.L by omega)
  let Q : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ retainedBaseCommonParameters hL P m₁
  obtain ⟨hQM,hQR⟩ := plaquette_grid_cast hSL.symm P hL m₁ hmP
  change Q.size.m₁ = m₁ at hQM
  have hQR' : Q.size.R_sf = R₁ := hQR.trans hRP
  have hBoxQ : RetainedBaseBoxGaugeAt hG S.L Q.size.m₁ Q.size.R_sf cBox BBox := by
    rw [hQM,hQR',hSL]
    exact hBox
  have hLand := hLandau S hSL Q (by rw [hQM]; exact (le_max_right _ _).trans hmMin)
    (by rw [hQR',hSL]; exact hR₁) 1 1 1 1 1 1 cBox BBox zero_lt_one hBBox hBoxQ
  dsimp only at hLand
  rw [hQM,hQR'] at hLand
  have hSepL : max ρL (6 * (S.L : ℝ) * R₁ * (S.L : ℝ)^m₁) ≤ RM[S] := by
    have H : max ρL (6 * (R.L : ℝ) * R₁ * (R.L : ℝ)^m₁) ≤ RM[S] :=
      max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hSep)) ((le_max_right _ _).trans hSep)
    simpa only [hSL] using H
  have hRT : RM[T] = RM[S] := by
    exact_mod_cast retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hR : R₁ ≤ T.R := by
    have hSpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hM : 0 < (S.L : ℝ)^m₁ := pow_pos hSpos _
    have hLr : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hMul := (le_max_right ρL _).trans hSepL
    rw [← hRT] at hMul
    rw [Nat.cast_mul,Nat.cast_pow,show T.L = S.L from rfl,show T.mM = m₁ from rfl] at hMul
    have h := (le_of_mul_le_mul_right hMul hM)
    exact_mod_cast (show (R₁ : ℝ) ≤ T.R from
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)).trans h)
  have hTorus16 : 16 ≤ ellT T.L T.mT := by
    have h10 : 10 < S.L ^ S.mT := (Nat.le_mul_of_pos_right 10 (pow_pos S.Lpos _)).trans_lt hTor
    have h16 : 16 ≤ 2 * S.L ^ S.mT := by omega
    unfold ellT
    exact_mod_cast h16
  have hρCT : ρC ≤ RM[T] :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans hSep)).trans_eq hRT.symm
  refine ⟨hR,?_,?_⟩
  · intro U₀ α hα hReg hBoxα a
    have ha : 0 ≤ a := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hα.le
    have hΩ : T.IsWide (Set.univ : Set (Torus[T])) := Or.inl rfl
    have hCollar : SupportCollar T (T.ef ⁻¹' (Set.univ : Set (Torus[T]))) :=
      fun _ _ _ _ => Set.mem_univ _
    have hGrid : ∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧
        Set.univ = ⋃ x ∈ C, cell (sM T 0) x := by
      refine ⟨_,Set.Subset.rfl,Set.eq_univ_iff_forall.mpr ?_ |>.symm⟩
      intro x
      have hs : 0 < sM T 0 := by
        unfold sM
        exact mul_pos (by exact_mod_cast pow_pos T.Lpos T.mM) (Lattices.sp_pos T.Lpos 0)
      obtain ⟨z,hz,hxz⟩ := cells_cover hs x
      exact Set.mem_iUnion₂.mpr ⟨z,hz,hxz⟩
    have hZ : RetainedBaseNeighbourhood S m₁ R₁ (Set.univ : Set (Torus[S])) Set.univ :=
      fun _ _ _ _ _ _ _ _ => Set.mem_univ _
    have hU₀ : ∀ i x, SupportCont.BondOf Set.univ i x → U₀ i x ∈ G.carrier := fun i x _ => hReg.1 i x
    have hBase := retained_base_bounds_of_regular hG S U₀ hα.le hReg
    have hSmall : α ≤ c := (le_of_mul_le_mul_left
      (hBoxα.trans (min_le_right _ _) : b * α ≤ b * c) hb)
    have hBoxα₀ : (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox := by
      rw [hSL]
      exact hBoxα.trans (min_le_left _ _)
    obtain ⟨_,hWide,hLandauAt⟩ := hLand hm hSepL hTor Set.univ Set.univ hΩ hCollar hGrid hZ U₀ α hα
      hBoxα₀ hU₀ hBase
    have hExt := retainedBase_univ_extension S U₀
    have hCritAt := hCrit T hSL rfl hρCT hTorus16 hTor Set.univ hΩ hCollar hGrid Set.univ hZ U₀ α hα.le hSmall hU₀ hBase
    refine ⟨?_,?_,?_⟩
    · intro m _
      have H := hWide m
      simp only [hExt,hSL] at H
      change (T.truncate m).toDomSeq.RegWide G m₁ U₀ a (dirichletRegularSites (T.truncate m) Set.univ) true at H
      rwa [retained_plaquette_fields_torus_region (T.truncate m)] at H
    · intro U δ hδ hRegU hAx hRatio hBudget
      have hExtU := retainedBase_univ_extension S U
      have hBaseU : RetainedBaseFieldBounds (S := S) hG Set.univ U
          (retainedPlaquetteCoefficient S.L R₁ BBox * α) := by
        simpa only [hSL] using retained_base_bounds_of_regular hG S U ha hRegU
      have hLandauAt' := hLandauAt U δ hδ (fun i x _ => hRegU.1 i x) hBaseU
        (fun i x _ hOff => (hOff ⟨Set.mem_univ _,Set.mem_univ _⟩).elim)
      simp only [hExt,hExtU,hSL] at hLandauAt'
      exact retained_plaquette_landau_torus_of_supported (S := T) hG U₀ U
        (hLandauAt' hAx (fun c => hRatio c.val) hBudget)
    · intro hBudget
      have H : RetainedCriticalConfigurationsAt (S := T) hG
          (retainedBaseGaugeExtension (S := T) Set.univ U₀) a a₄ B_H C₆ a₅ B₅ := (hCritAt hBudget).2 rfl
      rwa [retainedBase_univ_extension T U₀] at H
  · intro Ω Z hΩ hCollar hGrid hZ U₀ α hα hBoxα hU₀ hBase a V₀
    have hBoxα₀ : (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox := by
      rw [hSL]
      exact hBoxα.trans (min_le_left _ _)
    have hSmall : α ≤ c := le_of_mul_le_mul_left (hBoxα.trans (min_le_right _ _) : b * α ≤ b * c) hb
    obtain ⟨_,hWide,hLandauAt⟩ := hLand hm hSepL hTor Ω Z hΩ hCollar hGrid hZ U₀ α hα
      hBoxα₀ hU₀ hBase
    have hCritAt := hCrit T hSL rfl hρCT hTorus16 hTor Ω hΩ hCollar hGrid Z hZ U₀ α hα.le hSmall hU₀ hBase
    refine ⟨?_,?_,fun hSmall => (hCritAt hSmall).1⟩
    · intro m _
      simpa only [hSL] using hWide m
    · intro U δ hδ hU hBaseU hEq V hAx hRows hBudget
      have hBaseU' : RetainedBaseFieldBounds (S := S) hG Z U
          (retainedPlaquetteCoefficient S.L R₁ BBox * α) := by
        simpa only [hSL] using hBaseU
      simpa only [hSL] using hLandauAt U δ hδ hU hBaseU' hEq hAx hRows (by simpa only [hSL] using hBudget)

/-- Landau and critical plaquette fields on the common grid. -/
theorem retained_plaquette_fields_of_critical_provider (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    (hCritical : ∀ m ≥ mMin, RetainedPlaquetteCriticalProvider hG R.L m) :
    ∃ (m₁ R₁ : ℕ) (ρ cBox BBox : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < ρ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ρ cBox BBox := by
  have hProvider (m : ℕ) (hm : mMin ≤ m) : RetainedPlaquetteCriticalProviderWith hG R.L m (fun _ _ => True) := by
    obtain ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hM,hM₂,hR,hPM,hPR,hc,hBox,hBBox,
      ha₄,hBH,hC₆,ha₅,hB₅,hGauge,hAt⟩ := hCritical m hm
    exact ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hM,hM₂,hR,hPM,hPR,hc,hBox,hBBox,
      ha₄,hBH,hC₆,ha₅,hB₅,hGauge,trivial,hAt⟩
  obtain ⟨m₁,R₁,ρ,cBox,BBox,hm₁,hm₂,hR,hρ,hc,hBBox,hGauge,_,hFields⟩ :=
    retained_plaquette_fields_of_critical_provider_with R hG hGc hconn mMin (fun _ _ => True) hProvider
  exact ⟨m₁,R₁,ρ,cBox,BBox,hm₁,hm₂,hR,hρ,hc,hBBox,hGauge,hFields⟩

end

end CoreLean.RetainedVariational
