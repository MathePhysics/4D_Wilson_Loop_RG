module

public import CoreLean.RetainedSupportAxialLocality
public import CoreLean.RetainedSupportComparison
public import CoreLean.RetainedSupportMovedMinimiser
public import CoreLean.RetainedSupportAscent

@[expose] public section

/-! Comparison of nested minimisers using the physical supported move. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete BlockFormDirichlet LatticeKappa RelativeAverage SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Rows[" S "]" => LBond S → Mat

/-- Choose the full support if the first field covers its required
neighbourhood, and the inner domain otherwise. Both choices provide the
Dirichlet geometry and the actual region on which the base is read. -/
theorem retained_comparison_dirichlet_domain (S : SeqDom) (m R₁ R₂ : ℕ)
    (hm : 2 ≤ m) (hM : S.mM = m) (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Torus[S])) (W₁ : Set (Fine[S])) (hW : RetainedSupportWideCollar S m R₂ W)
    (hGrid : ∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
      W = ⋃ x ∈ C, cell (sM S 0) x) :
    ∃ (Ω : Set (Torus[S])) (Z : Set (Fine[S])), S.IsWide Ω ∧ SupportCollar S (S.ef ⁻¹' Ω) ∧ Ω ⊆ W ∧
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) ∧
      RetainedBaseNeighbourhood S m R₁ Ω Z ∧
      (RetainedBaseNeighbourhood S m R₁ W W₁ → Ω = W ∧ Z = W₁) ∧
      (¬ RetainedBaseNeighbourhood S m R₁ W W₁ → Ω = retainedSupportInner S m R₁ W ∧ Z = S.ef ⁻¹' W) := by
  let I := retainedSupportInner S m R₁ W
  have hI : S.IsWide I := retained_support_inner_wide S m R₁ R₂ (by omega) hR₂ W hW
  have hIW : I ⊆ W := retained_support_inner_subset S m R₁ W
  have hWI : S.IsWide W := by
    rcases hI with he | h
    · exact Or.inl (Set.eq_univ_of_forall fun x => hIW (he.symm ▸ Set.mem_univ x))
    · exact Or.inr fun x hx => hIW (h x hx)
  have hCollar (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω) : SupportCollar S (S.ef ⁻¹' Ω) :=
    fun x y hy hx => retained_nested_wide_margin Ω hΩ y hy (S.ef x) hx
  by_cases hZ : RetainedBaseNeighbourhood S m R₁ W W₁
  · exact ⟨W,W₁,hWI,hCollar W hWI,Set.Subset.rfl,hGrid,hZ,fun _ => ⟨rfl,rfl⟩,fun h => (h hZ).elim⟩
  · have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hPow : (9 : ℝ) ≤ (S.L : ℝ)^m := by
      calc
        _ ≤ (S.L : ℝ)^2 := by nlinarith only [hL]
        _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S.L) hm
    have ha : 4 * a0 S < (S.L : ℝ)^m * a0 S :=
      mul_lt_mul_of_pos_right ((by norm_num : (4 : ℝ) < 9).trans_le hPow) (a0_pos S)
    have hSpace : sM S 0 = (S.L : ℝ)^m * a0 S := by
      simp only [sM,Nat.cast_pow,hM,sp,a0,pow_zero,one_mul,mul_one]
    have hGridI := retained_support_inner_grid S m R₁ W
    change ∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) ((S.L : ℝ)^m * a0 S) ∧
      I = ⋃ x ∈ C, cell ((S.L : ℝ)^m * a0 S) x at hGridI
    rw [← hSpace] at hGridI
    exact ⟨I,S.ef ⁻¹' W,hI,hCollar I hI,hIW,hGridI,
      retained_support_inner_neighbourhood_of_spacing S m R₁ R₂ ha hR₂ hSep W hW,
      fun h => (hZ h).elim,fun _ => ⟨rfl,rfl⟩⟩

private theorem comparison_cast_set_mem {n n' : ℕ} (e : n = n') (Z : Set (Site n)) (x : Site n') :
    x ∈ (e ▸ Z : Set (Site n')) ↔ (e.symm ▸ x : Site n) ∈ Z := by
  subst n'
  rfl

private theorem comparison_cast_bond_mem {n n' : ℕ} (e : n = n') (Z : Set (Site n))
    (i : Fin 4) (x : Site n') :
    x ∈ bondsOf (e ▸ Z : Set (Site n')) i ↔ (e.symm ▸ x : Site n) ∈ bondsOf Z i := by
  subst n'
  rfl

/-- The first supported field supplies an actual continuation on the
neighbourhood selected for the second Dirichlet problem. -/
theorem retained_comparison_reference_on_neighbourhood (S T : SeqDom) (hG : G.LieInput)
    (hL : S.L = T.L) (hk : S.k = T.k) (hT : S.mT = T.mT)
    (m R₁ R₂ : ℕ) (hm : 2 ≤ m) (hM : T.mM = m) (hR₂ : T.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (T.L : ℝ)^m * T.L ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (W₁ : Set (Fine[S])) (W₀ : Set (Torus[T])) (hW : RetainedSupportWideCollar T m R₂ W₀)
    (hGrid : ∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧
      W₀ = ⋃ x ∈ C, cell (sM T 0) x)
    (U : SupportedConfig S W₁ N) (α : ℝ) (hReg : SupportedRegularField S hG W₁ U α) :
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let W₁' : Set (Fine[T]) := e ▸ W₁
    let V₀ : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    ∃ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (V : Cfg[T]),
      T.IsWide Ω ∧ SupportCollar T (T.ef ⁻¹' Ω) ∧ Ω ⊆ W₀ ∧
      (∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ Ω = ⋃ x ∈ C, cell (sM T 0) x) ∧
      RetainedBaseNeighbourhood T m R₁ Ω Z ∧ IsGField G V ∧ RetainedBaseFieldBounds hG Z V α ∧
      W ⊆ Z ∧ retainedBaseGaugeExtension (S := T) Z V = V ∧ V = V₀ ∧
      (RetainedBaseNeighbourhood T m R₁ W₀ W₁' → Ω = W₀) ∧
      (¬ RetainedBaseNeighbourhood T m R₁ W₀ W₁' → Ω = retainedSupportInner T m R₁ W₀) := by
  classical
  intro e W W₁' V₀ hNest hSub
  obtain ⟨Ω,Z,hWide,hCollar,hΩ,hGridΩ,hRegion,hFull,hInner⟩ :=
    retained_comparison_dirichlet_domain T m R₁ R₂ hm hM hR₂ hSep W₀ W₁' hW hGrid
  let V₁ := supportedConfigValue S W₁ U
  have hV₁ : IsGField G V₁ := supportedConfigValue_isGField S G W₁ U hReg.1
  have hV₀ (i : Fin 4) (x : Fine[T]) : V₀ i x ∈ G.carrier := by
    change ((e ▸ V₁ : Cfg[T]) i x) ∈ G.carrier
    rw [comparison_cast_config_apply e]
    exact hV₁ i _
  have hWZ (x : Fine[T]) (hx : x ∈ Z) : (e.symm ▸ x : Fine[S]) ∈ W₁ := by
    by_cases hH : RetainedBaseNeighbourhood T m R₁ W₀ W₁'
    · have hx' : x ∈ W₁' := by rwa [← (hFull hH).2]
      exact (comparison_cast_set_mem e W₁ x).mp hx'
    · have hx' : x ∈ T.ef ⁻¹' W₀ := by rwa [← (hInner hH).2]
      exact hSub x hx'
  have hW' (x : Fine[T]) (hx : x ∈ W₁') : (e.symm ▸ x : Fine[S]) ∈ W₁ :=
    (comparison_cast_set_mem e W₁ x).mp hx
  have hRaw : RetainedBaseFieldBounds hG W₁' V₀ α := by
    have hRegZ := retained_comparison_restrict_regular S T hG hL hk hT W₁ W₁' V₁ α
      hReg.2 (fun i x _ => hV₁ i x) hNest hW'
    exact retained_support_bounds_of_restriction hG T W₁' V₀ hRegZ
  have hRegion' : RetainedBaseNeighbourhood T m R₁ Ω W₁' := by
    intro j hj y hy hy' hv x hx
    exact (comparison_cast_set_mem e W₁ x).mpr (hWZ x (hRegion j hj y hy hy' hv x hx))
  have hSubset : W ⊆ W₁' := fun x hx => (comparison_cast_set_mem e W₁ x).mpr (hSub x hx)
  have hExt : retainedBaseGaugeExtension (S := T) W₁' V₀ = V₀ := by
    funext i x
    by_cases hx : x ∈ bondsOf W₁' i
    · exact ite_eq_left hx
    · have hNot : (i,(e.symm ▸ x : Fine[S])) ∉ supportBondSet S W₁ :=
        fun hin => hx ((comparison_cast_bond_mem e W₁ i x).mpr hin)
      have hOne : V₀ i x = 1 := (comparison_cast_config_apply e V₁ i x).trans (dif_neg hNot)
      exact (ite_eq_right hx).trans hOne.symm
  exact ⟨Ω,W₁',V₀,hWide,hCollar,hΩ,hGridΩ,hRegion',hV₀,hRaw,hSubset,hExt,rfl,
    fun h => (hFull h).1,fun h => (hInner h).1⟩

/-- The restricted first field is already a second minimiser, and
inherits the improved bounds needed to form its background chart. -/
theorem retained_comparison_base_in_orbit (S T : SeqDom) (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT)
    (W₁ : Set (Fine[S])) (W : Set (Fine[T])) (U : Cfg[S])
    (hW₁ : SupportCollar S W₁) (hW : SupportCollar T W)
    (hRM₁ : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (aV0 α : ℝ) (hCritical : SupportedCriticalField S hG W₁ (restrictSupport S W₁ U))
    (hBounds : RetainedBaseFieldBounds hG W₁ U aV0)
    (hLinks : ∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) :
    let hN := retained_comparison_lattice_size S T hL hk hm
    let U' : Cfg[T] := hN ▸ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (hN ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (hN.symm ▸ x : Fine[S]) ∈ W₁) →
    RetainedSupportedMinimalOrbitAt hG T W V₀ aV0 α →
    SupportedMinimalField T hG W aV0 V₀ (restrictSupport T W U') ∧
      SupportedRegularField T hG W (restrictSupport T W U') α := by
  intro hN U' V₀ hNest hSub hOrbit
  have hCrit := retained_comparison_restrict_critical S T hG hL hk hm W₁ W U
    hW₁ hW hRM₁ hRM hNest hCritical
  have hReg := retained_comparison_restrict_regular S T hG hL hk hm W₁ W U aV0 hBounds hLinks hNest hSub
  have hData : restrictSupport T W U' ∈ SupportedDataFibre T W V₀ :=
    fun c hc => supportSetting_restricted_data T W hW hRM U' c hc
  exact ⟨hOrbit.minimum_of_critical _ hData hReg hCrit,hOrbit.regular_of_critical hComplex _ hData hReg hCrit⟩

/-- The three comparison clauses for the chart selected on the nested
physical sequence. -/
def RetainedSupportComparisonAt (T : SeqDom) (hG : G.LieInput)
    (W₀ : Set (Torus[T])) (W₁' : Set (Fine[T])) (m₁ R₁ : ℕ)
    (Ω : Set (Torus[T])) (hΩ : T.IsWide Ω) (U' U₀ : Cfg[T]) (V₀ : LBond T → Matˣ)
    (D : Forms[T] → retainedLayerBonds T Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T])
    (aV0 α r δ B₆ : ℝ) : Prop :=
  let W := T.ef ⁻¹' W₀
  SupportedMinimalField T hG W aV0 V₀ (restrictSupport T W U') ∧
  SupportedRegularField T hG W (restrictSupport T W U') α ∧
  U₀ = U' ∧
  ∀ B : Rows[T], (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    let A := retainedSupportMovedForm hG W Ω hΩ U₀ V₀ D F₀ B
    let Z := AverageHolo.moveC U₀ (aC T • A)
    let w := principalAdmissibleTransformation T .mean U₀ Z
    let C := (AverageHolo.moveC U' (aC T • A)).gauge w
    let s := Finset.univ.filter fun c => B c ≠ 0
    let Bcomp := B₆ + 48 * Real.exp (4 * δ)
    restrictSupport T W (Z.gauge w) = restrictSupport T W C ∧
    (RetainedBaseNeighbourhood T m₁ R₁ W₀ W₁' →
      A = retainedSupportedComparisonSolution hG Ω U' V₀ D F₀ B) ∧
    (∀ y : Bp T, ∀ x : Fine[T], bc T.toDomSeq x = y.val →
      let a := sp T.L T.k (T.toDomSeq.sc y.val)
      let M := retainedComparisonMoment T δ s B y
      (a * ‖fun i => A i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U' A i x‖ +
        (a^3 * ‖fun i => Ds2 (aC T) U' (D1 (aC T) U' A) i x‖ +
          a^3 * ‖fun i => Lap (aC T) U' (A i) x‖) ≤ 2 * Bcomp * M) ∧
      2 * Bcomp * M ≤ 16 * Bcomp * (T.toContSeq).c1 (1 / 2) δ *
        Real.exp (-(δ / 2) * retainedDirectionDistance T s y.val) * ‖B‖) ∧
    ((∀ c, B c ∈ G.lie) → SupportedMinimalField T hG W aV0 (retainedBackgroundMovedData V₀ B)
      (restrictSupport T W C) ∧ InAxialGauge T .mean U' C)

/-- The comparison of nested sequences using the support theorem and the
physical Dirichlet chart. When the continuation covers the required
neighbourhood, the exterior term vanishes because the Dirichlet domain
is the full support. Otherwise the join incorporates the exterior data. -/
theorem retained_support_minimiser_comparison (S T : SeqDom) (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT)
    (W₁ : Set (Fine[S])) (W₀ : Set (Torus[T])) (U : Cfg[S])
    (hW₁ : SupportCollar S W₁) (hW : SupportCollar T (T.ef ⁻¹' W₀))
    (hRM₁ : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (aV0 α r rMove δ βb B₆ B₆' Cmm : ℝ) (hr : 0 ≤ r) (hrMove : r < rMove)
    (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hSum : (T.toContSeq).r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hCritical : SupportedCriticalField S hG W₁ (restrictSupport S W₁ U))
    (hBounds : RetainedBaseFieldBounds hG W₁ U aV0)
    (hLinks : ∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) :
    let W := T.ef ⁻¹' W₀
    let hN := retained_comparison_lattice_size S T hL hk hm
    let U' : Cfg[T] := hN ▸ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (hN ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (hN.symm ▸ x : Fine[S]) ∈ W₁) →
    RetainedSupportedMinimalOrbitAt hG T W V₀ aV0 α →
    ∀ (Ω : Set (Torus[T])) (hΩ : T.IsWide Ω) (U₀ : Cfg[T]) (m₁ R₁ : ℕ),
      IsGField G U₀ → U₀ = U' →
    let W₁' : Set (Fine[T]) := hN ▸ W₁
    ((RetainedBaseNeighbourhood T m₁ R₁ W₀ W₁' → Ω = W₀) ∧
      (¬ RetainedBaseNeighbourhood T m₁ R₁ W₀ W₁' →
        Ω = retainedSupportInner T m₁ R₁ W₀)) →
    ∀ (D : Forms[T] → retainedLayerBonds T Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
    RetainedSupportedInnerBackgroundAt hG Ω U₀ V₀ D F₀ rMove δ βb B₆ B₆' →
    RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ rMove aV0 Cmm →
    RetainedSupportComparisonAt T hG W₀ W₁' m₁ R₁ Ω hΩ U' U₀ V₀ D F₀ aV0 α r δ B₆ := by
  classical
  intro W hN U' V₀ hNest hSub hOrbit Ω hΩ U₀ m₁ R₁ hU₀ hBaseEq W₁' hSelection D F₀ hInner hMoved
  have hAgree := congrArg (restrictSupport T W) hBaseEq
  obtain ⟨hMinBase,hRegBase⟩ := retained_comparison_base_in_orbit S T hG hComplex hL hk hm W₁ W U
    hW₁ hW hRM₁ hRM aV0 α hCritical hBounds hLinks hNest hSub hOrbit
  refine ⟨hMinBase,hRegBase,hBaseEq,?_⟩
  intro B hB hBr A Z w C s Bcomp
  have hSame : restrictSupport T W (Z.gauge w) = restrictSupport T W C := by
    funext b
    have h := congrFun hAgree b
    change U₀ b.val.1 b.val.2 = U' b.val.1 b.val.2 at h
    change (Z.gauge w) b.val.1 b.val.2 =
      ((AverageHolo.moveC U' (aC T • A)).gauge w) b.val.1 b.val.2
    simp only [Z, Config.gauge, AverageHolo.moveC, h]
  refine ⟨hSame, ?_, ?_, ?_⟩
  · intro hNeighbourhood
    have hDomain := hSelection.1 hNeighbourhood
    have hInc : T.ef '' W ⊆ Ω := hDomain.symm ▸ Set.image_preimage_subset T.ef W₀
    exact (congrFun (retained_support_moved_form_full_domain hG W Ω hΩ hInc U₀ V₀ D F₀) B).trans
      (by rw [hBaseEq])
  · intro y x hx a M
    have hZero : ‖(0 : Rows[T])‖ ≤ rMove := by simpa only [norm_zero] using hr.trans hrMove.le
    have hSupport (c : LBond T) (hc : c ∉ s) : (B - 0) c = 0 := by
      rw [sub_zero]
      by_contra! h
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h := retained_support_moved_segment hG W Ω hΩ U₀ hU₀ V₀ D F₀ hδ hB₆ hRM hSum hInner
      0 B (fun _ => (G.lieCSubmodule hG).zero_mem) hB hZero (hBr.trans hrMove.le) s hSupport y x hx
    simp only [hMoved.1, sub_zero] at h
    rw [← hBaseEq]
    exact ⟨(add_le_add h.1 h.2.1).trans_eq (by ring), h.2.2⟩
  · intro hReal
    obtain ⟨_, _, _, _, _, _, hAx, _, hMin, _⟩ := hMoved.2.2 B (hBr.trans_lt hrMove) hB
    exact ⟨hSame ▸ (hMin hReal).2.2.2, retained_support_axial_congr W hW hRM U₀ U' (Z.gauge w) C hAgree hSame hAx⟩

/-- Choose the physical comparison domain, transfer the first minimiser
to the second supported orbit, and apply the moved chart on that domain. -/
theorem retained_support_minimiser_comparison_of_moved_charts (S T : SeqDom) (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (hL : S.L = T.L) (hk : S.k = T.k) (hT : S.mT = T.mT)
    (m R₁ R₂ : ℕ) (hm : 2 ≤ m) (hM : T.mM = m) (hR₂ : T.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (T.L : ℝ)^m * T.L ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (W₁ : Set (Fine[S])) (W₀ : Set (Torus[T])) (hW : RetainedSupportWideCollar T m R₂ W₀)
    (hW₁ : SupportCollar S W₁) (hCollar : SupportCollar T (T.ef ⁻¹' W₀))
    (hGrid : ∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧
      W₀ = ⋃ x ∈ C, cell (sM T 0) x)
    (U : SupportedConfig S W₁ N) (hRM₁ : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (aV0 α r rMove δ βb B₆ B₆' Cmm : ℝ) (hr : 0 ≤ r) (hrMove : r < rMove) (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hSum : (T.toContSeq).r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hReg : SupportedRegularField S hG W₁ U aV0) (hCrit : SupportedCriticalField S hG W₁ U) :
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let W₁' : Set (Fine[T]) := e ▸ W₁
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    RetainedSupportedMinimalOrbitAt hG T W V₀ aV0 α →
    (∀ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (U₀ : Cfg[T]) (hΩ : T.IsWide Ω),
      SupportCollar T (T.ef ⁻¹' Ω) → Ω ⊆ W₀ →
      (∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ Ω = ⋃ x ∈ C, cell (sM T 0) x) →
      RetainedBaseNeighbourhood T m R₁ Ω Z → IsGField G U₀ → RetainedBaseFieldBounds hG Z U₀ aV0 →
      W ⊆ Z → retainedBaseGaugeExtension (S := T) Z U₀ = U₀ → U₀ = U' →
      SupportedMinimalField T hG W aV0 V₀ (restrictSupport T W U₀) →
      SupportedRegularField T hG W (restrictSupport T W U₀) α →
      ∃ (D : Forms[T] → retainedLayerBonds T Ω → Mat)
        (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
        RetainedSupportedInnerBackgroundAt hG Ω U₀ V₀ D F₀ rMove δ βb B₆ B₆' ∧
        RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ rMove aV0 Cmm) →
    ∃ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (U₀ : Cfg[T]) (hΩ : T.IsWide Ω)
      (D : Forms[T] → retainedLayerBonds T Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
      RetainedBaseNeighbourhood T m R₁ Ω Z ∧ IsGField G U₀ ∧
      SupportedRegularField T hG W (restrictSupport T W U₀) α ∧
      RetainedSupportedInnerBackgroundAt hG Ω U₀ V₀ D F₀ rMove δ βb B₆ B₆' ∧
      RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ rMove aV0 Cmm ∧
      RetainedSupportComparisonAt T hG W₀ W₁' m R₁ Ω hΩ U' U₀ V₀ D F₀ aV0 α r δ B₆ := by
  intro e W W₁' U' V₀ hNest hSub hOrbit hChart
  let F := supportedConfigValue S W₁ U
  have hCritical : SupportedCriticalField S hG W₁ (restrictSupport S W₁ F) := by
    rw [support_config_restrict]
    exact hCrit
  have hF : IsGField G F := supportedConfigValue_isGField S G W₁ U hReg.1
  obtain ⟨hMinBase,hRegBase⟩ := retained_comparison_base_in_orbit S T hG hComplex hL hk hT W₁ W F
    hW₁ hCollar hRM₁ hRM aV0 α hCritical hReg.2 (fun i x _ => hF i x) hNest hSub hOrbit
  obtain ⟨Ω,Z,U₀,hΩ,hCollarΩ,hΩW,hGridΩ,hRegion,hU₀,hBase,hWZ,hExt,hBaseEq,hContinued,hInnerΩ⟩ :=
    retained_comparison_reference_on_neighbourhood S T hG hL hk hT m R₁ R₂ hm hM hR₂ hSep W₁ W₀
      hW hGrid U aV0 hReg hNest hSub
  have hAgree := congrArg (restrictSupport T W) hBaseEq
  have hReg₀ : SupportedRegularField T hG W (restrictSupport T W U₀) α := hAgree.symm ▸ hRegBase
  have hMin₀ : SupportedMinimalField T hG W aV0 V₀ (restrictSupport T W U₀) := hAgree.symm ▸ hMinBase
  obtain ⟨D,F₀,hInner,hMoved⟩ := hChart Ω Z U₀ hΩ hCollarΩ hΩW hGridΩ hRegion hU₀ hBase hWZ hExt hBaseEq hMin₀ hReg₀
  have hResult := retained_support_minimiser_comparison S T hG hComplex hL hk hT W₁ W₀ F hW₁ hCollar
    hRM₁ hRM aV0 α r rMove δ βb B₆ B₆' Cmm hr hrMove hδ hB₆ hSum
    hCritical hReg.2 (fun i x _ => hF i x) hNest hSub hOrbit Ω hΩ U₀ m R₁ hU₀ hBaseEq
    ⟨hContinued,hInnerΩ⟩ D F₀ hInner hMoved
  exact ⟨Ω,Z,U₀,hΩ,D,F₀,hRegion,hU₀,hReg₀,hInner,hMoved,hResult⟩

end

end CoreLean.RetainedVariational
